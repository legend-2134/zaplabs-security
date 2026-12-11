import ZapLabs.Prelude

/-!
# ZAPING01 (swap ingress) — normalized Q64 price math, oracle floor, reserve depth

Source: `program-ingress/src/lib.rs` (ZAPING01, mainnet `8T4Rf94kBPr9dWwWn69Sj9pMEUTL7Zb7afp6auBhnTzE`,
immutable). Line numbers refer to that file at git commit `7eda7ff`.

## What is modelled, and what is not
* Modelled exactly: `Fp64::{from_ratio, mul, pow, scale_u64}` (lines 218-302) including `u128`
  overflow behaviour (`overflow-checks = true`: `*` overflow aborts; `checked_shl` only rejects a
  shift amount `>= 128` and silently drops high bits), `compute_fair_wsol_from_lb_pair`
  (lines 307-337), and the post-swap guard of `ix_swap_and_deposit_to_vault` (lines 613-697).
* Not modelled (assumed to pass): account keys/owners, PDA derivation, the Jupiter CPI itself
  (represented by the pre/post balances it leaves behind) and the final remainder transfer.
* The `i32` exponent `e` is modelled as an `Int` with the Rust `saturating_add` in `mul`.
  `from_ratio`'s `e += 1` / `e -= 1` run at most 64 times starting from `-64`, so they cannot
  overflow; they are modelled as plain `Int` arithmetic.
-/

namespace ZapLabs.Ingress
open ZapLabs

/-- `MIN_POOL_WSOL_RESERVE_LAMPORTS` — line 60. -/
def MIN_POOL_WSOL_RESERVE_LAMPORTS : Nat := 1000000000
/-- `ORACLE_FLOOR_BPS` — line 64. -/
def ORACLE_FLOOR_BPS : Nat := 9300
/-- `BPS_DENOM` — line 65. -/
def BPS_DENOM : Nat := 10000

def TWO63 : Nat := 2 ^ 63
def TWO64 : Nat := 2 ^ 64

/-- `struct Fp64 { m: u128, e: i32 }` — lines 218-222; value `m * 2^e`. -/
structure Fp64 where
  m : Nat
  e : Int
  deriving Repr, DecidableEq

/-- The normalization invariant documented at line 220: `m in [2^63, 2^64)`. -/
def Fp64.Normalized (x : Fp64) : Prop := TWO63 ≤ x.m ∧ x.m < TWO64

theorem Fp64.normalized_mk (m : Nat) (e : Int) :
    Fp64.Normalized ⟨m, e⟩ ↔ TWO63 ≤ m ∧ m < TWO64 := Iff.rfl

/-- `Fp64::ONE` — lines 225-228. -/
def Fp64.ONE : Fp64 := ⟨2 ^ 63, -63⟩

/-- `while q >= (1u128 << 64) { q >>= 1; e += 1; }` — lines 239-242. -/
def shrink (q : Nat) (e : Int) : Nat × Int :=
  if _h : q ≥ TWO64 then shrink (q / 2) (e + 1) else (q, e)
termination_by q
decreasing_by all_goals (unfold TWO64 at *; omega)

/-- `while q < (1u128 << 63) { q <<= 1; e -= 1; }` — lines 243-246. For `q = 0` the Rust loop
never terminates (the transaction runs out of compute); the model returns `(0, e)` there, and
`from_ratio` never produces `q = 0` for the inputs `compute_fair_wsol_from_lb_pair` passes. -/
def grow (q : Nat) (e : Int) : Nat × Int :=
  if _h : q < TWO63 ∧ q > 0 then grow (q * 2) (e - 1) else (q, e)
termination_by TWO63 - q
decreasing_by omega

/-- `Fp64::from_ratio` — lines 231-248. -/
def Fp64.fromRatio (num den : Nat) : Option Fp64 :=
  if num = 0 ∨ den = 0 then none else
  -- line 237: `q = (num << 64) / den`, `e = -64`
  let s := shrink (num * 2 ^ 64 / den) (-64)
  let g := grow s.1 s.2
  some ⟨g.1, g.2⟩

/-- `Fp64::mul` — lines 251-266. The `u128` product is overflow-checked (`none` = abort). -/
def Fp64.mul (a b : Fp64) : Option Fp64 :=
  -- line 253: `prod = self.m * rhs.m`
  if a.m * b.m ≥ U128_MOD then none else
  -- lines 255-265
  if a.m * b.m ≥ 2 ^ 127 then some ⟨a.m * b.m / 2 ^ 64, satAddI32 (satAddI32 a.e b.e) 64⟩
  else some ⟨a.m * b.m / 2 ^ 63, satAddI32 (satAddI32 a.e b.e) 63⟩

/-- The square-and-multiply loop of `Fp64::pow` — lines 268-280. -/
def powLoop (acc base : Fp64) (exp : Nat) : Option Fp64 :=
  if _h : exp = 0 then some acc else
  match (if exp % 2 = 1 then acc.mul base else some acc) with
  | none => none
  | some acc' =>
    match (if exp / 2 > 0 then base.mul base else some base) with
    | none => none
    | some base' => powLoop acc' base' (exp / 2)
termination_by exp
decreasing_by all_goals omega

/-- `Fp64::pow` — lines 268-280. -/
def Fp64.pow (base : Fp64) (exp : Nat) : Option Fp64 := powLoop Fp64.ONE base exp

/-- `Fp64::scale_u64` — lines 283-301: `floor(x * self)`. `(x as u128) * self.m` is
overflow-checked; for `e >= 0` the Rust uses `prod.checked_shl(sh)`, which returns `None` only
for `sh >= 128` and otherwise **drops the high bits** (`% 2^128`). -/
def Fp64.scaleU64 (f : Fp64) (x : Nat) : Option Nat :=
  if x = 0 then some 0 else
  let prod := x * f.m
  if prod ≥ U128_MOD then none else
  if f.e ≥ 0 then
    let sh := f.e.toNat
    if sh ≥ 128 then none else some ((prod * 2 ^ sh) % U128_MOD)
  else
    let sh := f.e.natAbs
    if sh ≥ 128 then some 0 else some (prod / 2 ^ sh)

/-- `signed_exp` — lines 316-320 (canonical `+active_id`, inverted `-active_id`; computed in
`i64`, so exact for any `i32` `active_id`). -/
def signedExp (isTokenX : Bool) (activeId : Int) : Int := if isTokenX then activeId else -activeId

/-- `base` — lines 325-331: `(10000 + bin_step) / 10000` for a non-negative exponent, else the
reciprocal `10000 / (10000 + bin_step)`. -/
def priceBase (se : Int) (binStep : Nat) : Option Fp64 :=
  if se ≥ 0 then Fp64.fromRatio (BPS_DENOM + binStep) BPS_DENOM
  else Fp64.fromRatio BPS_DENOM (BPS_DENOM + binStep)

/-- `compute_fair_wsol_from_lb_pair` — lines 307-337. -/
def computeFair (tokensSpent : Nat) (activeId : Int) (binStep : Nat) (isTokenX : Bool) :
    Except String Nat :=
  -- line 313
  if binStep = 0 || binStep > 1000 then .error "InvalidLbPair" else
  -- lines 321-324
  if (signedExp isTokenX activeId).natAbs > 500000 then .error "InvalidLbPair" else
  match priceBase (signedExp isTokenX activeId) binStep with
  | none => .error "InvalidLbPair"
  | some base =>
  -- line 333 (a `u128` overflow inside `mul` would abort the transaction)
  match base.pow (signedExp isTokenX activeId).natAbs with
  | none => .error "Abort(u128 overflow)"
  | some price =>
  -- lines 334-336
  match price.scaleU64 tokensSpent with
  | none => .error "InvalidLbPair"
  | some fair => .ok fair

/-- Observable state of one `SwapAndDepositToVault` call. -/
structure SwapObs where
  /-- Live WSOL reserve balance of the verified `LbPair` reserve ATA (line 616). -/
  reserveWsol : Nat
  /-- `keeper_min_wsol_out` (line 538). -/
  keeperMinOut : Nat
  activeId : Int
  binStep : Nat
  isTokenX : Bool
  preIngressTok : Nat
  postIngressTok : Nat
  preVaultWsol : Nat
  postVaultWsol : Nat

/-- The arithmetic guard of `ix_swap_and_deposit_to_vault`: reserve depth (lines 616-623) and the
post-swap oracle and slippage checks (lines 678-697). -/
def swapGuard (o : SwapObs) : Except String Unit :=
  -- line 621
  if o.reserveWsol < MIN_POOL_WSOL_RESERVE_LAMPORTS then .error "InsufficientPoolReserve" else
  -- lines 678-680 (`checked_sub`)
  match checkedSubU64 o.preIngressTok o.postIngressTok with
  | none => .error "ZeroSwapInput"
  | some tokensSpent =>
  -- line 681
  if tokensSpent = 0 then .error "ZeroSwapInput" else
  -- line 684: `delta_wsol = post_wsol_bal.saturating_sub(pre_wsol_bal)`; line 685
  if satSubU64 o.postVaultWsol o.preVaultWsol = 0 then .error "ZeroSwapOutput" else
  -- line 688
  if satSubU64 o.postVaultWsol o.preVaultWsol < o.keeperMinOut then .error "SlippageBelowMinOut" else
  -- line 693
  match computeFair tokensSpent o.activeId o.binStep o.isTokenX with
  | .error e => .error e
  | .ok fair =>
  -- line 694 (`u128` multiply, overflow-checked)
  if fair * ORACLE_FLOOR_BPS ≥ U128_MOD then .error "Abort(u128 overflow)" else
  -- lines 694-697: `oracle_floor_wsol = fair * 9300 / 10000`; reject if `delta < floor`
  if satSubU64 o.postVaultWsol o.preVaultWsol < fair * ORACLE_FLOOR_BPS / BPS_DENOM then
    .error "OracleSlippageFloor" else .ok ()

/-! ## Theorems -/

/-- **Reserve depth enforced.** Passing the guard implies the verified pool WSOL reserve held at
least `1_000_000_000` lamports (1.0 SOL). -/
theorem reserve_depth_enforced (o : SwapObs) (h : swapGuard o = .ok ()) :
    MIN_POOL_WSOL_RESERVE_LAMPORTS ≤ o.reserveWsol := by
  unfold swapGuard at h
  split at h
  · exact absurd h (by simp)
  · omega

/-- **Oracle floor soundness (both polarities).** Passing the guard implies:
* tokens really left the ingress ATA (`post < pre`, no underflow);
* WSOL really arrived in the vault (`post > pre`, so the `saturating_sub` did not saturate);
* the credited WSOL meets the keeper's `min_out`;
* the computed fair value `fair` is exactly `compute_fair_wsol_from_lb_pair(tokens_spent, ...)`
  for the pool's polarity, `fair * 9300` did not overflow `u128`, and the credited WSOL is
  `>= floor(fair * 9300 / 10000)` — the 93% oracle floor — for canonical (`is_token_x`) and
  inverted pools alike. -/
theorem oracle_floor_soundness (o : SwapObs) (h : swapGuard o = .ok ()) :
    o.postIngressTok < o.preIngressTok ∧ o.preVaultWsol < o.postVaultWsol ∧
    o.keeperMinOut ≤ o.postVaultWsol - o.preVaultWsol ∧
    ∃ fair, computeFair (o.preIngressTok - o.postIngressTok) o.activeId o.binStep o.isTokenX = .ok fair ∧
      fair * ORACLE_FLOOR_BPS < U128_MOD ∧
      fair * ORACLE_FLOOR_BPS / BPS_DENOM ≤ o.postVaultWsol - o.preVaultWsol := by
  unfold swapGuard at h
  split at h; · exact absurd h (by simp)
  split at h; · exact absurd h (by simp)
  rename_i ts hts
  unfold checkedSubU64 at hts
  split at hts
  · simp only [Option.some.injEq] at hts
    subst hts
    split at h; · exact absurd h (by simp)
    rename_i hz
    split at h; · exact absurd h (by simp)
    rename_i hd
    split at h; · exact absurd h (by simp)
    rename_i hk
    split at h; · exact absurd h (by simp)
    rename_i fair hf
    split at h; · exact absurd h (by simp)
    rename_i hov
    split at h; · exact absurd h (by simp)
    rename_i hfl
    unfold satSubU64 at hd hk hfl
    refine ⟨by omega, by omega, by omega, fair, hf, by omega, by omega⟩
  · exact absurd hts (by simp)

/-- **Polarity.** The inverted pool (`!is_token_x`, WSOL = X) prices with exactly the canonical
formula at `-active_id`: `(1 + bin_step/10000)^(-active_id)`. -/
theorem polarity_inverted_is_negated (t : Nat) (a : Int) (bs : Nat) :
    computeFair t a bs false = computeFair t (-a) bs true := by
  simp only [computeFair, signedExp, Bool.false_eq_true, ite_true, ite_false]

/-! ### Normalization: the `u128` products in `mul` and `scale_u64` never overflow -/

theorem shrink_spec (q : Nat) (e : Int) (h : TWO63 ≤ q) :
    TWO63 ≤ (shrink q e).1 ∧ (shrink q e).1 < TWO64 := by
  induction q using Nat.strongRecOn generalizing e with
  | ind q ih =>
    unfold shrink
    split
    · rename_i hq
      exact ih (q / 2) (by unfold TWO64 at hq; omega) (e + 1) (by unfold TWO63 TWO64 at *; omega)
    · simp only; unfold TWO63 TWO64 at *; omega

theorem grow_spec (q : Nat) (e : Int) (h0 : 0 < q) (h1 : q < TWO64) :
    TWO63 ≤ (grow q e).1 ∧ (grow q e).1 < TWO64 := by
  induction q, e using grow.induct with
  | case1 q e hq ih =>
    rw [grow]; split
    · exact ih (by omega) (by unfold TWO63 TWO64 at *; omega)
    · contradiction
  | case2 q e hq =>
    rw [grow]; split
    · contradiction
    · simp only
      unfold TWO63 TWO64 at *
      omega

theorem shrink_pos (q : Nat) (e : Int) (h : 0 < q) : 0 < (shrink q e).1 := by
  induction q using Nat.strongRecOn generalizing e with
  | ind q ih =>
    unfold shrink
    split
    · rename_i hq
      exact ih (q / 2) (by unfold TWO64 at hq; omega) (e + 1) (by unfold TWO64 at hq; omega)
    · simpa using h

theorem shrink_lt64 (q : Nat) (e : Int) : (shrink q e).1 < TWO64 := by
  induction q using Nat.strongRecOn generalizing e with
  | ind q ih =>
    unfold shrink
    split
    · rename_i hq
      exact ih (q / 2) (by unfold TWO64 at hq; omega) (e + 1)
    · simp only; omega

/-- `from_ratio` produces a normalized mantissa whenever `num * 2^64 >= den > 0`
(true for both bases used by `compute_fair_wsol_from_lb_pair`). -/
theorem fromRatio_normalized (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (hq : den ≤ num * 2 ^ 64) : ∃ f, Fp64.fromRatio num den = some f ∧ f.Normalized := by
  have hq0 : 0 < num * 2 ^ 64 / den := Nat.div_pos hq hd
  have s1 := shrink_pos (num * 2 ^ 64 / den) (-64) hq0
  have s2 := shrink_lt64 (num * 2 ^ 64 / den) (-64)
  have g := grow_spec (shrink (num * 2 ^ 64 / den) (-64)).1 (shrink (num * 2 ^ 64 / den) (-64)).2 s1 s2
  have hc : ¬(num = 0 ∨ den = 0) := by omega
  have hf : Fp64.fromRatio num den =
      some ⟨(grow (shrink (num * 2 ^ 64 / den) (-64)).1 (shrink (num * 2 ^ 64 / den) (-64)).2).1,
            (grow (shrink (num * 2 ^ 64 / den) (-64)).1 (shrink (num * 2 ^ 64 / den) (-64)).2).2⟩ := by
    unfold Fp64.fromRatio
    simp only [hc, ↓reduceIte]
  have hn' : Fp64.Normalized
      ⟨(grow (shrink (num * 2 ^ 64 / den) (-64)).1 (shrink (num * 2 ^ 64 / den) (-64)).2).1,
       (grow (shrink (num * 2 ^ 64 / den) (-64)).1 (shrink (num * 2 ^ 64 / den) (-64)).2).2⟩ := by
    exact (Fp64.normalized_mk _ _).2 g
  exact ⟨_, hf, hn'⟩

/-- `Fp64::mul` of two normalized numbers never overflows `u128` and stays normalized
(the claim in the comment at line 252). -/
theorem mul_normalized (a b : Fp64) (ha : a.Normalized) (hb : b.Normalized) :
    ∃ c, a.mul b = some c ∧ c.Normalized := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have lo : TWO63 * TWO63 ≤ a.m * b.m := Nat.mul_le_mul ha1 hb1
  have hi : a.m * b.m < TWO64 * TWO64 := Nat.mul_lt_mul'' ha2 hb2
  unfold TWO63 TWO64 at *
  unfold Fp64.mul
  have hi' : ¬ a.m * b.m ≥ U128_MOD := by unfold U128_MOD; omega
  simp only [hi', ↓reduceIte]
  split
  · exact ⟨_, rfl, by unfold Fp64.Normalized TWO63 TWO64; simp only; omega⟩
  · exact ⟨_, rfl, by unfold Fp64.Normalized TWO63 TWO64; simp only; omega⟩

theorem powLoop_normalized (acc base : Fp64) (exp : Nat) (ha : acc.Normalized)
    (hb : base.Normalized) : ∃ r, powLoop acc base exp = some r ∧ r.Normalized := by
  induction exp using Nat.strongRecOn generalizing acc base with
  | ind exp ih =>
    unfold powLoop
    split
    · exact ⟨acc, rfl, ha⟩
    · rename_i h0
      obtain ⟨acc', hacc', hna⟩ : ∃ acc', (if exp % 2 = 1 then acc.mul base else some acc) = some acc'
          ∧ acc'.Normalized := by
        split
        · exact mul_normalized acc base ha hb
        · exact ⟨acc, rfl, ha⟩
      obtain ⟨base', hbase', hnb⟩ : ∃ base', (if exp / 2 > 0 then base.mul base else some base) =
          some base' ∧ base'.Normalized := by
        split
        · exact mul_normalized base base hb hb
        · exact ⟨base, rfl, hb⟩
      rw [hacc']
      simp only
      rw [hbase']
      exact ih (exp / 2) (by omega) acc' base' hna hnb

/-- `Fp64::pow` from a normalized base never aborts and stays normalized. -/
theorem pow_normalized (base : Fp64) (exp : Nat) (hb : base.Normalized) :
    ∃ r, base.pow exp = some r ∧ r.Normalized :=
  powLoop_normalized _ _ _ (by unfold Fp64.ONE Fp64.Normalized TWO63 TWO64; simp) hb

/-- `scale_u64` on a normalized price never overflows its `u128` product, and for a negative
exponent (`price < 2^63`; every realistic Meteora price) it is the exact floor `x * m / 2^|e|`
with no wraparound. -/
theorem scale_exact_of_neg_exp (f : Fp64) (x : Nat) (hf : f.Normalized) (hx : x < U64_MOD)
    (he : f.e < 0) : f.scaleU64 x = some (x * f.m / 2 ^ f.e.natAbs) := by
  obtain ⟨-, h2⟩ := hf
  have hp : x * f.m < U128_MOD := by
    have : x * f.m < U64_MOD * TWO64 := Nat.mul_lt_mul'' hx h2
    unfold U64_MOD TWO64 U128_MOD at *; omega
  unfold Fp64.scaleU64
  dsimp only
  split
  · subst_vars; simp
  · split
    · omega
    split
    · omega
    split
    · rename_i hsh
      have : x * f.m / 2 ^ f.e.natAbs = 0 := by
        apply Nat.div_eq_of_lt
        calc x * f.m < U128_MOD := hp
          _ = 2 ^ 128 := rfl
          _ ≤ 2 ^ f.e.natAbs := Nat.pow_le_pow_right (by omega) hsh
      rw [this]
    · rfl

/-- **Truncation witness (finding).** For a non-negative exponent, `checked_shl` silently drops
high bits: with price mantissa `2^63`, exponent `2` (price `2^65`) and `x = 2^64 - 1`, the model
returns `(x * 2^65) mod 2^128`, not `x * 2^65`. A computed fair value is therefore exact only when
the price exponent is negative (`scale_exact_of_neg_exp`), i.e. price `< 2^63` lamports per raw
token unit. Reaching this needs a Meteora price `>= 2^64` lamports per raw unit and a swap of
`>= 2^62` raw units, far outside any real pool, but the guarantee carries that precondition. -/
theorem scale_truncates_for_huge_prices :
    (Fp64.scaleU64 ⟨2 ^ 63, 2⟩ (2 ^ 64 - 1)) = some (((2 ^ 64 - 1) * 2 ^ 65) % 2 ^ 128) ∧
    ((2 ^ 64 - 1) * 2 ^ 65) % 2 ^ 128 ≠ (2 ^ 64 - 1) * 2 ^ 65 := by
  constructor
  · rfl
  · decide

/-- **End-to-end, no wraparound.** Passing the guard on a pool whose computed price has a negative
exponent means the credited WSOL is at least 93% of the exact floor-rounded `tokens_spent * price`
(`price = m * 2^e`, the normalized Q64 power `(1 + bin_step/10000)^(±active_id)`), for canonical
and inverted pools. -/
theorem oracle_floor_exact (o : SwapObs) (h : swapGuard o = .ok ()) (price : Fp64)
    (hTok : o.preIngressTok < U64_MOD)
    (hPrice : (priceBase (signedExp o.isTokenX o.activeId) o.binStep).bind
        (fun b => b.pow (signedExp o.isTokenX o.activeId).natAbs) = some price)
    (hNorm : price.Normalized) (hNeg : price.e < 0) :
    (o.preIngressTok - o.postIngressTok) * price.m / 2 ^ price.e.natAbs * ORACLE_FLOOR_BPS /
      BPS_DENOM ≤ o.postVaultWsol - o.preVaultWsol := by
  obtain ⟨-, -, -, fair, hf, -, hfl⟩ := oracle_floor_soundness o h
  have hs := scale_exact_of_neg_exp price (o.preIngressTok - o.postIngressTok) hNorm
    (by omega) hNeg
  unfold computeFair at hf
  split at hf; · exact absurd hf (by simp)
  split at hf; · exact absurd hf (by simp)
  split at hf; · exact absurd hf (by simp)
  rename_i b hb
  split at hf; · exact absurd hf (by simp)
  rename_i p hp
  split at hf; · exact absurd hf (by simp)
  rename_i fr hfr
  simp only [Except.ok.injEq] at hf
  subst hf
  rw [hb] at hPrice
  simp only [Option.bind_some] at hPrice
  rw [hp] at hPrice
  simp only [Option.some.injEq] at hPrice
  subst hPrice
  rw [hs] at hfr
  simp only [Option.some.injEq] at hfr
  rw [hfr]
  exact hfl

end ZapLabs.Ingress
