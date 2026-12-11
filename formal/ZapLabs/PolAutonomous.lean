import ZapLabs.Prelude

/-!
# ZAPPOL01: zero-admin autonomous repricing LP (`program-pol/src/lib.rs`)

Models of the pure decision functions of `program-pol/src/lib.rs` v1.1 (the `pure` section, lines
166-342), an abstract model of the program's account binding and Meteora CPI construction, with the
v1.1 roll (close_position2 + initialize_position_pda), and the directory properties S1-S4 plus S5
(unbounded rolling).

Correspondence:
* `validateParams`  <- `validate_params`  (lib.rs:170-197)
* `ewmaBin`         <- `ewma_bin`         (lib.rs:200-202): `(q >> 16) as i32`, an arithmetic shift, so
  floor division by `2^16`; Lean's `Int` `/` by a positive literal is floor division.
* `observeStep`     <- `observe_step`     (lib.rs:207-236)
* `clampTarget`     <- `clamp_target`     (lib.rs:240-257)
* `ratchetFloor`    <- `ratchet_floor`    (lib.rs:262-277)
* `planReprice`     <- `plan_reprice`     (lib.rs:283-327)
* `planCompound`    <- `plan_compound`    (lib.rs:330-336)
* `nonStranding`    <- `non_stranding_ok` (lib.rs:340-342)
The differential test (`diff/`, kinds `P*`) runs the verbatim Rust text of these functions against the
models on boundary vectors.

Domain assumption (not proven, stated): bins and the EWMA stay inside `i32` / `|q| < 2^47` (Meteora
bin ids are within +-443636), so the `as i32` casts in Rust are value-preserving.

What is *not* modelled: Meteora itself (how it prices, rounds or distributes deposits), the SPL token
programs, the runtime. S1 is about the CPIs this program can emit, not about Meteora's behaviour.
-/

namespace ZapLabs.Pol
open ZapLabs

def ERR_INVALID_PARAMS : Nat := 3001
def ERR_OBS_TOO_SOON : Nat := 3013
def ERR_NOT_ENOUGH_OBS : Nat := 3014
def ERR_COOLDOWN : Nat := 3015
def ERR_DRIFT_NOT_MET : Nat := 3016
def ERR_ACTIVE_OUTSIDE_TARGET : Nat := 3017
def ERR_RATCHET_FLOOR : Nat := 3018
def ERR_STRANDED_LIQUIDITY : Nat := 3019
def ERR_ENVELOPE : Nat := 3022
def ERR_MATH : Nat := 3023
def MIN_OBS_FOR_REPRICE : Nat := 3
/-- `STRAND_DUST` (v1.1): idle base units the non-stranding check always tolerates. -/
def STRAND_DUST : Nat := 256
/-- `POSITION_HALF_WIDTH`: a (rolled) position is `[e - 34, e + 34]`, 69 bins. -/
def POSITION_HALF_WIDTH : Int := 34

/-- Rust `u64::saturating_add`. -/
def satAddU64 (a b : Nat) : Nat := if a + b < U64_MOD then a + b else U64_MOD - 1

/-- `validate_params` (lib.rs:170-197). -/
def validateParams (hw drift cooldown minObs maxStep alpha ratchet strategy inv : Nat) : Except Nat Unit :=
  if hw < 1 ∨ 34 < hw then .error ERR_INVALID_PARAMS
  else if drift < 2 ∨ cooldown < 60 ∨ minObs < 5 then .error ERR_INVALID_PARAMS
  else if maxStep < 1 ∨ 20 < maxStep then .error ERR_INVALID_PARAMS
  else if alpha < 500 ∨ 5000 < alpha then .error ERR_INVALID_PARAMS
  else if 1 < ratchet ∨ strategy < 6 ∨ 8 < strategy ∨ 1 < inv then .error ERR_INVALID_PARAMS
  else .ok ()

/-- `ewma_bin` (lib.rs:200-202). -/
def ewmaBin (q : Int) : Int := q / 65536

/-- The spot move clamped to `[-m, m]` (lib.rs:222-229). -/
def clampStep (raw m : Int) : Int := if m < raw then m else if raw < -m then -m else raw

/-- `delta.unsigned_abs() * 65536 * alpha / 10_000` (lib.rs:229). -/
def stepMag (delta : Int) (alpha : Nat) : Nat := delta.natAbs * 65536 * alpha / 10000

/-- The clamped delta one observation applies. -/
def obsDelta (q active : Int) (maxStep : Nat) : Int := clampStep (active - ewmaBin q) maxStep

/-- `observe_step` (lib.rs:207-236). `checked_add` / `checked_sub` on `i64` become `IsI64` guards. -/
def observeStep (q : Int) (last slot minObs : Nat) (active : Int) (maxStep alpha : Nat) : Except Nat Int :=
  if slot < satAddU64 last minObs then .error ERR_OBS_TOO_SOON
  else if 0 ≤ obsDelta q active maxStep then
    (if IsI64 (q + stepMag (obsDelta q active maxStep) alpha)
      then .ok (q + stepMag (obsDelta q active maxStep) alpha) else .error ERR_MATH)
  else
    (if IsI64 (q - stepMag (obsDelta q active maxStep) alpha)
      then .ok (q - stepMag (obsDelta q active maxStep) alpha) else .error ERR_MATH)

/-- `clamp_target` (lib.rs:240-257). -/
def clampTarget (center : Int) (hw : Nat) (lo hi : Int) : Except Nat (Int × Int) :=
  if hi < lo then .error ERR_ENVELOPE
  else if center - hw < lo then .ok (lo, if lo + 2 * hw < hi then lo + 2 * hw else hi)
  else if hi < center + hw then .ok ((if lo < hi - 2 * hw then hi - 2 * hw else lo), hi)
  else .ok (center - hw, center + hw)

/-- `ratchet_floor` (lib.rs:262-277). -/
def ratchetFloor (mode : Nat) (inv : Bool) (floor mn mx : Int) : Except Nat Int :=
  if mode = 0 then .ok floor
  else if inv = false then (if mn < floor then .error ERR_RATCHET_FLOOR else .ok mn)
  else (if floor < mx then .error ERR_RATCHET_FLOOR else .ok mx)

/-- Range check shared by reprice and compound. -/
def activeIn (active : Int) (r : Int × Int) : Bool := decide (r.1 ≤ active) && decide (active ≤ r.2)

/-- v1.1: the target `[e - hw, e + hw]` fits inside the current position `[lo, hi]` (no roll). -/
def fitsIn (e : Int) (hw : Nat) (lo hi : Int) : Bool := decide (lo ≤ e - hw) && decide (e + hw ≤ hi)

/-- Lower / upper bin of the position after the reprice: unchanged, or the rolled `[e - 34, e + 34]`. -/
def newLower (e : Int) (hw : Nat) (lo hi : Int) : Int := if fitsIn e hw lo hi then lo else e - POSITION_HALF_WIDTH
def newUpper (e : Int) (hw : Nat) (lo hi : Int) : Int := if fitsIn e hw lo hi then hi else e + POSITION_HALF_WIDTH

/-- The `i32` range check of `plan_reprice` (`mn < i32::MIN || mx > i32::MAX || new_lo < .. || new_hi > ..`). -/
def outOfI32 (e : Int) (hw : Nat) (lo hi : Int) : Bool :=
  decide (e - hw < I32_MIN) || decide (I32_MAX < e + hw) || decide (newLower e hw lo hi < I32_MIN) ||
    decide (I32_MAX < newUpper e hw lo hi)

/-- Last part of `plan_reprice` (v1.1): active-bin check, ratchet, result. -/
def repriceTail (mode : Nat) (inv : Bool) (floor active e : Int) (hw : Nat) (lo hi : Int) :
    Except Nat (Int × Int × Int × Int × Bool × Int) :=
  if activeIn active (e - hw, e + hw) = false then .error ERR_ACTIVE_OUTSIDE_TARGET
  else match ratchetFloor mode inv floor (e - hw) (e + hw) with
    | .error x => .error x
    | .ok nf => .ok (e - hw, e + hw, nf, e, !fitsIn e hw lo hi, newLower e hw lo hi)

/-- `plan_reprice` (v1.1). Returns `(min_bin, max_bin, new_floor, new_center, roll, new_pos_lower)`. -/
def planReprice (q center floor : Int) (hw drift mode : Nat) (inv : Bool) (obs : Nat) (now last : Int)
    (cooldown : Nat) (lo hi active : Int) : Except Nat (Int × Int × Int × Int × Bool × Int) :=
  if obs < MIN_OBS_FOR_REPRICE then .error ERR_NOT_ENOUGH_OBS
  else if now < satAddI64 last cooldown then .error ERR_COOLDOWN
  else if (ewmaBin q - center).natAbs < drift then .error ERR_DRIFT_NOT_MET
  else if hi < lo then .error ERR_ENVELOPE
  else if outOfI32 (ewmaBin q) hw lo hi then .error ERR_MATH
  else repriceTail mode inv floor active (ewmaBin q) hw lo hi

/-- `plan_compound` (lib.rs:330-336). -/
def planCompound (center : Int) (hw : Nat) (lo hi active : Int) : Except Nat (Int × Int) :=
  match clampTarget center hw lo hi with
  | .error x => .error x
  | .ok r => if activeIn active r = false then .error ERR_ACTIVE_OUTSIDE_TARGET else .ok r

/-- `non_stranding_ok` (v1.1), computed in `u128` (no overflow for `u64` inputs): idle dust up to
`STRAND_DUST`, or at most 2% of what was available. -/
def nonStranding (pre post : Nat) : Bool := decide (post ≤ STRAND_DUST) || decide (post * 100 ≤ pre * 2)

/-! ## Pool state machine (Ix 1..3) -/

/-- Genesis parameters: written once by `Ix 0` (lib.rs:1010-1030), read-only afterwards. -/
structure Params where
  hw : Nat
  drift : Nat
  cooldown : Nat
  minObs : Nat
  maxStep : Nat
  alpha : Nat
  mode : Nat
  inv : Bool

/-- `PolPoolPDA`: parameters plus the dynamic oracle / rebalance state (`write_dynamic`, lib.rs:629-641). -/
structure St where
  p : Params
  q : Int
  lastObs : Nat
  obs : Nat
  center : Int
  floor : Int
  lastTs : Int
  count : Nat
  /-- `position_epoch` (v1.1): number of rolls so far; roll `k` signs with base `["zappol_base", pool, k]`. -/
  epoch : Nat

/-- The instructions anyone can send after genesis. Each carries the transaction's fee payer as
`caller`, to state that no outcome depends on who sends it. Reprice / compound carry the live
envelope and active bin, and the ATA balances before and after the add CPI (`deploy_idle`). -/
inductive Op where
  | observe (caller : Nat) (slot : Nat) (active : Int)
  | reprice (caller : Nat) (now lo hi active : Int) (preX preY postX postY : Nat)
  | compound (caller : Nat) (lo hi active : Int) (preX preY postX postY : Nat)

/-- `deploy_idle`'s post-condition (lib.rs:853-869). -/
def deployed (preX preY postX postY : Nat) : Bool := nonStranding preX postX && nonStranding preY postY

/-- `Ix 1` (lib.rs:1038-1062). `obs_count` uses `saturating_add` on `u32`. -/
def stepObserve (s : St) (slot : Nat) (active : Int) : Except Nat St :=
  match observeStep s.q s.lastObs slot s.p.minObs active s.p.maxStep s.p.alpha with
  | .error x => .error x
  | .ok q' => .ok { s with q := q', lastObs := slot, obs := min (s.obs + 1) (U32_MOD - 1) }

/-- `Ix 2` after its CPIs (v1.1). A roll advances `position_epoch` with `checked_add` on `u32`. -/
def stepReprice (s : St) (now lo hi active : Int) (preX preY postX postY : Nat) : Except Nat St :=
  match planReprice s.q s.center s.floor s.p.hw s.p.drift s.p.mode s.p.inv s.obs now s.lastTs s.p.cooldown lo hi active with
  | .error x => .error x
  | .ok r =>
    if r.2.2.2.2.1 && decide (U32_MOD ≤ s.epoch + 1) then .error ERR_MATH
    else if deployed preX preY postX postY = false then .error ERR_STRANDED_LIQUIDITY
    else .ok { s with center := r.2.2.2.1, floor := r.2.2.1, lastTs := now, count := s.count + 1,
                      epoch := if r.2.2.2.2.1 then s.epoch + 1 else s.epoch }

/-- `Ix 3` (lib.rs:1155-1164): no state change. -/
def stepCompound (s : St) (lo hi active : Int) (preX preY postX postY : Nat) : Except Nat St :=
  match planCompound s.center s.p.hw lo hi active with
  | .error x => .error x
  | .ok _ => if deployed preX preY postX postY = false then .error ERR_STRANDED_LIQUIDITY else .ok s

def step (s : St) : Op → Except Nat St
  | .observe _ slot active => stepObserve s slot active
  | .reprice _ now lo hi active px py qx qy => stepReprice s now lo hi active px py qx qy
  | .compound _ lo hi active px py qx qy => stepCompound s lo hi active px py qx qy

/-- A sequence of transactions: a reverted one leaves the pool as it was. -/
def run (s : St) : List Op → St
  | [] => s
  | op :: ops => run (match step s op with | .ok s' => s' | .error _ => s) ops

/-! ## Supporting lemmas -/

/-- Accepted parameters are inside the documented bounds. -/
theorem validate_params_bounds {hw drift cooldown minObs maxStep alpha ratchet strategy inv : Nat}
    (h : validateParams hw drift cooldown minObs maxStep alpha ratchet strategy inv = .ok ()) :
    1 ≤ hw ∧ hw ≤ 34 ∧ 2 ≤ drift ∧ 60 ≤ cooldown ∧ 5 ≤ minObs ∧ 1 ≤ maxStep ∧ maxStep ≤ 20 ∧
    500 ≤ alpha ∧ alpha ≤ 5000 ∧ ratchet ≤ 1 ∧ 6 ≤ strategy ∧ strategy ≤ 8 ∧ inv ≤ 1 := by
  unfold validateParams at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · omega

theorem clampStep_abs_le (raw : Int) (m : Nat) : (clampStep raw m).natAbs ≤ m := by
  unfold clampStep; split <;> (try split) <;> omega

/-- One observation's Q16 magnitude is at most `maxStep * 2^16` whenever `alpha <= 10_000`. -/
theorem stepMag_le (q active : Int) (maxStep alpha : Nat) (ha : alpha ≤ 10000) :
    stepMag (obsDelta q active maxStep) alpha ≤ maxStep * 65536 := by
  unfold stepMag obsDelta
  have h1 := clampStep_abs_le (active - ewmaBin q) maxStep
  have h2 : (clampStep (active - ewmaBin q) maxStep).natAbs * 65536 * alpha ≤
      10000 * (maxStep * 65536) := by
    have : (clampStep (active - ewmaBin q) maxStep).natAbs * 65536 ≤ maxStep * 65536 :=
      Nat.mul_le_mul_right 65536 h1
    calc (clampStep (active - ewmaBin q) maxStep).natAbs * 65536 * alpha
        ≤ maxStep * 65536 * alpha := Nat.mul_le_mul_right alpha this
      _ ≤ maxStep * 65536 * 10000 := Nat.mul_le_mul_left _ ha
      _ = 10000 * (maxStep * 65536) := Nat.mul_comm _ _
  exact Nat.div_le_of_le_mul h2

/-- An accepted observation moves the Q16 EWMA by at most `maxStep * 2^16`, for any spot bin. -/
theorem observe_step_bound {q q' : Int} {last slot minObs maxStep alpha : Nat} {active : Int}
    (ha : alpha ≤ 10000) (h : observeStep q last slot minObs active maxStep alpha = .ok q') :
    (q' - q).natAbs ≤ maxStep * 65536 := by
  have hm := stepMag_le q active maxStep alpha ha
  unfold observeStep at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h; omega
      · cases h
    · split at h
      · cases h; omega
      · cases h

/-- Floor division by `2^16` turns a Q16 distance bound into a bin distance bound. -/
theorem ewmaBin_shift_le {a b : Int} {m : Nat} (h : (a - b).natAbs ≤ m * 65536) :
    (ewmaBin a - ewmaBin b).natAbs ≤ m := by
  unfold ewmaBin; omega

theorem stepObserve_q {s s' : St} {slot : Nat} {active : Int} (h : stepObserve s slot active = .ok s') :
    observeStep s.q s.lastObs slot s.p.minObs active s.p.maxStep s.p.alpha = .ok s'.q ∧ s'.p = s.p ∧
    s'.floor = s.floor ∧ s'.epoch = s.epoch := by
  unfold stepObserve at h
  split at h
  · cases h
  · rename_i q' hq; cases h; exact ⟨hq, rfl, rfl, rfl⟩

theorem stepReprice_fields {s s' : St} {now lo hi active : Int} {px py qx qy : Nat}
    (h : stepReprice s now lo hi active px py qx qy = .ok s') :
    s'.q = s.q ∧ s'.p = s.p ∧ deployed px py qx qy = true ∧
    ∃ r, planReprice s.q s.center s.floor s.p.hw s.p.drift s.p.mode s.p.inv s.obs now s.lastTs
        s.p.cooldown lo hi active = .ok r ∧ s'.floor = r.2.2.1 ∧
        s'.epoch = (if r.2.2.2.2.1 then s.epoch + 1 else s.epoch) ∧
        (r.2.2.2.2.1 = true → s.epoch + 1 < U32_MOD) := by
  unfold stepReprice at h
  split at h
  · cases h
  · rename_i r hr
    split at h
    · cases h
    · rename_i hov
      split at h
      · cases h
      · rename_i hd; cases h
        refine ⟨rfl, rfl, by simpa using hd, r, hr, rfl, rfl, ?_⟩
        intro hroll
        simp only [hroll, Bool.true_and, decide_eq_true_eq] at hov
        omega

theorem stepCompound_eq {s s' : St} {lo hi active : Int} {px py qx qy : Nat}
    (h : stepCompound s lo hi active px py qx qy = .ok s') : s' = s ∧ deployed px py qx qy = true := by
  unfold stepCompound at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hd; cases h; exact ⟨rfl, by simpa using hd⟩

/-- `clamp_target` never leaves the position envelope and never widens beyond `2*hw + 1` bins. -/
theorem clampTarget_within {center lo hi mn mx : Int} {hw : Nat}
    (h : clampTarget center hw lo hi = .ok (mn, mx)) : lo ≤ mn ∧ mn ≤ mx ∧ mx ≤ hi ∧ mx - mn ≤ 2 * hw := by
  unfold clampTarget at h
  split at h
  · cases h
  · split at h
    · cases h; split <;> omega
    · split at h
      · cases h; split <;> omega
      · cases h; omega

/-- A reprice deploys into `[e - hw, e + hw]` around the EWMA bin, which contains the live active bin.
Without a roll the range lies inside the current position; with a roll the new position is
`[e - 34, e + 34]`, which contains the range whenever `hw <= 34` (enforced at genesis). -/
theorem planReprice_target {q center floor now last lo hi active : Int}
    {hw drift mode cooldown obs : Nat} {inv : Bool} {r : Int × Int × Int × Int × Bool × Int}
    (h : planReprice q center floor hw drift mode inv obs now last cooldown lo hi active = .ok r) :
    r.1 ≤ active ∧ active ≤ r.2.1 ∧ r.2.1 - r.1 = 2 * (hw : Int) ∧ r.2.2.2.1 = ewmaBin q ∧
    (r.2.2.2.2.1 = false → lo ≤ r.1 ∧ r.2.1 ≤ hi ∧ r.2.2.2.2.2 = lo) ∧
    (r.2.2.2.2.1 = true → r.2.2.2.2.2 = ewmaBin q - 34 ∧
      (hw ≤ 34 → r.2.2.2.2.2 ≤ r.1 ∧ r.2.1 ≤ r.2.2.2.2.2 + 68)) := by
  unfold planReprice at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  unfold repriceTail at h
  split at h; · cases h
  rename_i hin
  split at h; · cases h
  cases h
  generalize ewmaBin q = e at hin ⊢
  simp only [activeIn, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_false] at hin
  cases hf : fitsIn e hw lo hi
  · have hl : newLower e hw lo hi = e - 34 := by simp [newLower, hf, POSITION_HALF_WIDTH]
    refine ⟨hin.1, hin.2, by dsimp only; omega, rfl, fun h => by simp at h, fun _ => ⟨hl, fun _ => ?_⟩⟩
    dsimp only; rw [hl]; omega
  · have hf' := hf
    simp only [fitsIn, Bool.and_eq_true, decide_eq_true_eq] at hf'
    have hl : newLower e hw lo hi = lo := by simp [newLower, hf]
    exact ⟨hin.1, hin.2, by dsimp only; omega, rfl, fun _ => ⟨hf'.1, hf'.2, hl⟩, fun h => by simp at h⟩

/-- Ratchet monotonicity of one accepted `plan_reprice` under `ratchet_mode = 1`. -/
theorem planReprice_floor {q center floor now last lo hi active : Int}
    {hw drift cooldown obs : Nat} {inv : Bool} {r : Int × Int × Int × Int × Bool × Int}
    (h : planReprice q center floor hw drift 1 inv obs now last cooldown lo hi active = .ok r) :
    (inv = false → floor ≤ r.2.2.1) ∧ (inv = true → r.2.2.1 ≤ floor) := by
  unfold planReprice at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  unfold repriceTail at h
  split at h; · cases h
  split at h; · cases h
  rename_i nf hr
  cases h
  unfold ratchetFloor at hr
  simp only [Nat.one_ne_zero, ↓reduceIte] at hr
  cases inv
  · simp only [↓reduceIte] at hr
    split at hr
    · cases hr
    · cases hr; constructor
      · intro _; dsimp only; omega
      · intro hc; cases hc
  · simp only [Bool.true_eq_false, ↓reduceIte] at hr
    split at hr
    · cases hr
    · cases hr; constructor
      · intro hc; cases hc
      · intro _; dsimp only; omega

/-- No step lowers `position_epoch`, and none raises it by more than one. -/
theorem step_epoch {s s' : St} {op : Op} (hs : step s op = .ok s') :
    s.epoch ≤ s'.epoch ∧ s'.epoch ≤ s.epoch + 1 := by
  cases op with
  | observe c slot active =>
    have h := (stepObserve_q hs).2.2.2; omega
  | reprice c now lo hi active px py qx qy =>
    have ⟨_, _, _, r, _, _, he, _⟩ := stepReprice_fields hs
    rw [he]; split <;> omega
  | compound c lo hi active px py qx qy =>
    rw [(stepCompound_eq hs).1]; omega

theorem run_epoch_monotone (s : St) (ops : List Op) : s.epoch ≤ (run s ops).epoch := by
  induction ops generalizing s with
  | nil => exact Nat.le_refl _
  | cons op ops ih =>
    simp only [run]
    split
    · rename_i s' hs
      exact Nat.le_trans (step_epoch hs).1 (ih s')
    · exact ih s

/-- One transaction (accepted) moves the Q16 EWMA by at most `maxStep * 2^16` and keeps the params. -/
theorem step_q_bound {s s' : St} {op : Op} (ha : s.p.alpha ≤ 10000) (hs : step s op = .ok s') :
    s'.p = s.p ∧ (s'.q - s.q).natAbs ≤ s.p.maxStep * 65536 := by
  cases op with
  | observe c slot active =>
    have ⟨hq, hp, _⟩ := stepObserve_q hs
    exact ⟨hp, observe_step_bound ha hq⟩
  | reprice c now lo hi active px py qx qy =>
    have ⟨hq, hp, _⟩ := stepReprice_fields hs
    refine ⟨hp, ?_⟩; rw [hq]; simp
  | compound c lo hi active px py qx qy =>
    have ⟨he, _⟩ := stepCompound_eq hs
    subst he; exact ⟨rfl, by simp⟩

/-- Over any sequence of transactions the Q16 EWMA moves by at most `length * maxStep * 2^16`. -/
theorem run_q_bound (s : St) (ops : List Op) (ha : s.p.alpha ≤ 10000) :
    ((run s ops).q - s.q).natAbs ≤ ops.length * (s.p.maxStep * 65536) := by
  induction ops generalizing s with
  | nil => simp [run]
  | cons op ops ih =>
    simp only [run, List.length_cons, Nat.add_mul, Nat.one_mul]
    split
    · rename_i s' hs
      have hp := step_q_bound ha hs
      have h1 := ih s' (by rw [hp.1]; exact ha)
      rw [hp.1] at h1
      have h2 := hp.2
      generalize s.p.maxStep * 65536 = M at h1 h2 ⊢
      generalize ops.length * M = K at h1 ⊢
      generalize (run s' ops).q = A at h1 ⊢
      generalize s'.q = B at h1 h2
      generalize s.q = C at h2 ⊢
      omega
    · have h1 := ih s ha
      generalize s.p.maxStep * 65536 = M at h1 ⊢
      generalize ops.length * M = K at h1 ⊢
      generalize (run s ops).q = A at h1 ⊢
      generalize s.q = C at h1 ⊢
      omega

/-! ## S1-S4 -/

/-- **S3 (flash-loan single-slot immunity).**
(a) `ObserveOracle` is refused in the slot of the previous observation, and in every slot before
`last_obs_slot + min_obs_slots` (`min_obs_slots >= 5` at genesis), so a same-slot price spike cannot be
observed twice, and cannot be observed at all in the slot that follows an observation.
(b) Across any sequence of `k` transactions (observations at any slots, with any spot bins, e.g. a spike to
`+-2^20`, interleaved with reprices and compounds, accepted or reverted), the EWMA bin moves by at most
`k * max_step_bins`. -/
theorem S3_flash_loan_single_slot_immunity :
    (∀ (q : Int) (last slot minObs : Nat) (active : Int) (maxStep alpha : Nat),
      1 ≤ minObs → last + minObs < U64_MOD → slot < last + minObs →
      observeStep q last slot minObs active maxStep alpha = .error ERR_OBS_TOO_SOON) ∧
    (∀ (s : St) (ops : List Op), s.p.alpha ≤ 10000 →
      (ewmaBin (run s ops).q - ewmaBin s.q).natAbs ≤ ops.length * s.p.maxStep) := by
  constructor
  · intro q last slot minObs active maxStep alpha _ hlt hs
    unfold observeStep satAddU64
    simp only [hlt, ↓reduceIte, hs]
  · intro s ops ha
    apply ewmaBin_shift_le
    rw [Nat.mul_assoc]
    exact run_q_bound s ops ha

/-- **S2 (zero admin, ratchet monotonicity).**
* No instruction after genesis depends on who sends it: every step is the same function of the pool
  and the chain for any two callers (no signer is read in `Ix 1..3`, lib.rs:1038-1164).
* No sequence of transactions changes the genesis parameters (no instruction writes bytes 0..218).
* Under `ratchet_mode = 1`, across any sequence of transactions, the floor only moves with the price:
  up for a canonical pool, down for an inverted one. -/
theorem S2_zero_admin_and_ratchet_monotonicity :
    (∀ (s : St) (c1 c2 slot : Nat) (active : Int),
      step s (.observe c1 slot active) = step s (.observe c2 slot active)) ∧
    (∀ (s : St) (c1 c2 : Nat) (now lo hi active : Int) (px py qx qy : Nat),
      step s (.reprice c1 now lo hi active px py qx qy) = step s (.reprice c2 now lo hi active px py qx qy)) ∧
    (∀ (s : St) (c1 c2 : Nat) (lo hi active : Int) (px py qx qy : Nat),
      step s (.compound c1 lo hi active px py qx qy) = step s (.compound c2 lo hi active px py qx qy)) ∧
    (∀ (s : St) (ops : List Op), (run s ops).p = s.p) ∧
    (∀ (s : St) (ops : List Op), s.p.mode = 1 →
      (s.p.inv = false → s.floor ≤ (run s ops).floor) ∧ (s.p.inv = true → (run s ops).floor ≤ s.floor)) := by
  refine ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro s ops
    induction ops generalizing s with
    | nil => rfl
    | cons op ops ih =>
      simp only [run]
      split
      · rename_i s' hs
        rw [ih s']
        cases op with
        | observe c slot active => exact (stepObserve_q hs).2.1
        | reprice c now lo hi active px py qx qy => exact (stepReprice_fields hs).2.1
        | compound c lo hi active px py qx qy => rw [(stepCompound_eq hs).1]
      · exact ih s
  · intro s ops hm
    induction ops generalizing s with
    | nil => exact ⟨fun _ => Int.le_refl _, fun _ => Int.le_refl _⟩
    | cons op ops ih =>
      simp only [run]
      split
      · rename_i s' hs
        have hstep : s'.p = s.p ∧ (s.p.inv = false → s.floor ≤ s'.floor) ∧ (s.p.inv = true → s'.floor ≤ s.floor) := by
          cases op with
          | observe c slot active =>
            have ⟨_, hp, hf, _⟩ := stepObserve_q hs
            rw [hf]; exact ⟨hp, fun _ => Int.le_refl _, fun _ => Int.le_refl _⟩
          | reprice c now lo hi active px py qx qy =>
            have ⟨_, hp, _, r, hr, hf, _⟩ := stepReprice_fields hs
            rw [hm] at hr
            have hfl := planReprice_floor hr
            rw [hf]
            exact ⟨hp, hfl.1, hfl.2⟩
          | compound c lo hi active px py qx qy =>
            rw [(stepCompound_eq hs).1]; exact ⟨rfl, fun _ => Int.le_refl _, fun _ => Int.le_refl _⟩
        have ih' := ih s' (by rw [hstep.1]; exact hm)
        rw [hstep.1] at ih'
        exact ⟨fun hi => Int.le_trans (hstep.2.1 hi) (ih'.1 hi), fun hi => Int.le_trans (ih'.2 hi) (hstep.2.2 hi)⟩
      · exact ih s hm

/-- **S4 (non-stranding redeployment).** Every accepted `CrankReprice` (and `CompoundFees`) leaves, of each
token, at most 2% of what was available idle in the pool's ATAs after the add CPI (`post * 100 <= pre * 2`),
or at most `STRAND_DUST = 256` base units of rounding dust (v1.1; Meteora's per-bin rounding leaves a few
units, and a side holding only dust cannot be placed at all). -/
theorem S4_non_stranding_redeployment :
    (∀ (s s' : St) (now lo hi active : Int) (px py qx qy : Nat),
      stepReprice s now lo hi active px py qx qy = .ok s' →
        (qx ≤ STRAND_DUST ∨ qx * 100 ≤ px * 2) ∧ (qy ≤ STRAND_DUST ∨ qy * 100 ≤ py * 2)) ∧
    (∀ (s s' : St) (lo hi active : Int) (px py qx qy : Nat),
      stepCompound s lo hi active px py qx qy = .ok s' →
        (qx ≤ STRAND_DUST ∨ qx * 100 ≤ px * 2) ∧ (qy ≤ STRAND_DUST ∨ qy * 100 ≤ py * 2)) := by
  constructor
  · intro s s' now lo hi active px py qx qy h
    have hd := (stepReprice_fields h).2.2.1
    simp only [deployed, nonStranding, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd
    exact hd
  · intro s s' lo hi active px py qx qy h
    have hd := (stepCompound_eq h).2
    simp only [deployed, nonStranding, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd
    exact hd

/-- **S5 (unbounded rolling, v1.1).**
(a) No distance ceiling: whatever the distance between the EWMA bin `e` and the current position, once the
    gates pass (observations, cooldown, drift) and the live active bin is inside `[e - hw, e + hw]`, a reprice
    (ratchet off) is accepted; if the range no longer fits the position it rolls to `[e - 34, e + 34]`.
(b) Every accepted reprice lands the range inside the position it deploys into (old or rolled).
(c) Each accepted roll advances `position_epoch` by exactly one (below `2^32`) and nothing ever lowers it, so
    every roll signs with a base PDA `["zappol_base", pool, epoch]` that no earlier roll used. -/
theorem S5_unbounded_rolling :
    (∀ (q center floor now last lo hi active : Int) (hw drift cooldown obs : Nat) (inv : Bool),
      MIN_OBS_FOR_REPRICE ≤ obs → satAddI64 last cooldown ≤ now → drift ≤ (ewmaBin q - center).natAbs →
      lo ≤ hi → hw ≤ 34 → I32_MIN ≤ lo → hi ≤ I32_MAX →
      I32_MIN ≤ ewmaBin q - 34 → ewmaBin q + 34 ≤ I32_MAX →
      ewmaBin q - hw ≤ active → active ≤ ewmaBin q + hw →
      ∃ r, planReprice q center floor hw drift 0 inv obs now last cooldown lo hi active = .ok r ∧
        r.1 = ewmaBin q - hw ∧ r.2.1 = ewmaBin q + hw ∧
        (fitsIn (ewmaBin q) hw lo hi = false → r.2.2.2.2.1 = true ∧ r.2.2.2.2.2 = ewmaBin q - 34)) ∧
    (∀ (q center floor now last lo hi active : Int) (hw drift mode cooldown obs : Nat) (inv : Bool) r,
      planReprice q center floor hw drift mode inv obs now last cooldown lo hi active = .ok r → hw ≤ 34 →
        r.1 ≤ active ∧ active ≤ r.2.1 ∧
        (if r.2.2.2.2.1 then r.2.2.2.2.2 ≤ r.1 ∧ r.2.1 ≤ r.2.2.2.2.2 + 68 else lo ≤ r.1 ∧ r.2.1 ≤ hi)) ∧
    (∀ (s s' : St) (now lo hi active : Int) (px py qx qy : Nat),
      stepReprice s now lo hi active px py qx qy = .ok s' →
        ∃ r, planReprice s.q s.center s.floor s.p.hw s.p.drift s.p.mode s.p.inv s.obs now s.lastTs
          s.p.cooldown lo hi active = .ok r ∧
          (r.2.2.2.2.1 = true → s'.epoch = s.epoch + 1 ∧ s'.epoch < U32_MOD) ∧
          (r.2.2.2.2.1 = false → s'.epoch = s.epoch)) ∧
    (∀ (s : St) (ops : List Op), s.epoch ≤ (run s ops).epoch) := by
  refine ⟨?_, ?_, ?_, run_epoch_monotone⟩
  · intro q center floor now last lo hi active hw drift cooldown obs inv hobs hcd hdr henv hhw hlo hhi hr1 hr2 ha1 ha2
    have h1 : ¬ obs < MIN_OBS_FOR_REPRICE := by omega
    have h2 : ¬ now < satAddI64 last cooldown := by omega
    have h3 : ¬ (ewmaBin q - center).natAbs < drift := by omega
    have h4 : ¬ hi < lo := by omega
    have h5 : outOfI32 (ewmaBin q) hw lo hi = false := by
      unfold outOfI32 newLower newUpper POSITION_HALF_WIDTH
      generalize ewmaBin q = e at *
      cases fitsIn e hw lo hi <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff, decide_eq_false_iff_not] <;>
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> omega
    have h6 : activeIn active (ewmaBin q - hw, ewmaBin q + hw) = true := by
      simp only [activeIn, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨ha1, ha2⟩
    unfold planReprice repriceTail
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, ratchetFloor]
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    intro hf
    simp only [hf, Bool.not_false, newLower, Bool.false_eq_true, ↓reduceIte, POSITION_HALF_WIDTH, and_self]
  · intro q center floor now last lo hi active hw drift mode cooldown obs inv r h hhw
    have t := planReprice_target h
    refine ⟨t.1, t.2.1, ?_⟩
    cases hroll : r.2.2.2.2.1
    · have := t.2.2.2.2.1 hroll; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨this.1, this.2.1⟩
    · have := (t.2.2.2.2.2 hroll).2 hhw; simp only [↓reduceIte]; exact this
  · intro s s' now lo hi active px py qx qy h
    have ⟨_, _, _, r, hr, _, he, hlt⟩ := stepReprice_fields h
    refine ⟨r, hr, fun hroll => ?_, fun hroll => ?_⟩
    · rw [he, hroll]; exact ⟨rfl, by simpa using hlt hroll⟩
    · rw [he, hroll]; rfl

/-! ## S1: account binding and the CPIs the program can emit -/

/-- Fixed program ids (any distinct naturals; only equality matters). -/
structure Ids where
  meteora : Nat
  eventAuthority : Nat
  memo : Nat

/-- The accounts of `Ix 2` / `Ix 3`: the common block, and (v1.1, `Ix 2`) the roll block. -/
structure Accts where
  pool : Nat
  lbPair : Nat
  position : Nat
  mintX : Nat
  mintY : Nat
  ataX : Nat
  ataY : Nat
  reserveX : Nat
  reserveY : Nat
  tpX : Nat
  tpY : Nat
  memo : Nat
  eventAuthority : Nat
  meteora : Nat
  rentVault : Nat
  newPosition : Nat

/-- What the pool stores (genesis, plus the current position), and its rent vault PDA
`["zappol_rent", pool]` (a function of the pool alone). -/
structure Stored where
  lbPair : Nat
  position : Nat
  mintX : Nat
  mintY : Nat
  ataX : Nat
  ataY : Nat
  rentVault : Nat

/-- What the live LbPair records (`read_lb_pair`), and each mint's owning token program. -/
structure LbView where
  mintX : Nat
  mintY : Nat
  reserveX : Nat
  reserveY : Nat
  ownerX : Nat
  ownerY : Nat

/-- `bind_common` followed by `bind_pool_accounts`: the conditions under which the program proceeds;
any other account list reverts. -/
def BindOk (ids : Ids) (a : Accts) (st : Stored) (lb : LbView) : Prop :=
  a.meteora = ids.meteora ∧ a.eventAuthority = ids.eventAuthority ∧ a.memo = ids.memo ∧
  a.mintX = lb.mintX ∧ a.mintY = lb.mintY ∧ a.tpX = lb.ownerX ∧ a.tpY = lb.ownerY ∧
  a.reserveX = lb.reserveX ∧ a.reserveY = lb.reserveY ∧
  a.lbPair = st.lbPair ∧ a.position = st.position ∧ a.mintX = st.mintX ∧ a.mintY = st.mintY ∧
  a.ataX = st.ataX ∧ a.ataY = st.ataY

/-- The roll-block checks of `Ix 2`, made only when the plan rolls: the rent vault re-derives from the pool
(`create_program_address` with the stored bump) and the new position is not the current one. -/
def RollOk (a : Accts) (st : Stored) : Prop := a.rentVault = st.rentVault ∧ a.newPosition ≠ a.position

/-- Meteora instructions the program builds. -/
inductive Kind where
  | add
  | remove
  | claim
  | close
  | initPda
deriving DecidableEq

/-- One CPI: target program, kind, the token accounts it names (user = `c.ata_x/y`, reserve =
`c.reserve_x/y`), the position it closes, the rent account (close: rent receiver; init: payer) and the
position it creates. -/
structure Cpi where
  program : Nat
  kind : Kind
  userX : Nat
  userY : Nat
  reserveX : Nat
  reserveY : Nat
  position : Nat
  rentAcct : Nat
  newPosition : Nat

def mk (a : Accts) (k : Kind) : Cpi :=
  ⟨a.meteora, k, a.ataX, a.ataY, a.reserveX, a.reserveY, a.position, a.rentVault, a.newPosition⟩

/-- The CPIs of each post-genesis instruction, in order: `Ix 1` none; `Ix 2` claim, remove, add, or with a
roll claim, remove, close, init_pda, add; `Ix 3` claim, add. No instruction emits a token or lamport
transfer of its own. -/
def cpisOf : Nat → Bool → Accts → List Cpi
  | 2, false, a => [mk a .claim, mk a .remove, mk a .add]
  | 2, true, a => [mk a .claim, mk a .remove, mk a .close, mk a .initPda, mk a .add]
  | 3, _, a => [mk a .claim, mk a .add]
  | _, _, _ => []

/-- Token movements of a CPI, `(from, to)`: add moves user -> reserve; remove and claim move
reserve -> user; close and init_pda move no tokens (Meteora's semantics for these instructions). -/
def flows (c : Cpi) : List (Nat × Nat) :=
  if c.kind = .add then [(c.userX, c.reserveX), (c.userY, c.reserveY)]
  else if c.kind = .close ∨ c.kind = .initPda then []
  else [(c.reserveX, c.userX), (c.reserveY, c.userY)]

/-- Lamport movements of a CPI: close moves the closed position's rent to the rent receiver, init_pda
moves rent from the payer into the new position; the others move none. -/
def lamportFlows (c : Cpi) : List (Nat × Nat) :=
  if c.kind = .close then [(c.position, c.rentAcct)]
  else if c.kind = .initPda then [(c.rentAcct, c.newPosition)]
  else []

/-- A token movement is between the pool's ATAs (stored at genesis) and the LbPair's reserves. -/
def TokFlowOk (st : Stored) (lb : LbView) (f : Nat × Nat) : Prop :=
  ((f.1 = st.ataX ∨ f.1 = st.ataY) → (f.2 = lb.reserveX ∨ f.2 = lb.reserveY)) ∧
  ((f.1 = lb.reserveX ∨ f.1 = lb.reserveY) ∨ (f.1 = st.ataX ∨ f.1 = st.ataY)) ∧
  ((f.2 = lb.reserveX ∨ f.2 = lb.reserveY) ∨ (f.2 = st.ataX ∨ f.2 = st.ataY))

/-- A lamport movement is the current position's rent into the pool's rent vault, or rent out of that
vault into the newly created position (never the current one). -/
def LamFlowOk (a : Accts) (st : Stored) (f : Nat × Nat) : Prop :=
  (f.1 = st.position ∧ f.2 = st.rentVault) ∨
  (f.1 = st.rentVault ∧ f.2 = a.newPosition ∧ a.newPosition ≠ st.position)

/-- **S1 (no principal extraction).** Assume the LbPair's reserves are not the pool's own ATAs (they are
Meteora PDAs; the ATAs are ATA-program PDAs of the pool). For any instruction, with or without a roll, and
any accounts the binding accepts, every CPI the program emits targets the Meteora DLMM program, and:
* every token movement it requests is between the pool's own ATAs (fixed at genesis) and the reserves the
  live LbPair records: nothing leaves the ATAs except into those reserves, and nothing leaves the reserves
  except into the ATAs;
* every lamport movement it requests (v1.1 roll) is the current position's rent into the pool's own rent
  vault, or rent out of that vault into the newly created position (never the current one). -/
theorem S1_no_principal_extraction (ids : Ids) (a : Accts) (st : Stored) (lb : LbView) (ix : Nat) (roll : Bool)
    (hb : BindOk ids a st lb) (hr : roll = true → RollOk a st)
    (hd : lb.reserveX ≠ st.ataX ∧ lb.reserveX ≠ st.ataY ∧ lb.reserveY ≠ st.ataX ∧ lb.reserveY ≠ st.ataY) :
    ∀ c ∈ cpisOf ix roll a, c.program = ids.meteora ∧
      (∀ f ∈ flows c, TokFlowOk st lb f) ∧ (∀ f ∈ lamportFlows c, LamFlowOk a st f) := by
  obtain ⟨hm, _, _, _, _, _, _, hrx, hry, _, hpos, _, _, hax, hay⟩ := hb
  intro c hc
  have htok : ∀ k, c = mk a k → ∀ f ∈ flows c, TokFlowOk st lb f := by
    intro k hk f hf
    subst hk
    unfold TokFlowOk
    have := hd
    cases k <;> simp [flows, mk] at hf <;> rcases hf with hf | hf <;> subst hf <;> dsimp only <;> omega
  have hnolam : ∀ k, k ≠ .close → k ≠ .initPda → lamportFlows (mk a k) = [] := by
    intro k h1 h2; simp [lamportFlows, mk, h1, h2]
  have hlam : RollOk a st → ∀ k, c = mk a k → ∀ f ∈ lamportFlows c, LamFlowOk a st f := by
    intro ⟨hv, hn⟩ k hk f hf
    subst hk
    unfold LamFlowOk
    cases k <;> simp [lamportFlows, mk] at hf <;> subst hf
    · exact Or.inl ⟨hpos, hv⟩
    · exact Or.inr ⟨hv, rfl, hpos ▸ hn⟩
  have hall : (roll = true → RollOk a st) → ∀ k, c = mk a k → (k = .close ∨ k = .initPda → roll = true) →
      c.program = ids.meteora ∧ (∀ f ∈ flows c, TokFlowOk st lb f) ∧ (∀ f ∈ lamportFlows c, LamFlowOk a st f) := by
    intro hro k hk hkr
    refine ⟨by rw [hk]; exact hm, htok k hk, ?_⟩
    by_cases h1 : k = .close
    · exact hlam (hro (hkr (Or.inl h1))) k hk
    · by_cases h2 : k = .initPda
      · exact hlam (hro (hkr (Or.inr h2))) k hk
      · rw [hk, hnolam k h1 h2]; intro f hf; cases hf
  cases ix with
  | zero => simp [cpisOf] at hc
  | succ n =>
    cases n with
    | zero => simp [cpisOf] at hc
    | succ n =>
      cases n with
      | zero =>
        cases roll
        · simp only [cpisOf, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with h | h | h <;> exact hall hr _ h (by intro hk; rcases hk with hk | hk <;> cases hk)
        · simp only [cpisOf, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with h | h | h | h | h <;> exact hall hr _ h (fun _ => rfl)
      | succ n =>
        cases n with
        | zero =>
          simp only [cpisOf, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with h | h <;> exact hall hr _ h (by intro hk; rcases hk with hk | hk <;> cases hk)
        | succ n => simp [cpisOf] at hc

end ZapLabs.Pol
