import ZapLabs.Prelude

/-!
# ZAPPOS01 (vault program) — settlement, sovereign exit and the config timelock

Source: `program/src/lib.rs` (ZAPPOS01, mainnet `BFsp8HhY7QvnVm9kpCgvBeJ4VmGXhxCjzbehcq22NEws`,
immutable). Line numbers below refer to that file at git commit `7eda7ff`.

## What is modelled, and what is not
* Pubkeys are modelled as `Nat` identifiers, with `0` standing for `ZERO_PUBKEY` (`[0u8; 32]`).
* Account-ownership, PDA-derivation, discriminator and data-length checks are *assumed to have
  passed* (they are byte comparisons, not arithmetic); every arithmetic step, every signer /
  authority / keeper check and every branch that decides who gets paid is modelled.
* Lamport balances are `u64`; a transaction that errors is reverted by the Solana runtime, so the
  models return `Except.error` and produce no state.
* `owner_dest`, `treasury_dest` and `vault_pda` are assumed to be three distinct accounts.
-/

namespace ZapLabs.Vault
open ZapLabs

/-- `MAX_FEE_BPS` — `program/src/lib.rs:26`. -/
def MAX_FEE_BPS : Nat := 200
/-- `CONFIG_TIMELOCK_SECONDS = 48 * 3600` — `program/src/lib.rs:28`. -/
def CONFIG_TIMELOCK_SECONDS : Int := 48 * 3600
/-- `CONFIG_PROPOSAL_EXPIRY_SECONDS = 7 * 24 * 3600` — `program/src/lib.rs:30`. -/
def CONFIG_PROPOSAL_EXPIRY_SECONDS : Int := 7 * 24 * 3600
/-- Rent-exempt minimum of a 0-byte system account (`Rent::default().minimum_balance(0)`). -/
def RENT_EXEMPT_ZERO_DATA : Nat := 890880

theorem timelock_is_172800 : CONFIG_TIMELOCK_SECONDS = 172800 := by decide

/-- On-chain `Config` PDA contents (`program/src/lib.rs:41-52`). -/
structure Config where
  authority : Nat
  keeper0 : Nat
  keeper1 : Nat
  keeper2 : Nat
  treasury : Nat
  feeBps : Nat
  nonce : Nat
  deriving Repr, DecidableEq

/-- `is_authorized_keeper` — `program/src/lib.rs:210-216`. -/
def isAuthorizedKeeper (c : Config) (caller : Nat) : Bool :=
  caller != 0 && (caller == c.keeper0 || caller == c.keeper1 || caller == c.keeper2)

/-- `assert_caller_allowed` — `program/src/lib.rs:218-234`. -/
def callerAllowed (c : Config) (caller owner : Nat) (ownerLocked : Bool) : Bool :=
  caller == owner || (!ownerLocked && isAuthorizedKeeper c caller)

/-! ## Ix 4: SettleSolToOwner (`program/src/lib.rs:795-889`) -/

structure SettleIn where
  callerIsSigner : Bool
  caller : Nat
  /-- `vault.owner` (`vd[8..40]`, line 823). -/
  owner : Nat
  /-- `vd[139] == 1` (line 823). -/
  ownerLocked : Bool
  /-- `vd[138] == STATUS_CLOSED` (lines 823, 848). -/
  statusClosed : Bool
  /-- `rest[0] == 1` (line 808). -/
  closeVault : Bool
  /-- `position_absent` (lines 844-847). -/
  positionAbsent : Bool
  /-- `accounts[3].key()` / `accounts[4].key()` (lines 806-807). -/
  ownerDest : Nat
  treasuryDest : Nat
  /-- `vault_pda.lamports()` (line 840). -/
  totalLamports : Nat
  /-- `Rent::minimum_balance(POS_SIZE)` (line 841). -/
  minRent : Nat
  ownerDestBal : Nat
  treasuryDestBal : Nat

structure SettleOut where
  distributable : Nat
  feeAmt : Nat
  ownerAmt : Nat
  vaultBal : Nat
  ownerBal : Nat
  treasuryBal : Nat
  closed : Bool
  deriving Repr, DecidableEq

/-- The lamport split of `ix_settle_sol_to_owner`, `program/src/lib.rs:848-869`.
Returns `(distributable, fee_lamports)`. -/
def settleSplit (canClose isOwner : Bool) (feeBps total minRent : Nat) : Nat × Nat :=
  -- lines 850-854
  let distributable := if canClose then total else satSubU64 total minRent
  -- lines 859-863
  let feeBasis := if canClose then satSubU64 distributable minRent else distributable
  -- lines 864-868 (`u128` product; `as u64` cast = `% 2^64`)
  let feeAmt := if isOwner || feeBps == 0 then 0
    else (feeBasis * min feeBps MAX_FEE_BPS / 10000) % U64_MOD
  (distributable, feeAmt)

/-- Faithful model of `ix_settle_sol_to_owner` (`program/src/lib.rs:795-889`). -/
def settle (c : Config) (i : SettleIn) : Except String SettleOut :=
  -- line 810
  if !i.callerIsSigner then .error "MissingRequiredSignature" else
  -- line 832 (`assert_caller_allowed`)
  if !callerAllowed c i.caller i.owner i.ownerLocked then .error "MissingRequiredSignature" else
  -- line 836
  if i.ownerDest != i.owner || i.treasuryDest != c.treasury then .error "IllegalOwner" else
  -- line 848
  let canClose := i.closeVault && (i.statusClosed || i.positionAbsent)
  let split := settleSplit canClose (i.caller == i.owner) c.feeBps i.totalLamports i.minRent
  let distributable := split.1
  let feeAmt := split.2
  -- lines 855-857: `Ok(())` with no state change
  if distributable == 0 then
    .ok ⟨0, 0, 0, i.totalLamports, i.ownerDestBal, i.treasuryDestBal, false⟩
  else
  -- line 869
  let ownerAmt := satSubU64 distributable feeAmt
  -- line 871
  let vaultBal := satSubU64 i.totalLamports distributable
  -- lines 872-875
  match checkedAddU64 i.ownerDestBal ownerAmt with
  | none => .error "ArithmeticOverflow"
  | some ownerBal =>
  -- lines 876-881
  if feeAmt > 0 then
    match checkedAddU64 i.treasuryDestBal feeAmt with
    | none => .error "ArithmeticOverflow"
    | some treasuryBal => .ok ⟨distributable, feeAmt, ownerAmt, vaultBal, ownerBal, treasuryBal, canClose⟩
  else .ok ⟨distributable, feeAmt, ownerAmt, vaultBal, ownerBal, i.treasuryDestBal, canClose⟩

/-- The fee never exceeds 2% of the fee basis; the `u128` product cannot overflow and the
`as u64` cast is lossless for any `u64` lamport balance. -/
theorem fee_le_two_percent (basis fee : Nat) (hb : basis < U64_MOD) :
    (basis * min fee MAX_FEE_BPS / 10000) % U64_MOD = basis * min fee MAX_FEE_BPS / 10000 ∧
    (basis * min fee MAX_FEE_BPS / 10000) * 10000 ≤ basis * 200 ∧
    basis * min fee MAX_FEE_BPS < U128_MOD := by
  have hm : min fee MAX_FEE_BPS ≤ 200 := Nat.min_le_right _ _
  have h1 : basis * min fee MAX_FEE_BPS ≤ basis * 200 := Nat.mul_le_mul_left _ hm
  have h2 : basis * min fee MAX_FEE_BPS / 10000 * 10000 ≤ basis * min fee MAX_FEE_BPS :=
    Nat.div_mul_le_self _ _
  unfold U64_MOD at hb; unfold U64_MOD U128_MOD
  refine ⟨Nat.mod_eq_of_lt ?_, by omega, by omega⟩
  omega

theorem fee_bound (B d fee : Nat) (hB : B ≤ d) (hd : d < U64_MOD) :
    (B * min fee MAX_FEE_BPS / 10000 % U64_MOD) * 10000 ≤ d * MAX_FEE_BPS := by
  obtain ⟨h1, h2, _⟩ := fee_le_two_percent B fee (Nat.lt_of_le_of_lt hB hd)
  rw [h1]
  exact Nat.le_trans h2 (Nat.mul_le_mul_right _ hB)

theorem settleSplit_spec (canClose isOwner : Bool) (feeBps total minRent : Nat)
    (hTot : total < U64_MOD) :
    (settleSplit canClose isOwner feeBps total minRent).1 ≤ total ∧
    (settleSplit canClose isOwner feeBps total minRent).2 * 10000 ≤
      (settleSplit canClose isOwner feeBps total minRent).1 * MAX_FEE_BPS ∧
    (isOwner = true → (settleSplit canClose isOwner feeBps total minRent).2 = 0) ∧
    (settleSplit canClose isOwner feeBps total minRent).1 =
      (if canClose then total else total - minRent) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold settleSplit satSubU64 <;> cases canClose <;> cases isOwner <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Bool.true_or, Bool.false_or] <;>
    (try split) <;>
    first
    | omega
    | simp
    | (exact fee_bound _ _ _ (by omega) (by omega))

/-- **Owner-only value conservation.** Every successful settlement:
* was authorised (caller is the vault owner, or an unlocked vault and a whitelisted keeper);
* pays only `vault.owner` and `config.treasury` (no third destination is possible);
* splits `distributable` exactly: `owner_amount + fee_amount = distributable`;
* conserves lamports: what leaves the vault is exactly what the two destinations receive;
* charges at most `MAX_FEE_BPS = 200` bps (2%) of `distributable`;
* never overflows or underflows (`u64` results, no saturation in effect). -/
theorem owner_only_value_conservation (c : Config) (i : SettleIn) (o : SettleOut)
    (hTot : IsU64 i.totalLamports) (hOwn : IsU64 i.ownerDestBal) (h : settle c i = .ok o) :
    (i.caller = i.owner ∨ (i.ownerLocked = false ∧ isAuthorizedKeeper c i.caller = true)) ∧
    i.ownerDest = i.owner ∧ i.treasuryDest = c.treasury ∧
    o.ownerAmt + o.feeAmt = o.distributable ∧
    o.vaultBal + o.distributable = i.totalLamports ∧
    o.ownerBal = i.ownerDestBal + o.ownerAmt ∧
    o.treasuryBal = i.treasuryDestBal + o.feeAmt ∧
    o.feeAmt * 10000 ≤ o.distributable * MAX_FEE_BPS ∧
    IsU64 o.ownerBal ∧ (o.feeAmt > 0 → IsU64 o.treasuryBal) := by
  unfold IsU64 at hTot hOwn ⊢
  unfold settle at h
  dsimp only at h
  split at h; · exact absurd h (by simp)
  split at h; · exact absurd h (by simp)
  split at h; · exact absurd h (by simp)
  rename_i _ hAuth hDest
  simp only [callerAllowed, Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
    Bool.not_eq_true'] at hAuth
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hDest
  obtain ⟨hD1, hD2⟩ := hDest
  refine ⟨hAuth, hD1, hD2, ?_⟩
  obtain ⟨hs1, hs2, -, -⟩ := settleSplit_spec (i.closeVault && (i.statusClosed || i.positionAbsent))
    (i.caller == i.owner) c.feeBps i.totalLamports i.minRent hTot
  generalize settleSplit (i.closeVault && (i.statusClosed || i.positionAbsent))
    (i.caller == i.owner) c.feeBps i.totalLamports i.minRent = r at h hs1 hs2
  obtain ⟨d, f⟩ := r
  simp only at h hs1 hs2
  unfold MAX_FEE_BPS at hs2 ⊢
  split at h
  · rename_i h0
    simp only [Except.ok.injEq] at h; subst h
    simp only [beq_iff_eq] at h0
    refine ⟨rfl, ?_, rfl, rfl, by simp, hOwn, by simp⟩
    simp only; omega
  · rename_i h0
    simp only [beq_iff_eq] at h0
    simp only [checkedAddU64, satSubU64] at h
    split at h
    · exact absurd h (by simp)
    · rename_i ob hob
      have hob' : ob = i.ownerDestBal + (d - f) ∧ i.ownerDestBal + (d - f) < U64_MOD := by
        by_cases hc : i.ownerDestBal + (d - f) < U64_MOD <;> simp [hc] at hob; exact ⟨hob.symm, hc⟩
      split at h
      · split at h
        · exact absurd h (by simp)
        · rename_i tb htb
          have htb' : tb = i.treasuryDestBal + f ∧ i.treasuryDestBal + f < U64_MOD := by
            by_cases hc : i.treasuryDestBal + f < U64_MOD <;> simp [hc] at htb; exact ⟨htb.symm, hc⟩
          simp only [Except.ok.injEq] at h; subst h; simp only
          refine ⟨by omega, by omega, hob'.1, htb'.1, hs2, by omega, fun _ => by omega⟩
      · simp only [Except.ok.injEq] at h; subst h; simp only
        refine ⟨by omega, by omega, hob'.1, by omega, hs2, by omega, by omega⟩

/-- Every successful settlement's fee is either `0` or exactly the `settleSplit` fee. -/
theorem settle_fee_cases (c : Config) (i : SettleIn) (o : SettleOut) (h : settle c i = .ok o) :
    o.feeAmt = 0 ∨ o.feeAmt = (settleSplit (i.closeVault && (i.statusClosed || i.positionAbsent))
      (i.caller == i.owner) c.feeBps i.totalLamports i.minRent).2 := by
  unfold settle at h
  dsimp only at h
  split at h; · exact absurd h (by simp)
  split at h; · exact absurd h (by simp)
  split at h; · exact absurd h (by simp)
  split at h
  · simp only [Except.ok.injEq] at h; subst h; exact Or.inl rfl
  · split at h
    · exact absurd h (by simp)
    · split at h
      · split at h
        · exact absurd h (by simp)
        · simp only [Except.ok.injEq] at h; subst h; exact Or.inr rfl
      · simp only [Except.ok.injEq] at h; subst h; exact Or.inr rfl

/-- **Sovereign exit is fee-free.** When the vault owner signs the settlement themself, the fee is
always `0` and the owner receives all of `distributable` — whatever `config.fee_bps` says
(`program/src/lib.rs:864`: `if is_owner || fee_bps == 0 { 0 }`). -/
theorem sovereign_exit_zero_fee (c : Config) (i : SettleIn) (o : SettleOut)
    (hTot : IsU64 i.totalLamports) (hOwn : IsU64 i.ownerDestBal)
    (hOwner : i.caller = i.owner) (h : settle c i = .ok o) :
    o.feeAmt = 0 ∧ o.ownerAmt = o.distributable ∧ o.treasuryBal = i.treasuryDestBal := by
  have hz : o.feeAmt = 0 := by
    rcases settle_fee_cases c i o h with h0 | h0
    · exact h0
    · rw [h0]
      exact (settleSplit_spec _ _ _ _ _ hTot).2.2.1 (by simp [hOwner])
  obtain ⟨-, -, -, h1, -, -, h3, -⟩ := owner_only_value_conservation c i o hTot hOwn h
  exact ⟨hz, by omega, by omega⟩

/-- **Micro-fee rent-floor safety.** A treasury that is already rent-exempt for a 0-byte account
(`>= 890_880` lamports) stays rent-exempt after any settlement fee credit (the credit is
`checked_add`, so it can only grow the balance or abort the transaction). The cold treasury
`2uXh3U...` was pre-seeded with 0.005 SOL for this reason: crediting a sub-rent fee to an empty
account would be rejected by the runtime. -/
theorem micro_fee_rent_floor_safety (c : Config) (i : SettleIn) (o : SettleOut)
    (hTot : IsU64 i.totalLamports) (hOwn : IsU64 i.ownerDestBal)
    (hFloor : RENT_EXEMPT_ZERO_DATA ≤ i.treasuryDestBal) (h : settle c i = .ok o) :
    RENT_EXEMPT_ZERO_DATA ≤ o.treasuryBal := by
  obtain ⟨-, -, -, -, -, -, h3, -⟩ := owner_only_value_conservation c i o hTot hOwn h
  omega

/-! ## Config timelock: Ix 8 Propose, Ix 9 Execute, Ix 1 instant UpdateConfig -/

/-- `PendingConfig` PDA contents (`program/src/lib.rs:54-66`). -/
structure Pending where
  newAuthority : Nat
  keeper0 : Nat
  keeper1 : Nat
  keeper2 : Nat
  treasury : Nat
  feeBps : Nat
  expectedNonce : Nat
  executableAfter : Int
  deriving Repr, DecidableEq

/-- Faithful model of `ix_propose_config_update` (`program/src/lib.rs:1100-1172`). Accounts:
`accounts[3..6]` = keepers, `accounts[6]` = treasury, `accounts[7]` = new authority. -/
def propose (c : Config) (callerIsSigner : Bool) (caller feeBps k0 k1 k2 treasury newAuth : Nat)
    (now : Int) : Except String Pending :=
  -- line 1113
  if !callerIsSigner then .error "MissingRequiredSignature" else
  -- lines 1119-1121
  if feeBps > MAX_FEE_BPS then .error "InvalidArgument" else
  -- lines 1122-1124
  if treasury == 0 || newAuth == 0 then .error "InvalidArgument" else
  -- lines 1131-1133
  if c.authority != caller then .error "MissingRequiredSignature" else
  -- lines 1153-1155 (`checked_add` on `i64`)
  match checkedAddI64 now CONFIG_TIMELOCK_SECONDS with
  | none => .error "ArithmeticOverflow"
  -- lines 1161-1170
  | some execAfter => .ok ⟨newAuth, k0, k1, k2, treasury, feeBps, c.nonce, execAfter⟩

/-- Faithful model of `ix_execute_config_update` (`program/src/lib.rs:1177-1264`).
`coSigner` is `some k` when `accounts[3]` is present, has key `k`, and signed; `none` otherwise. -/
def execute (c : Config) (p : Pending) (callerIsSigner : Bool) (caller : Nat)
    (coSigner : Option Nat) (now : Int) : Except String Config :=
  -- line 1185
  if !callerIsSigner then .error "MissingRequiredSignature" else
  -- line 1214
  if p.feeBps > MAX_FEE_BPS then .error "InvalidArgument" else
  -- line 1218
  if now < p.executableAfter then .error "InvalidArgument" else
  -- line 1222 (M-2 expiry, saturating i64 add)
  if now > satAddI64 p.executableAfter CONFIG_PROPOSAL_EXPIRY_SECONDS then .error "InvalidArgument" else
  -- lines 1227-1231 (rotating authority requires the new authority's co-signature)
  if p.newAuthority != caller && coSigner != some p.newAuthority then
    .error "MissingRequiredSignature" else
  -- line 1238
  if c.authority != caller then .error "MissingRequiredSignature" else
  -- line 1242 (M-1 stale-nonce check)
  if c.nonce != p.expectedNonce then .error "InvalidAccountData" else
  -- lines 1245-1252
  .ok ⟨p.newAuthority, p.keeper0, p.keeper1, p.keeper2, p.treasury, p.feeBps,
       (p.expectedNonce + 1) % U32_MOD⟩

/-- Faithful model of `ix_update_config` (`program/src/lib.rs:403-460`), the instant path.
`newAuth` = `accounts[6]`, keepers = `accounts[2..5]`, treasury = `accounts[5]`. -/
def updateConfig (c : Config) (callerIsSigner : Bool) (caller newAuth : Nat) (newAuthIsSigner : Bool)
    (feeBps k0 k1 k2 treasury : Nat) : Except String Config :=
  -- line 410
  if !callerIsSigner then .error "MissingRequiredSignature" else
  -- line 417
  if newAuth != caller && !newAuthIsSigner then .error "MissingRequiredSignature" else
  -- line 421
  if feeBps > MAX_FEE_BPS then .error "InvalidArgument" else
  -- line 429
  if c.authority != caller then .error "MissingRequiredSignature" else
  -- line 436
  if feeBps > c.feeBps then .error "InvalidArgument" else
  -- line 440
  if treasury != c.treasury then .error "InvalidArgument" else
  -- lines 444-448
  if [k0, k1, k2].any (fun k => k != 0 && !isAuthorizedKeeper c k) then .error "InvalidArgument" else
  -- lines 450-458
  .ok ⟨newAuth, k0, k1, k2, treasury, feeBps, (c.nonce + 1) % U32_MOD⟩

/-- **Timelock non-bypassable.** `ExecuteConfigUpdate` succeeds only if the clock has reached
`executable_after`, the proposal has not expired, the signer is the current config authority, the
config nonce still equals the nonce snapshotted at proposal time, and the fee is `<= 200` bps.
The resulting config is exactly the queued proposal, with the nonce bumped. -/
theorem timelock_non_bypassable (c c' : Config) (p : Pending) (sig : Bool) (caller : Nat)
    (co : Option Nat) (now : Int) (h : execute c p sig caller co now = .ok c') :
    p.executableAfter ≤ now ∧ now ≤ satAddI64 p.executableAfter CONFIG_PROPOSAL_EXPIRY_SECONDS ∧
    caller = c.authority ∧ c.nonce = p.expectedNonce ∧ p.feeBps ≤ MAX_FEE_BPS ∧
    (p.newAuthority = caller ∨ co = some p.newAuthority) ∧
    c' = ⟨p.newAuthority, p.keeper0, p.keeper1, p.keeper2, p.treasury, p.feeBps,
          (p.expectedNonce + 1) % U32_MOD⟩ := by
  unfold execute at h
  repeat' (split at h; · exact absurd h (by simp))
  rename_i h1 h2 h3 h4 h5 h6 h7
  simp only [Except.ok.injEq] at h
  simp at h2 h3 h4 h5 h6 h7
  refine ⟨h3, h4, h6.symm, h7, h2, ?_, h.symm⟩
  · by_cases hc : p.newAuthority = caller
    · exact Or.inl hc
    · exact Or.inr (by simpa using h5 hc)

/-- **Proposal -> execution always waits 48 hours.** If a proposal was queued at time `t0`, any
later successful execution of that proposal happens at `now >= t0 + 172_800`. -/
theorem propose_then_execute_waits_48h (c c2 c' : Config) (p : Pending) (sig1 sig2 : Bool)
    (caller1 caller2 fee k0 k1 k2 tr na : Nat) (co : Option Nat) (t0 now : Int)
    (hp : propose c sig1 caller1 fee k0 k1 k2 tr na t0 = .ok p)
    (he : execute c2 p sig2 caller2 co now = .ok c') :
    t0 + 172800 ≤ now ∧ c'.feeBps = fee ∧ c'.treasury = tr ∧ c'.keeper2 = k2 := by
  have ht := timelock_non_bypassable c2 c' p sig2 caller2 co now he
  unfold propose at hp
  repeat' (split at hp; · exact absurd hp (by simp))
  rename_i ea hea
  simp only [Except.ok.injEq] at hp
  subst hp
  unfold checkedAddI64 at hea
  split at hea
  · simp only [Option.some.injEq] at hea
    obtain ⟨h1, -, -, -, -, -, h7⟩ := ht
    subst h7
    unfold CONFIG_TIMELOCK_SECONDS at hea
    exact ⟨by simp at h1; omega, rfl, rfl, rfl⟩
  · exact absurd hea (by simp)

/-- **Emergency update invalidates any pending proposal.** The instant `UpdateConfig` path bumps
`config_nonce`, so a proposal snapshotted at the old nonce can never execute afterwards. -/
theorem emergency_update_invalidates_pending (c c' : Config) (p : Pending)
    (sig : Bool) (caller na : Nat) (naSig : Bool) (fee k0 k1 k2 tr : Nat)
    (hp : p.expectedNonce = c.nonce)
    (hu : updateConfig c sig caller na naSig fee k0 k1 k2 tr = .ok c')
    (sig2 : Bool) (caller2 : Nat) (co : Option Nat) (now : Int) (r : Config) :
    execute c' p sig2 caller2 co now ≠ .ok r := by
  intro he
  obtain ⟨-, -, -, hnon, -⟩ := timelock_non_bypassable c' r p sig2 caller2 co now he
  unfold updateConfig at hu
  repeat' (split at hu; · exact absurd hu (by simp))
  simp only [Except.ok.injEq] at hu
  subst hu
  simp only at hnon
  unfold U32_MOD at hnon
  omega

/-- **The instant `UpdateConfig` path cannot escalate.** It can only keep or lower the fee, never
change the treasury, and every keeper slot ends up either revoked (`0`) or an already-authorised
keeper. Raising the fee, moving the treasury or adding a keeper requires the 48 h timelock. -/
theorem update_config_no_escalation (c c' : Config) (sig : Bool) (caller na : Nat) (naSig : Bool)
    (fee k0 k1 k2 tr : Nat) (hu : updateConfig c sig caller na naSig fee k0 k1 k2 tr = .ok c') :
    caller = c.authority ∧ c'.feeBps ≤ c.feeBps ∧ c'.treasury = c.treasury ∧
    (∀ k ∈ [c'.keeper0, c'.keeper1, c'.keeper2], k = 0 ∨ isAuthorizedKeeper c k = true) ∧
    (c'.authority = caller ∨ naSig = true) := by
  unfold updateConfig at hu
  repeat' (split at hu; · exact absurd hu (by simp))
  rename_i h1 h2 h3 h4 h5 h6 h7
  simp only [Except.ok.injEq] at hu
  subst hu
  simp at h2 h4 h5 h6 h7
  refine ⟨by simpa [eq_comm] using h4, h5, by simpa using h6, ?_, ?_⟩
  · intro k hk
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    obtain ⟨g0, g1, g2⟩ := h7
    by_cases hz : k = 0
    · exact Or.inl hz
    · right
      rcases hk with rfl | rfl | rfl
      · exact g0 hz
      · exact g1 hz
      · exact g2 hz
  · by_cases hc : na = caller
    · exact Or.inl hc
    · right; simpa [hc] using h2

/-- The queued Saturday proposal (`2xTgZHS4...`, `fee_bps = 10`) became executable at
`2026-12-12T22:17:29Z` = unix `1797113849`: no execution of it can succeed at any earlier second. -/
theorem saturday_proposal_not_before_unlock (c c' : Config) (p : Pending) (sig : Bool)
    (caller : Nat) (co : Option Nat) (now : Int) (hp : p.executableAfter = 1797113849)
    (hnow : now < 1797113849) : execute c p sig caller co now ≠ .ok c' := by
  intro h
  have := (timelock_non_bypassable c c' p sig caller co now h).1
  omega

end ZapLabs.Vault
