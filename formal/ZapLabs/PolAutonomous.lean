import ZapLabs.Prelude

/-!
# ZAPPOL01: zero-admin autonomous repricing LP (`program-pol/src/lib.rs`)

Models of the pure decision functions of `program-pol/src/lib.rs` (the `pure` section, lines 143-304),
an abstract model of the program's account binding and Meteora CPI construction (lines 307-1038), and
the four directory properties S1-S4.

Correspondence:
* `validateParams`  <- `validate_params`  (lib.rs:147-174)
* `ewmaBin`         <- `ewma_bin`         (lib.rs:177-179): `(q >> 16) as i32`, an arithmetic shift, so
  floor division by `2^16`; Lean's `Int` `/` by a positive literal is floor division.
* `observeStep`     <- `observe_step`     (lib.rs:184-213)
* `clampTarget`     <- `clamp_target`     (lib.rs:217-234)
* `ratchetFloor`    <- `ratchet_floor`    (lib.rs:239-254)
* `planReprice`     <- `plan_reprice`     (lib.rs:257-289)
* `planCompound`    <- `plan_compound`    (lib.rs:292-298)
* `nonStranding`    <- `non_stranding_ok` (lib.rs:302-304)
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

/-- Rust `u64::saturating_add`. -/
def satAddU64 (a b : Nat) : Nat := if a + b < U64_MOD then a + b else U64_MOD - 1

/-- `validate_params` (lib.rs:147-174). -/
def validateParams (hw drift cooldown minObs maxStep alpha ratchet strategy inv : Nat) : Except Nat Unit :=
  if hw < 1 ∨ 34 < hw then .error ERR_INVALID_PARAMS
  else if drift < 2 ∨ cooldown < 60 ∨ minObs < 5 then .error ERR_INVALID_PARAMS
  else if maxStep < 1 ∨ 20 < maxStep then .error ERR_INVALID_PARAMS
  else if alpha < 500 ∨ 5000 < alpha then .error ERR_INVALID_PARAMS
  else if 1 < ratchet ∨ strategy < 6 ∨ 8 < strategy ∨ 1 < inv then .error ERR_INVALID_PARAMS
  else .ok ()

/-- `ewma_bin` (lib.rs:177-179). -/
def ewmaBin (q : Int) : Int := q / 65536

/-- The spot move clamped to `[-m, m]` (lib.rs:199-206). -/
def clampStep (raw m : Int) : Int := if m < raw then m else if raw < -m then -m else raw

/-- `delta.unsigned_abs() * 65536 * alpha / 10_000` (lib.rs:207). -/
def stepMag (delta : Int) (alpha : Nat) : Nat := delta.natAbs * 65536 * alpha / 10000

/-- The clamped delta one observation applies. -/
def obsDelta (q active : Int) (maxStep : Nat) : Int := clampStep (active - ewmaBin q) maxStep

/-- `observe_step` (lib.rs:184-213). `checked_add` / `checked_sub` on `i64` become `IsI64` guards. -/
def observeStep (q : Int) (last slot minObs : Nat) (active : Int) (maxStep alpha : Nat) : Except Nat Int :=
  if slot < satAddU64 last minObs then .error ERR_OBS_TOO_SOON
  else if 0 ≤ obsDelta q active maxStep then
    (if IsI64 (q + stepMag (obsDelta q active maxStep) alpha)
      then .ok (q + stepMag (obsDelta q active maxStep) alpha) else .error ERR_MATH)
  else
    (if IsI64 (q - stepMag (obsDelta q active maxStep) alpha)
      then .ok (q - stepMag (obsDelta q active maxStep) alpha) else .error ERR_MATH)

/-- `clamp_target` (lib.rs:217-234). -/
def clampTarget (center : Int) (hw : Nat) (lo hi : Int) : Except Nat (Int × Int) :=
  if hi < lo then .error ERR_ENVELOPE
  else if center - hw < lo then .ok (lo, if lo + 2 * hw < hi then lo + 2 * hw else hi)
  else if hi < center + hw then .ok ((if lo < hi - 2 * hw then hi - 2 * hw else lo), hi)
  else .ok (center - hw, center + hw)

/-- `ratchet_floor` (lib.rs:239-254). -/
def ratchetFloor (mode : Nat) (inv : Bool) (floor mn mx : Int) : Except Nat Int :=
  if mode = 0 then .ok floor
  else if inv = false then (if mn < floor then .error ERR_RATCHET_FLOOR else .ok mn)
  else (if floor < mx then .error ERR_RATCHET_FLOOR else .ok mx)

/-- Range check shared by reprice and compound. -/
def activeIn (active : Int) (r : Int × Int) : Bool := decide (r.1 ≤ active) && decide (active ≤ r.2)

/-- Second half of `plan_reprice`, after the clamp (lib.rs:281-288). -/
def repriceTail (mode : Nat) (inv : Bool) (floor active e : Int) (r : Int × Int) : Except Nat (Int × Int × Int × Int) :=
  if activeIn active r = false then .error ERR_ACTIVE_OUTSIDE_TARGET
  else match ratchetFloor mode inv floor r.1 r.2 with
    | .error x => .error x
    | .ok nf => .ok (r.1, r.2, nf, e)

/-- `plan_reprice` (lib.rs:257-289). Returns `(min_bin, max_bin, new_floor, new_center)`. -/
def planReprice (q center floor : Int) (hw drift mode : Nat) (inv : Bool) (obs : Nat) (now last : Int)
    (cooldown : Nat) (lo hi active : Int) : Except Nat (Int × Int × Int × Int) :=
  if obs < MIN_OBS_FOR_REPRICE then .error ERR_NOT_ENOUGH_OBS
  else if now < satAddI64 last cooldown then .error ERR_COOLDOWN
  else if (ewmaBin q - center).natAbs < drift then .error ERR_DRIFT_NOT_MET
  else match clampTarget (ewmaBin q) hw lo hi with
    | .error x => .error x
    | .ok r => repriceTail mode inv floor active (ewmaBin q) r

/-- `plan_compound` (lib.rs:292-298). -/
def planCompound (center : Int) (hw : Nat) (lo hi active : Int) : Except Nat (Int × Int) :=
  match clampTarget center hw lo hi with
  | .error x => .error x
  | .ok r => if activeIn active r = false then .error ERR_ACTIVE_OUTSIDE_TARGET else .ok r

/-- `non_stranding_ok` (lib.rs:302-304), computed in `u128` (no overflow for `u64` inputs). -/
def nonStranding (pre post : Nat) : Bool := decide (post * 100 ≤ pre * 2)

/-! ## Pool state machine (Ix 1..3) -/

/-- Genesis parameters: written once by `Ix 0` (lib.rs:893-912), read-only afterwards. -/
structure Params where
  hw : Nat
  drift : Nat
  cooldown : Nat
  minObs : Nat
  maxStep : Nat
  alpha : Nat
  mode : Nat
  inv : Bool

/-- `PolPoolPDA`: parameters plus the dynamic oracle / rebalance state (`write_dynamic`, lib.rs:581-591). -/
structure St where
  p : Params
  q : Int
  lastObs : Nat
  obs : Nat
  center : Int
  floor : Int
  lastTs : Int
  count : Nat

/-- The instructions anyone can send after genesis. Each carries the transaction's fee payer as
`caller`, to state that no outcome depends on who sends it. Reprice / compound carry the live
envelope and active bin, and the ATA balances before and after the add CPI (`deploy_idle`). -/
inductive Op where
  | observe (caller : Nat) (slot : Nat) (active : Int)
  | reprice (caller : Nat) (now lo hi active : Int) (preX preY postX postY : Nat)
  | compound (caller : Nat) (lo hi active : Int) (preX preY postX postY : Nat)

/-- `deploy_idle`'s post-condition (lib.rs:741-755). -/
def deployed (preX preY postX postY : Nat) : Bool := nonStranding preX postX && nonStranding preY postY

/-- `Ix 1` (lib.rs:920-943). `obs_count` uses `saturating_add` on `u32`. -/
def stepObserve (s : St) (slot : Nat) (active : Int) : Except Nat St :=
  match observeStep s.q s.lastObs slot s.p.minObs active s.p.maxStep s.p.alpha with
  | .error x => .error x
  | .ok q' => .ok { s with q := q', lastObs := slot, obs := min (s.obs + 1) (U32_MOD - 1) }

/-- `Ix 2` after its CPIs (lib.rs:969-1002). -/
def stepReprice (s : St) (now lo hi active : Int) (preX preY postX postY : Nat) : Except Nat St :=
  match planReprice s.q s.center s.floor s.p.hw s.p.drift s.p.mode s.p.inv s.obs now s.lastTs s.p.cooldown lo hi active with
  | .error x => .error x
  | .ok r =>
    if deployed preX preY postX postY = false then .error ERR_STRANDED_LIQUIDITY
    else .ok { s with center := r.2.2.2, floor := r.2.2.1, lastTs := now, count := s.count + 1 }

/-- `Ix 3` (lib.rs:1005-1013): no state change. -/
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
    s'.floor = s.floor := by
  unfold stepObserve at h
  split at h
  · cases h
  · rename_i q' hq; cases h; exact ⟨hq, rfl, rfl⟩

theorem stepReprice_fields {s s' : St} {now lo hi active : Int} {px py qx qy : Nat}
    (h : stepReprice s now lo hi active px py qx qy = .ok s') :
    s'.q = s.q ∧ s'.p = s.p ∧ deployed px py qx qy = true ∧
    ∃ r, planReprice s.q s.center s.floor s.p.hw s.p.drift s.p.mode s.p.inv s.obs now s.lastTs
        s.p.cooldown lo hi active = .ok r ∧ s'.floor = r.2.2.1 := by
  unfold stepReprice at h
  split at h
  · cases h
  · rename_i r hr
    split at h
    · cases h
    · rename_i hd; cases h
      exact ⟨rfl, rfl, by simpa using hd, r, hr, rfl⟩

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

/-- A reprice only deploys into a range that contains the live active bin. -/
theorem planReprice_active_in_range {q center floor now last lo hi active : Int}
    {hw drift mode cooldown obs : Nat} {inv : Bool} {r : Int × Int × Int × Int}
    (h : planReprice q center floor hw drift mode inv obs now last cooldown lo hi active = .ok r) :
    lo ≤ r.1 ∧ r.1 ≤ active ∧ active ≤ r.2.1 ∧ r.2.1 ≤ hi := by
  unfold planReprice at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i rg hc
          have hw' := clampTarget_within hc
          unfold repriceTail at h
          split at h
          · cases h
          · rename_i hin
            split at h
            · cases h
            · cases h
              simp [activeIn] at hin
              exact ⟨hw'.1, hin.1, hin.2, hw'.2.2.1⟩

/-- Ratchet monotonicity of one accepted `plan_reprice` under `ratchet_mode = 1`. -/
theorem planReprice_floor {q center floor now last lo hi active : Int}
    {hw drift cooldown obs : Nat} {inv : Bool} {r : Int × Int × Int × Int}
    (h : planReprice q center floor hw drift 1 inv obs now last cooldown lo hi active = .ok r) :
    (inv = false → floor ≤ r.2.2.1) ∧ (inv = true → r.2.2.1 ≤ floor) := by
  unfold planReprice at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · unfold repriceTail at h
          split at h
          · cases h
          · split at h
            · cases h
            · rename_i nf hr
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
  and the chain for any two callers (no signer is read in `Ix 1..3`, lib.rs:920-1013).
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
            have ⟨_, hp, hf⟩ := stepObserve_q hs
            rw [hf]; exact ⟨hp, fun _ => Int.le_refl _, fun _ => Int.le_refl _⟩
          | reprice c now lo hi active px py qx qy =>
            have ⟨_, hp, _, r, hr, hf⟩ := stepReprice_fields hs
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

/-- **S4 (non-stranding redeployment).** Every accepted `CrankReprice` (and `CompoundFees`) leaves at
most 2% of each token idle in the pool's ATAs after the add CPI: `post * 100 <= pre * 2`, i.e. at least
98% of what was available was deployed into the pool. -/
theorem S4_non_stranding_redeployment :
    (∀ (s s' : St) (now lo hi active : Int) (px py qx qy : Nat),
      stepReprice s now lo hi active px py qx qy = .ok s' → qx * 100 ≤ px * 2 ∧ qy * 100 ≤ py * 2) ∧
    (∀ (s s' : St) (lo hi active : Int) (px py qx qy : Nat),
      stepCompound s lo hi active px py qx qy = .ok s' → qx * 100 ≤ px * 2 ∧ qy * 100 ≤ py * 2) := by
  constructor
  · intro s s' now lo hi active px py qx qy h
    have hd := (stepReprice_fields h).2.2.1
    simp [deployed, nonStranding] at hd
    exact hd
  · intro s s' lo hi active px py qx qy h
    have hd := (stepCompound_eq h).2
    simp [deployed, nonStranding] at hd
    exact hd

/-! ## S1: account binding and the CPIs the program can emit -/

/-- Fixed program ids (any distinct naturals; only equality matters). -/
structure Ids where
  meteora : Nat
  eventAuthority : Nat
  memo : Nat

/-- The common account block of `Ix 2` / `Ix 3` (lib.rs:413-417). -/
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

/-- What the pool stores at genesis (lib.rs:868-892). -/
structure Stored where
  lbPair : Nat
  position : Nat
  mintX : Nat
  mintY : Nat
  ataX : Nat
  ataY : Nat

/-- What the live LbPair records (`read_lb_pair`, lib.rs:353-368), and each mint's owning token program. -/
structure LbView where
  mintX : Nat
  mintY : Nat
  reserveX : Nat
  reserveY : Nat
  ownerX : Nat
  ownerY : Nat

/-- `bind_common` (lib.rs:441-490) followed by `bind_pool_accounts` (lib.rs:565-579): the conditions
under which the program proceeds; any other account list reverts. -/
def BindOk (ids : Ids) (a : Accts) (st : Stored) (lb : LbView) : Prop :=
  a.meteora = ids.meteora ∧ a.eventAuthority = ids.eventAuthority ∧ a.memo = ids.memo ∧
  a.mintX = lb.mintX ∧ a.mintY = lb.mintY ∧ a.tpX = lb.ownerX ∧ a.tpY = lb.ownerY ∧
  a.reserveX = lb.reserveX ∧ a.reserveY = lb.reserveY ∧
  a.lbPair = st.lbPair ∧ a.position = st.position ∧ a.mintX = st.mintX ∧ a.mintY = st.mintY ∧
  a.ataX = st.ataX ∧ a.ataY = st.ataY

/-- Meteora instructions the program builds. -/
inductive Kind where
  | add
  | remove
  | claim
deriving DecidableEq

/-- One CPI: target program, kind, and the token accounts it names (`cpi_add_liquidity`,
`cpi_remove_all`, `cpi_claim_fee`, lib.rs:621-737: user = `c.ata_x/y`, reserve = `c.reserve_x/y`). -/
structure Cpi where
  program : Nat
  kind : Kind
  userX : Nat
  userY : Nat
  reserveX : Nat
  reserveY : Nat

def mk (a : Accts) (k : Kind) : Cpi := ⟨a.meteora, k, a.ataX, a.ataY, a.reserveX, a.reserveY⟩

/-- The CPIs of each post-genesis instruction, in order: `Ix 1` none; `Ix 2` claim, remove, add;
`Ix 3` claim, add (lib.rs:969-1013). No instruction emits a token or lamport transfer of its own. -/
def cpisOf : Nat → Accts → List Cpi
  | 2, a => [mk a .claim, mk a .remove, mk a .add]
  | 3, a => [mk a .claim, mk a .add]
  | _, _ => []

/-- Token movements of a CPI, `(from, to)`: add moves user -> reserve; remove and claim move
reserve -> user (Meteora's semantics for these instructions). -/
def flows (c : Cpi) : List (Nat × Nat) :=
  if c.kind = .add then [(c.userX, c.reserveX), (c.userY, c.reserveY)]
  else [(c.reserveX, c.userX), (c.reserveY, c.userY)]

/-- **S1 (no principal extraction).** Assume the LbPair's reserves are not the pool's own ATAs (they are
Meteora PDAs; the ATAs are ATA-program PDAs of the pool). For any instruction and any accounts the binding
accepts, every CPI
the program emits targets the Meteora DLMM program, and every token movement it requests is between the
pool's own ATAs (fixed at genesis) and the reserves the live LbPair records. In particular nothing leaves
the pool's ATAs except into those reserves, and nothing leaves the reserves except into the pool's ATAs.
There is no instruction that moves tokens or lamports anywhere else. -/
theorem S1_no_principal_extraction (ids : Ids) (a : Accts) (st : Stored) (lb : LbView) (ix : Nat)
    (hb : BindOk ids a st lb)
    (hd : lb.reserveX ≠ st.ataX ∧ lb.reserveX ≠ st.ataY ∧ lb.reserveY ≠ st.ataX ∧ lb.reserveY ≠ st.ataY) :
    ∀ c ∈ cpisOf ix a, c.program = ids.meteora ∧
      ∀ f ∈ flows c,
        ((f.1 = st.ataX ∨ f.1 = st.ataY) → (f.2 = lb.reserveX ∨ f.2 = lb.reserveY)) ∧
        ((f.1 = lb.reserveX ∨ f.1 = lb.reserveY) ∨ (f.1 = st.ataX ∨ f.1 = st.ataY)) ∧
        ((f.2 = lb.reserveX ∨ f.2 = lb.reserveY) ∨ (f.2 = st.ataX ∨ f.2 = st.ataY)) := by
  obtain ⟨hm, _, _, _, _, _, _, hrx, hry, _, _, _, _, hax, hay⟩ := hb
  intro c hc
  have hcases : ∀ k, c = mk a k → c.program = ids.meteora ∧ ∀ f ∈ flows c,
      ((f.1 = st.ataX ∨ f.1 = st.ataY) → (f.2 = lb.reserveX ∨ f.2 = lb.reserveY)) ∧
      ((f.1 = lb.reserveX ∨ f.1 = lb.reserveY) ∨ (f.1 = st.ataX ∨ f.1 = st.ataY)) ∧
      ((f.2 = lb.reserveX ∨ f.2 = lb.reserveY) ∨ (f.2 = st.ataX ∨ f.2 = st.ataY)) := by
    intro k hk
    subst hk
    refine ⟨hm, ?_⟩
    intro f hf
    have := hd
    cases k <;> simp [flows, mk] at hf <;> rcases hf with hf | hf <;> subst hf <;>
      dsimp only <;> omega
  cases ix with
  | zero => simp [cpisOf] at hc
  | succ n =>
    cases n with
    | zero => simp [cpisOf] at hc
    | succ n =>
      cases n with
      | zero =>
        simp only [cpisOf, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with h | h | h <;> exact hcases _ h
      | succ n =>
        cases n with
        | zero =>
          simp only [cpisOf, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with h | h <;> exact hcases _ h
        | succ n => simp [cpisOf] at hc

end ZapLabs.Pol
