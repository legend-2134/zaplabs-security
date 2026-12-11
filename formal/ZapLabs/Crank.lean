import ZapLabs.Prelude

/-!
# ZAPCRANK01 (permissionless crank) — range clamping, drift/cooldown, anti-grief deploy checks

Source: `program-crank/src/lib.rs` (ZAPCRANK01, mainnet `DTgiAK6dJPz74xPnQWKNTXoTcwqiqPiEUWufvBNBjghL`).
Line numbers refer to that file at git commit `7eda7ff`.

## What is modelled, and what is not
* Modelled exactly: `compute_clamped_side_range` (all three sides, both polarities, `i32`
  saturation), `verify_add_liquidity_payload` (decoded fields), `min_required_deploy`, the drift
  and cooldown gate (step 6), the H-4 cross-side pre-checks (step 8), the post-remove balance
  checks (step 10) and the post-add delta checks (step 11b).
* Not modelled (assumed to pass): account keys, owners, discriminators, PDA derivations, ATA
  canonicality, the CPI calls themselves, and the step 9b PositionV2 share scan. The CPIs are
  represented by the token balances they leave behind (`pre`, `post`, `final`).
-/

namespace ZapLabs.Crank
open ZapLabs

/-- `MAX_KEEPER_ADD_LIQ_SLIPPAGE_BINS` — `program-crank/src/lib.rs:134`. -/
def MAX_KEEPER_ADD_LIQ_SLIPPAGE_BINS : Int := 100

/-- `min_required_deploy` — `program-crank/src/lib.rs:201-207`:
`if avail == 0 { 0 } else { max(1, avail.saturating_sub(avail / 50)) }`. -/
def minRequiredDeploy (avail : Nat) : Nat :=
  if avail = 0 then 0 else max 1 (satSubU64 avail (avail / 50))

/-- The decoded ZAPSPEC1 fields used by the crank (`program-crank/src/lib.rs:332-338`). -/
structure Spec where
  askMinOff : Int
  askMaxOff : Int
  askShape : Nat
  bidMinOff : Int
  bidMaxOff : Int
  bidShape : Nat
  /-- `(zap_spec_48[22] & 1) != 0` (line 338). -/
  costFloorLocked : Bool
  deriving Repr, DecidableEq

structure ClampedTarget where
  minBin : Int
  maxBin : Int
  shape : Nat
  deriving Repr, DecidableEq

/-- Cost floor for canonical (`is_token_x`) pools — the `floor_min` blocks at lines 348-356 and
424-432: `fm = max(raw_min, cost_basis_bin)`, rejected if `fm > raw_max`. -/
def applyFloor (locked : Bool) (rawMin rawMax costBasis : Int) : Except String Int :=
  if locked then
    if max rawMin costBasis > rawMax then .error "CostFloorViolation" else .ok (max rawMin costBasis)
  else .ok rawMin

/-- Cost ceiling for inverted (`!is_token_x`) pools — the `ceil_max` blocks at lines 370-378 and
446-454: `cm = min(raw_max, cost_basis_bin)`, rejected if `raw_min > cm`. -/
def applyCeil (locked : Bool) (rawMin rawMax costBasis : Int) : Except String Int :=
  if locked then
    if rawMin > min rawMax costBasis then .error "CostFloorViolation" else .ok (min rawMax costBasis)
  else .ok rawMax

/-- Envelope clamp — lines 357-366 (and the identical blocks at 379-388, 406-415, 433-442,
455-464): `min_bin = max(pos_lower, lo)`, `max_bin = min(pos_upper, hi)`, rejected if empty. -/
def clampTo (posLower posUpper lo hi : Int) (shape : Nat) : Except String ClampedTarget :=
  if max posLower lo > min posUpper hi then .error "EnvelopeEmpty"
  else .ok ⟨max posLower lo, min posUpper hi, shape⟩

/-- Faithful model of `compute_clamped_side_range` — `program-crank/src/lib.rs:323-469`. -/
def computeClampedSideRange (s : Spec) (isTokenX : Bool) (activeId costBasis posLower posUpper : Int)
    (side : Nat) : Except String ClampedTarget :=
  match side with
  | 1 =>  -- ASK, lines 341-390
    if s.askShape = 0 then .error "SideDisabled" else
    if isTokenX then
      let rawMin := satAddI32 activeId s.askMinOff
      let rawMax := satAddI32 activeId s.askMaxOff
      match applyFloor s.costFloorLocked rawMin rawMax costBasis with
      | .error e => .error e
      | .ok floorMin => clampTo posLower posUpper floorMin rawMax s.askShape
    else
      let rawMin := satSubI32 activeId s.askMaxOff
      let rawMax := satSubI32 activeId s.askMinOff
      match applyCeil s.costFloorLocked rawMin rawMax costBasis with
      | .error e => .error e
      | .ok ceilMax => clampTo posLower posUpper rawMin ceilMax s.askShape
  | 2 =>  -- BID, lines 391-416 (no cost-basis constraint on the bid side)
    if s.bidShape = 0 then .error "SideDisabled" else
    let rawMin := if isTokenX then satAddI32 activeId s.bidMinOff else satSubI32 activeId s.bidMaxOff
    let rawMax := if isTokenX then satAddI32 activeId s.bidMaxOff else satSubI32 activeId s.bidMinOff
    clampTo posLower posUpper rawMin rawMax s.bidShape
  | 3 =>  -- DUAL, lines 417-466
    if s.askShape = 0 || s.bidShape = 0 || s.askShape != s.bidShape then .error "SideDisabled" else
    if isTokenX then
      let rawMin := satAddI32 activeId s.bidMinOff
      let rawMax := satAddI32 activeId s.askMaxOff
      match applyFloor s.costFloorLocked rawMin rawMax costBasis with
      | .error e => .error e
      | .ok floorMin => clampTo posLower posUpper floorMin rawMax s.askShape
    else
      let rawMin := satSubI32 activeId s.askMaxOff
      let rawMax := satSubI32 activeId s.bidMinOff
      match applyCeil s.costFloorLocked rawMin rawMax costBasis with
      | .error e => .error e
      | .ok ceilMax => clampTo posLower posUpper rawMin ceilMax s.askShape
  | _ => .error "InvalidInstructionData"  -- line 467

theorem applyFloor_ok {locked : Bool} {rawMin rawMax cb fm : Int}
    (h : applyFloor locked rawMin rawMax cb = .ok fm) : locked = true → cb ≤ fm := by
  unfold applyFloor at h
  intro hl; subst hl
  simp only [ite_true] at h
  split at h
  · exact absurd h (by simp)
  · simp only [Except.ok.injEq] at h; subst h; omega

theorem applyCeil_ok {locked : Bool} {rawMin rawMax cb cm : Int}
    (h : applyCeil locked rawMin rawMax cb = .ok cm) : locked = true → cm ≤ cb := by
  unfold applyCeil at h
  intro hl; subst hl
  simp only [ite_true] at h
  split at h
  · exact absurd h (by simp)
  · simp only [Except.ok.injEq] at h; subst h; omega

theorem clampTo_ok {lo' hi' lo hi : Int} {shape : Nat} {t : ClampedTarget}
    (h : clampTo lo' hi' lo hi shape = .ok t) :
    lo' ≤ t.minBin ∧ t.minBin ≤ t.maxBin ∧ t.maxBin ≤ hi' ∧ lo ≤ t.minBin ∧ t.maxBin ≤ hi := by
  unfold clampTo at h
  split at h
  · exact absurd h (by simp)
  · simp only [Except.ok.injEq] at h; subst h; simp only; omega

/-- **Clamped range respects the PositionV2 envelope and the cost floor.**
Every accepted target satisfies `pos_lower <= min_bin <= max_bin <= pos_upper`. When the spec's
cost floor is locked, ASK and DUAL targets never go below the cost basis in price:
* canonical pools (`is_token_x`, price rises with bin id): `min_bin >= cost_basis_bin`;
* inverted pools (`!is_token_x`, price falls with bin id): `max_bin <= cost_basis_bin`.
The BID side has no cost constraint by design (it buys, it does not sell below cost); see
`bid_side_has_no_cost_floor`. -/
theorem clamped_range_respects_envelope_and_cost_floor (s : Spec) (isTokenX : Bool)
    (activeId costBasis posLower posUpper : Int) (side : Nat) (t : ClampedTarget)
    (h : computeClampedSideRange s isTokenX activeId costBasis posLower posUpper side = .ok t) :
    posLower ≤ t.minBin ∧ t.minBin ≤ t.maxBin ∧ t.maxBin ≤ posUpper ∧
    (side = 1 ∨ side = 2 ∨ side = 3) ∧
    ((side = 1 ∨ side = 3) → s.costFloorLocked = true →
      (isTokenX = true → costBasis ≤ t.minBin) ∧ (isTokenX = false → t.maxBin ≤ costBasis)) := by
  unfold computeClampedSideRange at h
  split at h
  · split at h; · exact absurd h (by simp)
    cases isTokenX
    · simp only [Bool.false_eq_true, ite_false] at h
      split at h; · exact absurd h (by simp)
      rename_i cm hcm
      have hc := applyCeil_ok hcm
      have := clampTo_ok h
      refine ⟨this.1, this.2.1, this.2.2.1, by simp, fun _ hl => ⟨by simp, fun _ => ?_⟩⟩
      have := hc hl; omega
    · simp only [ite_true] at h
      split at h; · exact absurd h (by simp)
      rename_i fm hfm
      have hc := applyFloor_ok hfm
      have := clampTo_ok h
      refine ⟨this.1, this.2.1, this.2.2.1, by simp, fun _ hl => ⟨fun _ => ?_, by simp⟩⟩
      have := hc hl; omega
  · split at h; · exact absurd h (by simp)
    have := clampTo_ok h
    exact ⟨this.1, this.2.1, this.2.2.1, by simp, fun hs => by omega⟩
  · split at h; · exact absurd h (by simp)
    cases isTokenX
    · simp only [Bool.false_eq_true, ite_false] at h
      split at h; · exact absurd h (by simp)
      rename_i cm hcm
      have hc := applyCeil_ok hcm
      have := clampTo_ok h
      refine ⟨this.1, this.2.1, this.2.2.1, by simp, fun _ hl => ⟨by simp, fun _ => ?_⟩⟩
      have := hc hl; omega
    · simp only [ite_true] at h
      split at h; · exact absurd h (by simp)
      rename_i fm hfm
      have hc := applyFloor_ok hfm
      have := clampTo_ok h
      refine ⟨this.1, this.2.1, this.2.2.1, by simp, fun _ hl => ⟨fun _ => ?_, by simp⟩⟩
      have := hc hl; omega
  · exact absurd h (by simp)

/-- The cost floor is deliberately not applied on the BID side: a locked spec can still accept a
BID range entirely below the cost basis (concrete witness). The requested blanket statement
"`cost_floor_locked -> min_bin >= cost_basis_bin`" is therefore false for side 2, and is proved
above only for the sides and polarities where the Rust enforces it. -/
theorem bid_side_has_no_cost_floor :
    computeClampedSideRange ⟨0, 5, 1, -10, 0, 1, true⟩ true 100 1000 50 150 2 =
      .ok ⟨90, 100, 1⟩ := by rfl

/-! ## Add-liquidity payload check — `verify_add_liquidity_payload`, lines 474-541 -/

/-- Decoded `AddLiquidityByStrategy` fields (`add_data[8..41]`, lines 493-499). -/
structure AddIx where
  amountX : Nat
  amountY : Nat
  activeId : Int
  maxActiveBinSlippage : Int
  minBin : Int
  maxBin : Int
  strategyType : Nat
  deriving Repr, DecidableEq

/-- `max_allowed_slip_bins` — lines 505-511 (i32 arithmetic on u16 operands, so no overflow; Rust
`/` truncates toward zero, modelled with `Int.tdiv`). -/
def maxAllowedSlipBins (binStep maxSlippageBps : Nat) : Int :=
  min MAX_KEEPER_ADD_LIQ_SLIPPAGE_BINS
    (max 1 (((maxSlippageBps : Int) + (binStep : Int) - 1).tdiv (binStep : Int)))

theorem maxAllowedSlipBins_le (b m : Nat) : maxAllowedSlipBins b m ≤ MAX_KEEPER_ADD_LIQ_SLIPPAGE_BINS :=
  Int.min_le_left _ _

/-- Faithful model of `verify_add_liquidity_payload` (`program-crank/src/lib.rs:474-541`), after the
discriminator check (lines 488-491). `binStep >= 1` is guaranteed by line 1023. -/
def verifyAddLiquidity (a : AddIx) (t : ClampedTarget) (activeId : Int) (binStep maxSlippageBps : Nat)
    (isTokenX costFloorLocked : Bool) (costBasis : Int) (checkCostFloor : Bool) :
    Except String (Nat × Nat) :=
  -- line 501
  if a.activeId != activeId then .error "ActiveBinMismatch" else
  -- line 512
  if a.maxActiveBinSlippage < 0 || a.maxActiveBinSlippage > maxAllowedSlipBins binStep maxSlippageBps then
    .error "SlippageExceeded" else
  -- lines 516-523
  if checkCostFloor && costFloorLocked && isTokenX && a.minBin < costBasis then
    .error "CostFloorViolation" else
  if checkCostFloor && costFloorLocked && !isTokenX && a.maxBin > costBasis then
    .error "CostFloorViolation" else
  -- line 526
  if a.minBin != t.minBin || a.maxBin != t.maxBin then .error "SpecBinMismatch" else
  -- line 532
  if a.strategyType < 6 || a.strategyType > 8 then .error "SpecShapeMismatch" else
  -- lines 535-538
  if a.strategyType - 5 != t.shape then .error "SpecShapeMismatch" else
  .ok (a.amountX, a.amountY)

/-- An accepted add-liquidity payload uses exactly the clamped target bins, the live active bin,
a bounded slippage (`0 <= slip <= 100` bins), and an **ImBalanced** strategy (`6`, `7` or `8`)
whose shape matches the spec. -/
theorem add_liquidity_payload_sound (a : AddIx) (t : ClampedTarget) (activeId : Int)
    (binStep maxSlip : Nat) (isTokenX locked : Bool) (costBasis : Int) (chk : Bool) (r : Nat × Nat)
    (h : verifyAddLiquidity a t activeId binStep maxSlip isTokenX locked costBasis chk = .ok r) :
    a.activeId = activeId ∧ a.minBin = t.minBin ∧ a.maxBin = t.maxBin ∧
    0 ≤ a.maxActiveBinSlippage ∧ a.maxActiveBinSlippage ≤ MAX_KEEPER_ADD_LIQ_SLIPPAGE_BINS ∧
    (a.strategyType = 6 ∨ a.strategyType = 7 ∨ a.strategyType = 8) ∧
    a.strategyType - 5 = t.shape ∧ r = (a.amountX, a.amountY) := by
  unfold verifyAddLiquidity at h
  repeat' (split at h; · exact absurd h (by simp))
  rename_i h1 h2 h3 h4 h5 h6 h7
  simp only [Except.ok.injEq] at h
  simp at h1 h2 h5 h6 h7
  have := maxAllowedSlipBins_le binStep maxSlip
  refine ⟨h1, h5.1, h5.2, h2.1, by omega, by omega, h7, h.symm⟩

/-! ## The crank's arithmetic gate — `ix_permissionless_crank`, lines 862-1419 -/

/-- Inputs of one crank attempt: spec state, live pool state, the two decoded add payloads, and the
canonical vault ATA balances before remove (`pre`), after remove (`post`) and after add (`fin`). -/
structure CrankIn where
  spec : Spec
  isTokenX : Bool
  triggerDriftBins : Nat
  cooldownSec : Nat
  maxSlippageBps : Nat
  costBasis : Int
  lastCenterBin : Int
  lastRebalanceTs : Int
  activeId : Int
  binStep : Nat
  posLower : Int
  posUpper : Int
  now : Int
  sideMode : Nat
  removeDataLen : Nat
  add1 : AddIx
  add2 : AddIx
  preX : Nat
  preY : Nat
  postX : Nat
  postY : Nat
  finX : Nat
  finY : Nat

/-- Lines 896, 1023, 1046, 1054-1060: side-mode range, `bin_step != 0`, a well-formed PositionV2
envelope, then the **drift** gate (`(active_id as i64 - last_center_bin as i64).unsigned_abs()`,
exact for `i32` inputs) and the **cooldown** gate (`now.saturating_sub(last_rebalance_ts)`). -/
def gate (i : CrankIn) : Except String Unit :=
  if i.sideMode < 1 || i.sideMode > 4 then .error "InvalidInstructionData" else
  if i.binStep = 0 then .error "InvalidLbPair" else
  if i.posLower > i.posUpper then .error "InvalidPositionAccount" else
  if (i.activeId - i.lastCenterBin).natAbs < i.triggerDriftBins then .error "DriftNotMet" else
  if satSubI64 i.now i.lastRebalanceTs < (i.cooldownSec : Int) then .error "CooldownNotMet" else
  .ok ()

def sideRange (i : CrankIn) (n : Nat) : Except String ClampedTarget :=
  computeClampedSideRange i.spec i.isTokenX i.activeId i.costBasis i.posLower i.posUpper n

def verifyAdd (i : CrankIn) (a : AddIx) (t : ClampedTarget) (chk : Bool) : Except String (Nat × Nat) :=
  verifyAddLiquidity a t i.activeId i.binStep i.maxSlippageBps i.isTokenX i.spec.costFloorLocked
    i.costBasis chk

/-- Step 8 — lines 1098-1181: clamp the target range(s) and validate the add payload(s) against
them, plus the H-4 cross-side pre-checks. Returns `target1`. -/
def step8 (i : CrankIn) : Except String ClampedTarget :=
  if i.sideMode = 4 then
    match sideRange i 1 with
    | .error e => .error e
    | .ok tAsk =>
    match sideRange i 2 with
    | .error e => .error e
    | .ok tBid =>
    match verifyAdd i i.add1 tAsk true with
    | .error e => .error e
    | .ok (ax1, ay1) =>
    match verifyAdd i i.add2 tBid false with
    | .error e => .error e
    | .ok (ax2, ay2) =>
    if (if i.isTokenX then ay1 else ax1) != 0 || (if i.isTokenX then ax2 else ay2) != 0 then
      .error "CostFloorViolation" else .ok tAsk
  else
    match sideRange i i.sideMode with
    | .error e => .error e
    | .ok t1 =>
    match verifyAdd i i.add1 t1 (i.sideMode = 1 || i.sideMode = 3) with
    | .error e => .error e
    | .ok (ax1, ay1) =>
    if i.sideMode = 1 && (if i.isTokenX then ay1 else ax1) != 0 then .error "SideDisabled" else
    if i.sideMode = 2 && (if i.isTokenX then ax1 else ay1) != 0 then .error "CostFloorViolation" else
    .ok t1

def postAsk (i : CrankIn) : Nat := if i.isTokenX then i.postX else i.postY
def postBid (i : CrankIn) : Nat := if i.isTokenX then i.postY else i.postX
def finAsk (i : CrankIn) : Nat := if i.isTokenX then i.finX else i.finY
def finBid (i : CrankIn) : Nat := if i.isTokenX then i.finY else i.finX

/-- Step 10 — lines 1263-1342: post-remove balance verification (98% of the post-remove balance
must be in the add payload; no cross-side injection; no stranding of enabled sides). -/
def step10 (i : CrankIn) (target1 : ClampedTarget) : Except String Unit :=
  let add1X := i.add1.amountX
  let add1Y := i.add1.amountY
  -- `add2_x/add2_y` are `0` unless `side_mode == 4` (line 1180)
  let add2X := if i.sideMode = 4 then i.add2.amountX else 0
  let add2Y := if i.sideMode = 4 then i.add2.amountY else 0
  let removedX := satSubU64 i.postX i.preX
  let removedY := satSubU64 i.postY i.preY
  let removedAsk := if i.isTokenX then removedX else removedY
  let removedBid := if i.isTokenX then removedY else removedX
  let canX := decide (target1.maxBin ≥ i.activeId)
  let canY := decide (target1.minBin ≤ i.activeId)
  match i.sideMode with
  | 1 =>
    let ixAsk := if i.isTokenX then add1X else add1Y
    let ixBid := if i.isTokenX then add1Y else add1X
    if ixBid != 0 then .error "SideDisabled" else
    if postAsk i = 0 || ixAsk < minRequiredDeploy (postAsk i) then .error "InsufficientDeployed" else
    if i.removeDataLen > 0 && removedBid > 0 && i.spec.bidShape != 0 then .error "Stranded" else .ok ()
  | 2 =>
    let ixBid := if i.isTokenX then add1Y else add1X
    let ixAsk := if i.isTokenX then add1X else add1Y
    if ixAsk != 0 then .error "CostFloorViolation" else
    if postBid i = 0 || ixBid < minRequiredDeploy (postBid i) then .error "InsufficientDeployed" else
    if i.removeDataLen > 0 && removedAsk > 0 && i.spec.askShape != 0 then .error "Stranded" else .ok ()
  | 3 =>
    if add1X = 0 && add1Y = 0 then .error "InsufficientDeployed" else
    if canX && i.postX > 0 && add1X < minRequiredDeploy i.postX then .error "InsufficientDeployed" else
    if canY && i.postY > 0 && add1Y < minRequiredDeploy i.postY then .error "InsufficientDeployed" else
    if i.removeDataLen > 0 && ((removedX > 0 && !canX) || (removedY > 0 && !canY)) then
      .error "Stranded" else .ok ()
  | 4 =>
    let ix1Ask := if i.isTokenX then add1X else add1Y
    let ix1Bid := if i.isTokenX then add1Y else add1X
    let ix2Bid := if i.isTokenX then add2Y else add2X
    let ix2Ask := if i.isTokenX then add2X else add2Y
    if ix1Bid != 0 || ix2Ask != 0 then .error "CostFloorViolation" else
    if postAsk i = 0 || ix1Ask < minRequiredDeploy (postAsk i) || postBid i = 0 ||
        ix2Bid < minRequiredDeploy (postBid i) then .error "InsufficientDeployed" else .ok ()
  | _ => .error "InvalidInstructionData"

/-- Step 11b — lines 1370-1409: post-add **actual** delta verification, re-reading the vault ATAs
after the Meteora CPI(s): `deployed = post.saturating_sub(final)` must meet the 98% rule. -/
def step11 (i : CrankIn) (target1 : ClampedTarget) : Except String Unit :=
  let deployedX := satSubU64 i.postX i.finX
  let deployedY := satSubU64 i.postY i.finY
  let deployedAsk := if i.isTokenX then deployedX else deployedY
  let deployedBid := if i.isTokenX then deployedY else deployedX
  let canX := decide (target1.maxBin ≥ i.activeId)
  let canY := decide (target1.minBin ≤ i.activeId)
  match i.sideMode with
  | 1 => if deployedAsk < minRequiredDeploy (postAsk i) then .error "InsufficientDeployed" else .ok ()
  | 2 => if deployedBid < minRequiredDeploy (postBid i) then .error "InsufficientDeployed" else .ok ()
  | 3 =>
    if deployedX = 0 && deployedY = 0 then .error "InsufficientDeployed" else
    if canX && i.postX > 0 && deployedX < minRequiredDeploy i.postX then .error "InsufficientDeployed" else
    if canY && i.postY > 0 && deployedY < minRequiredDeploy i.postY then .error "InsufficientDeployed" else
    .ok ()
  | 4 =>
    if deployedAsk < minRequiredDeploy (postAsk i) || deployedBid < minRequiredDeploy (postBid i) then
      .error "InsufficientDeployed" else .ok ()
  | _ => .error "InvalidInstructionData"

/-- Faithful model of the arithmetic gate of `ix_permissionless_crank` (lines 862-1419), in Rust
order. Returns the new `(last_center_bin, last_rebalance_ts)` committed at lines 1412-1416. -/
def crank (i : CrankIn) : Except String (Int × Int) :=
  match gate i with
  | .error e => .error e
  | .ok () =>
  match step8 i with
  | .error e => .error e
  | .ok target1 =>
  match step10 i target1 with
  | .error e => .error e
  | .ok () =>
  match step11 i target1 with
  | .error e => .error e
  | .ok () => .ok (i.activeId, i.now)

theorem crank_ok (i : CrankIn) (r : Int × Int) (h : crank i = .ok r) :
    gate i = .ok () ∧ ∃ t, step8 i = .ok t ∧ step10 i t = .ok () ∧ step11 i t = .ok () ∧
      r = (i.activeId, i.now) := by
  unfold crank at h
  split at h; · exact absurd h (by simp)
  rename_i hg
  split at h; · exact absurd h (by simp)
  rename_i t ht
  split at h; · exact absurd h (by simp)
  rename_i h10
  split at h; · exact absurd h (by simp)
  rename_i h11
  simp only [Except.ok.injEq] at h
  exact ⟨hg, t, ht, h10, h11, h.symm⟩

/-- **Drift and cooldown are required.** An accepted crank implies the active bin moved at least
`trigger_drift_bins` from the last centre, and at least `cooldown_sec` seconds (as an exact,
unsaturated integer difference) have passed since the last rebalance. It then records
`last_center_bin := active_id` and `last_rebalance_ts := now`. -/
theorem drift_and_cooldown_required (i : CrankIn) (r : Int × Int) (h : crank i = .ok r) :
    i.triggerDriftBins ≤ (i.activeId - i.lastCenterBin).natAbs ∧
    (i.cooldownSec : Int) ≤ i.now - i.lastRebalanceTs ∧
    r = (i.activeId, i.now) := by
  obtain ⟨hg, t, -, -, -, hr⟩ := crank_ok i r h
  unfold gate at hg
  repeat' (split at hg; · exact absurd hg (by simp))
  rename_i hd hc
  exact ⟨by omega, satSubI64_ge_imp (by omega) (by omega), hr⟩

/-- `min_required_deploy` is the 98% rule: whenever `deployed >= min_required_deploy(avail)`,
at most 2% of `avail` can remain (`remaining * 100 <= avail * 2`), and something was deployed. -/
theorem min_required_deploy_98 (avail deployed : Nat) (h : minRequiredDeploy avail ≤ deployed) :
    avail - deployed ≤ avail / 50 ∧ (avail - deployed) * 100 ≤ avail * 2 ∧
    (avail > 0 → deployed ≥ 1) := by
  unfold minRequiredDeploy satSubU64 at h
  split at h <;> omega

/-- `post - final` with Rust's `saturating_sub` meeting the 98% rule forces the final ATA balance
below 2% of `post` — dust left behind can never exceed 2% of what was available. -/
theorem final_balance_le_two_percent (post fin : Nat) (hp : 0 < post)
    (h : minRequiredDeploy post ≤ satSubU64 post fin) : fin * 100 ≤ post * 2 := by
  unfold minRequiredDeploy satSubU64 at h
  split at h <;> omega

theorem step8_strategies (i : CrankIn) (t : ClampedTarget) (h : step8 i = .ok t) :
    (i.add1.strategyType = 6 ∨ i.add1.strategyType = 7 ∨ i.add1.strategyType = 8) ∧
    (i.sideMode = 4 → (i.add2.strategyType = 6 ∨ i.add2.strategyType = 7 ∨ i.add2.strategyType = 8)) := by
  unfold step8 at h
  split at h
  · rename_i h4
    split at h; · exact absurd h (by simp)
    split at h; · exact absurd h (by simp)
    split at h; · exact absurd h (by simp)
    rename_i r1 hr1
    split at h; · exact absurd h (by simp)
    rename_i r2 hr2
    exact ⟨(add_liquidity_payload_sound _ _ _ _ _ _ _ _ _ _ hr1).2.2.2.2.2.1,
      fun _ => (add_liquidity_payload_sound _ _ _ _ _ _ _ _ _ _ hr2).2.2.2.2.2.1⟩
  · rename_i h4
    split at h; · exact absurd h (by simp)
    split at h; · exact absurd h (by simp)
    rename_i r1 hr1
    exact ⟨(add_liquidity_payload_sound _ _ _ _ _ _ _ _ _ _ hr1).2.2.2.2.2.1, fun h' => absurd h' h4⟩

/-- **Anti-grief: ImBalanced strategy and non-stranding.** An accepted crank implies:
* the add payload(s) use an ImBalanced `StrategyType` in `{6, 7, 8}`;
* for single-sided ASK (`side_mode = 1`) and BID (`2`), the targeted side had a non-zero balance
  after the remove, and its final vault-ATA balance is `<= 2%` of that
  (`final * 100 <= post * 2`, i.e. `>= 98%` actually left the vault into Meteora bins);
* for SPLIT_DUAL (`side_mode = 4`), the same holds for **both** sides, and the second payload is
  also ImBalanced. -/
theorem anti_grief_imbalanced_and_non_stranding (i : CrankIn) (r : Int × Int)
    (h : crank i = .ok r) :
    (i.add1.strategyType = 6 ∨ i.add1.strategyType = 7 ∨ i.add1.strategyType = 8) ∧
    (i.sideMode = 4 → (i.add2.strategyType = 6 ∨ i.add2.strategyType = 7 ∨ i.add2.strategyType = 8)) ∧
    (i.sideMode = 1 → postAsk i > 0 ∧ finAsk i * 100 ≤ postAsk i * 2) ∧
    (i.sideMode = 2 → postBid i > 0 ∧ finBid i * 100 ≤ postBid i * 2) ∧
    (i.sideMode = 4 → postAsk i > 0 ∧ finAsk i * 100 ≤ postAsk i * 2 ∧
                      postBid i > 0 ∧ finBid i * 100 ≤ postBid i * 2) := by
  obtain ⟨-, t, h8, h10, h11, -⟩ := crank_ok i r h
  obtain ⟨s1, s2⟩ := step8_strategies i t h8
  refine ⟨s1, s2, ?_, ?_, ?_⟩
  · intro hm
    unfold step10 at h10; unfold step11 at h11
    simp only [hm] at h10 h11
    unfold postAsk finAsk at *
    cases hx : i.isTokenX <;> simp only [hx, Bool.false_eq_true, ite_true, ite_false] at h10 h11 ⊢ <;>
    · split at h10; · exact absurd h10 (by simp)
      split at h10; · exact absurd h10 (by simp)
      rename_i hp
      split at h11; · exact absurd h11 (by simp)
      rename_i hd
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hp hd
      exact ⟨by omega, final_balance_le_two_percent _ _ (by omega) hd⟩
  · intro hm
    unfold step10 at h10; unfold step11 at h11
    simp only [hm] at h10 h11
    unfold postBid finBid at *
    cases hx : i.isTokenX <;> simp only [hx, Bool.false_eq_true, ite_true, ite_false] at h10 h11 ⊢ <;>
    · split at h10; · exact absurd h10 (by simp)
      split at h10; · exact absurd h10 (by simp)
      rename_i hp
      split at h11; · exact absurd h11 (by simp)
      rename_i hd
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hp hd
      exact ⟨by omega, final_balance_le_two_percent _ _ (by omega) hd⟩
  · intro hm
    unfold step10 at h10; unfold step11 at h11
    simp only [hm] at h10 h11
    unfold postAsk finAsk postBid finBid at *
    cases hx : i.isTokenX <;> simp only [hx, Bool.false_eq_true, ite_true, ite_false] at h10 h11 ⊢ <;>
    · split at h10; · exact absurd h10 (by simp)
      split at h10; · exact absurd h10 (by simp)
      rename_i hp
      split at h11; · exact absurd h11 (by simp)
      rename_i hd
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hp hd
      exact ⟨by omega, final_balance_le_two_percent _ _ (by omega) hd.1, by omega,
        final_balance_le_two_percent _ _ (by omega) hd.2⟩

end ZapLabs.Crank
