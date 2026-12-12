-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Zappos01.Div

/-!
# `SettleSolToOwner`: fee and lamport moves (pc 2460 to 2710)

| pc | theorem | what it proves |
|---|---|---|
| 2460-2466 | `close_gate` | when the vault is closed |
| 2467-2480, 2497-2510 | `close_amounts`, `open_amounts` | payout and fee basis |
| 2511-2519 | `fee_zero_branch` | no fee for the owner or at 0 bps |
| 2520-2521 | `fee_cap` | rate = min(bps, 200) |
| 2522-2529 | `fee_muldiv` | fee = basis * rate / 10000, exact |
| 2530-2548 | `move_vault` | vault keeps total - payout |
| 2549-2565, 2688-2692 | `move_owner` | owner gets payout - fee |
| 2693-2710 | `move_treasury` | treasury gets the fee |

`settle_block` chains them. Its starting point, `SettleStart`, describes
the handler's registers and locals at pc 2460. Here that state is a
hypothesis; `settle_checks` (SettleEnter.lean) proves that the checks before
it, pc 584 to 2459, end in it. No syscall is executed in the block, so it
contains no CPI.
-/

namespace BytecodeProofs.Zappos01
open Svm

/-! ## What the block computes, as arithmetic -/

/-- The vault is closed when the caller asks for it (`rest[0] = 1`) and the
position is withdrawn (status 2) or its account is gone. -/
def Closes (want status absent : Nat) : Prop := want = 1 ∧ (status = 2 ∨ absent % 2 = 1)

instance (a b c : Nat) : Decidable (Closes a b c) := inferInstanceAs (Decidable (_ ∧ _))

/-- Lamports that leave the vault: everything on close, else all but rent. -/
def payout (close : Prop) [Decidable close] (total rent : Nat) : Nat :=
  if close then total else total - rent

/-- Basis points actually charged. -/
def effectiveBps (isOwner bps : Nat) : Nat :=
  if isOwner % 2 = 1 ∨ bps = 0 then 0 else min bps 200

/-- The protocol fee on `basis` lamports. -/
def feeOf (isOwner bps basis : Nat) : Nat := basis * effectiveBps isOwner bps / 10000

/-- **Sovereign exit: the vault owner pays no fee.** -/
theorem feeOf_owner {isOwner : Nat} (h : isOwner % 2 = 1) (bps basis : Nat) :
    feeOf isOwner bps basis = 0 := by simp [feeOf, effectiveBps, h]

theorem feeOf_zero_bps (isOwner basis : Nat) : feeOf isOwner 0 basis = 0 := by
  simp [feeOf, effectiveBps]

/-- **The rate never exceeds 200 bps**, whatever the config says. -/
theorem effectiveBps_le (isOwner bps : Nat) : effectiveBps isOwner bps ≤ 200 := by
  unfold effectiveBps; split <;> omega

/-- The fee is at most 2% of the basis. -/
theorem feeOf_le (isOwner bps basis : Nat) : feeOf isOwner bps basis ≤ basis / 50 := by
  have h := effectiveBps_le isOwner bps
  have : basis * effectiveBps isOwner bps ≤ basis * 200 := Nat.mul_le_mul_left _ h
  simp only [feeOf]; omega

/-! ## The machine state inside the block -/

/-- Handler locals the block reads. `F` is the stack offset of `r10`. -/
structure Slots (F v t total isOwner : Nat) (s : ByteArray) : Prop where
  vault : (slot s (F - 2720)).toNat = 0x400000000 + v
  total : (slot s (F - 2712)).toNat = total
  owner : (slot s (F - 2688)).toNat = isOwner
  treasury : (slot s (F - 2672)).toNat = 0x400000000 + t

theorem Slots.below {F v t total isOwner : Nat} {s s' : ByteArray}
    (h : Slots F v t total isOwner s) (hF : 4096 ≤ F) (b : Below F s s') :
    Slots F v t total isOwner s' :=
  ⟨by rw [b.slot (by omega)]; exact h.vault, by rw [b.slot (by omega)]; exact h.total,
    by rw [b.slot (by omega)]; exact h.owner, by rw [b.slot (by omega)]; exact h.treasury⟩

/-- Writing the `can_close` local leaves the others alone. -/
theorem Slots.close {F v t total isOwner : Nat} {s : ByteArray}
    (h : Slots F v t total isOwner s) (hF : 4096 ≤ F) (x : Nat) :
    Slots F v t total isOwner (storeLE s (F - 2704) x 8) :=
  ⟨by rw [slot_store_ne _ _ _ _ (by omega)]; exact h.vault,
    by rw [slot_store_ne _ _ _ _ (by omega)]; exact h.total,
    by rw [slot_store_ne _ _ _ _ (by omega)]; exact h.owner,
    by rw [slot_store_ne _ _ _ _ (by omega)]; exact h.treasury⟩

/-- The stack the block runs on: `n` bytes, with room for two callee frames. -/
structure Room (F n : Nat) : Prop where
  lo : 4096 ≤ F
  hi : F + 8192 ≤ n
  size : n ≤ 2 ^ 32

/-- Machine facts that hold throughout: frames, frame pointer, the owner
destination in r9, the locals, and account memory `M`. -/
structure At (F n v o t total isOwner closeVal : Nat) (fs : List Frame) (M : Memory) (pc : Nat)
    (m : Machine) : Prop where
  pc : m.pc = pc
  frames : m.frames = fs
  r10 : (m.getReg 10).toNat = 0x200000000 + F
  r9 : (m.getReg 9).toNat = 0x400000000 + o
  mem : ∃ s, m.mem = onStack M s ∧ s.size = n ∧ Slots F v t total isOwner s ∧
    (slot s (F - 2704)).toNat = closeVal

section
variable (f : FeatureSet) {F n v o t total isOwner closeVal : Nat} {fs : List Frame} {M : Memory}

set_option hygiene false in
/-- `At` after a block that only computes. -/
macro "at_frame" : tactic => `(tactic| (
  constructor
  case mem => exact ⟨s, by simp only [sbpf]; exact hmem, hsz, hs, hcl⟩
  all_goals simp [sbpf, hpc, hfr, hr10, hr9]))

/-! ## pc 2497 to 2510: keep the vault open -/

theorem open_amounts (room : Room F n) {m : Machine} {rent : Nat}
    (st : At F n v o t total isOwner closeVal fs M 2497 m) (h7 : (m.getReg 7).toNat = rent) :
    Reaches (prog f) 14 m fun m' =>
      (total ≤ rent ∧ At F n v o t total isOwner 0 fs M 2659 m') ∨
      (rent < total ∧ At F n v o t total isOwner 0 fs M 2511 m' ∧ m'.getReg 6 = m.getReg 6 ∧
        (m'.getReg 8).toNat = total - rent ∧ (m'.getReg 1).toNat = total - rent) := by
  obtain ⟨hpc, hfr, hr10, hr9, s, hmem, hsz, hs, hcl⟩ := st
  obtain ⟨lo, hi, hz⟩ := room
  obtain ⟨T, hT⟩ : ∃ T, slot s (F - 2712) = T := ⟨_, rfl⟩
  have htot := hs.total
  rw [hT] at htot
  refine step_stack_load (gaps f) (s := F - 2712) (pc := 2497) (M := M) (stk := s) hpc (i2497 f) hmem
    (by omega) (by omega) (by uint_omega) hT ?_
  obtain ⟨R, hR⟩ : ∃ R, m.getReg 7 = R := ⟨_, rfl⟩
  rw [hR] at h7
  xalus 2498 2499 2500
  refine step_stack_store (gaps f) (s := F - 2704) (pc := 2501) (M := M) (stk := s)
    (by simp [sbpf, hpc]) (i2501 f) (by simp [sbpf, hmem]) (by omega) (by omega) (by uint_omega) ?_
  xalu 2502
  xflag 2503 2504 (T < T - R) using hR
  xalu 2505
  xsat 2506 2507 T R using hR
  xalu 2508
  have hsat := satSub_toNat T R
  refine step_stack_load (gaps f) (s := F - 2712) (pc := 2509) (M := M)
    (stk := storeLE s (F - 2704) (0 : U64).toNat 8) (v := T) (by simp [sbpf])
    (i2509 f) (by simp [sbpf, Operand.sx]) (by simp; omega) (by simp; omega) (by uint_omega)
    (by rw [slot_store_ne _ _ _ _ (by omega), hT]) ?_
  have keep : ∀ pc' (m' : Machine), m'.pc = pc' → m'.frames = m.frames →
      m'.getReg 10 = m.getReg 10 → m'.getReg 9 = m.getReg 9 →
      m'.mem = onStack M (storeLE s (F - 2704) (0 : U64).toNat 8) →
      At F n v o t total isOwner 0 fs M pc' m' := by
    intro pc' m' e1 e2 e3 e4 e5
    refine ⟨e1, e2.trans hfr, by rw [e3]; exact hr10, by rw [e4]; exact hr9, _, e5,
      by simp [hsz], hs.close lo _, ?_⟩
    rw [slot_store_same _ _ _ (by omega)]; rfl
  by_cases c : total ≤ rent
  · refine Reaches.next_at (pc := 2510) (by simp [sbpf]) (i2510 f)
      (exec_jmp_to (pc := 2510) (t := 2659) (by simp [sbpf]) (by decide +kernel)
        (by simp [sbpf, Cond.eval, Cond.evalBy, Operand.sx, hR, UInt64.le_iff_toNat_le]; omega)) ?_
    exact .done (Or.inl ⟨c, keep _ _ (by simp [sbpf]) (by simp [sbpf]) (by simp [sbpf])
      (by simp [sbpf]) (by simp [sbpf, Operand.sx])⟩)
  · refine Reaches.next_at (pc := 2510) (by simp [sbpf]) (i2510 f)
      (exec_jmp_false
        (by simp [sbpf, Cond.eval, Cond.evalBy, Operand.sx, hR, UInt64.lt_iff_toNat_lt]; omega)) ?_
    refine .done (Or.inr ⟨by omega, keep _ _ (by simp [sbpf]) (by simp [sbpf]) (by simp [sbpf])
      (by simp [sbpf]) (by simp [sbpf, Operand.sx]), by simp [sbpf], ?_, ?_⟩)
    · simp [sbpf, hsat, htot, h7]
    · simp [sbpf, hsat, htot, h7]

/-! ## pc 2467 to 2480: close the vault -/

theorem close_amounts (room : Room F n) {m : Machine} {rent : Nat}
    (st : At F n v o t total isOwner closeVal fs M 2467 m) (h7 : (m.getReg 7).toNat = rent) :
    Reaches (prog f) 14 m fun m' =>
      (total = 0 ∧ At F n v o t total isOwner closeVal fs M 2659 m') ∨
      (0 < total ∧ At F n v o t total isOwner 1 fs M 2511 m' ∧ m'.getReg 6 = m.getReg 6 ∧
        (m'.getReg 8).toNat = total ∧ (m'.getReg 1).toNat = total - rent) := by
  obtain ⟨hpc, hfr, hr10, hr9, s, hmem, hsz, hs, hcl⟩ := st
  obtain ⟨lo, hi, hz⟩ := room
  obtain ⟨T, hT⟩ : ∃ T, slot s (F - 2712) = T := ⟨_, rfl⟩
  have htot := hs.total
  rw [hT] at htot
  have hsat := satSub_toNat T (m.getReg 7)
  obtain ⟨R, hR⟩ : ∃ R, m.getReg 7 = R := ⟨_, rfl⟩
  rw [hR] at h7 hsat
  refine step_stack_load (gaps f) (s := F - 2712) (pc := 2467) (M := M) (stk := s) hpc (i2467 f) hmem
    (by omega) (by omega) (by uint_omega) hT ?_
  by_cases c : total = 0
  · xjt 2468 2659
    exact .done (Or.inl ⟨c, by at_frame⟩)
  · xjf 2468
    refine step_stack_load (gaps f) (s := F - 2712) (pc := 2469) (M := M) (stk := s)
      (by simp [sbpf, hpc]) (i2469 f) (by simp [sbpf, hmem]) (by omega) (by omega) (by uint_omega) hT ?_
    xalus 2470 2471 2472 2473
    refine step_stack_store (gaps f) (s := F - 2704) (pc := 2474) (M := M) (stk := s)
      (by simp [sbpf, hpc]) (i2474 f) (by simp [sbpf, hmem]) (by omega) (by omega) (by uint_omega) ?_
    xflag 2475 2476 (T < T - R) using hR
    xsat 2477 2478 T R using hR
    refine step_stack_load (gaps f) (s := F - 2712) (pc := 2479) (M := M)
      (stk := storeLE s (F - 2704) (1 : U64).toNat 8) (v := T) (by simp [sbpf])
      (i2479 f) (by simp [sbpf, Operand.sx]) (by simp; omega) (by simp; omega) (by uint_omega)
      (by rw [slot_store_ne _ _ _ _ (by omega), hT]) ?_
    xja 2480 2511
    refine .done (Or.inr ⟨by omega, ⟨by simp [sbpf], by simp [sbpf, hfr], by simp [sbpf, hr10],
      by simp [sbpf, hr9], storeLE s (F - 2704) (1 : U64).toNat 8, by simp [sbpf, Operand.sx],
      by simp [hsz], hs.close lo _, ?_⟩, by simp [sbpf], ?_, ?_⟩)
    · rw [slot_store_same _ _ _ (by omega)]; rfl
    · simp [sbpf, htot]
    · simp [sbpf, hsat, htot, h7]

/-! ## pc 2511 to 2529: the fee -/

/-- pc 2511 to 2519: **no fee for the owner or at 0 bps** (jump to 2530
with `r0 = 0`); otherwise on to the cap. -/
theorem fee_zero_branch (room : Room F n) {m : Machine} {bps : Nat}
    (st : At F n v o t total isOwner closeVal fs M 2511 m) (h6 : (m.getReg 6).toNat = bps) :
    Reaches (prog f) 9 m fun m' =>
      m'.getReg 1 = m.getReg 1 ∧ m'.getReg 8 = m.getReg 8 ∧
      (((isOwner % 2 = 1 ∨ bps = 0) ∧ At F n v o t total isOwner closeVal fs M 2530 m' ∧
          m'.getReg 0 = 0) ∨
       (¬ (isOwner % 2 = 1 ∨ bps = 0) ∧ At F n v o t total isOwner closeVal fs M 2520 m' ∧
          (m'.getReg 3).toNat = bps)) := by
  obtain ⟨hpc, hfr, hr10, hr9, s, hmem, hsz, hs, hcl⟩ := st
  obtain ⟨lo, hi, hz⟩ := room
  obtain ⟨B, hB⟩ : ∃ B, m.getReg 6 = B := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, slot s (F - 2688) = W := ⟨_, rfl⟩
  have hown := hs.owner
  rw [hW] at hown
  rw [hB] at h6
  xalus 2511 2512 2513
  xflag 2514 2515 (B = 0) using hB
  refine step_stack_load (gaps f) (s := F - 2688) (pc := 2516) (M := M) (stk := s)
    (by simp [sbpf]) (i2516 f) (by simp [sbpf, hmem]) (by omega) (by omega) (by uint_omega) hW ?_
  xalus 2517 2518
  have hbit : ((W ||| flag (B = 0)) &&& 1).toNat = if isOwner % 2 = 1 ∨ bps = 0 then 1 else 0 := by
    have hB0 : B = 0 ↔ bps = 0 := by rw [← h6, ← UInt64.toNat_inj]; rfl
    rw [UInt64.toNat_and, UInt64.toNat_or, flag_toNat, hown]
    show (_ &&& 1) = _
    have hor : (isOwner ||| (if B = 0 then 1 else 0)) % 2 = 1 ↔ isOwner % 2 = 1 ∨ bps = 0 := by
      rw [Nat.or_mod_two_eq_one, ← hB0]
      by_cases c : B = 0 <;> simp [c]
    rw [Nat.and_one_is_mod]
    by_cases c : isOwner % 2 = 1 ∨ bps = 0
    · rw [ite_eq_left c]; exact hor.mpr c
    · rw [ite_eq_right c]
      have := mt hor.mp c
      omega
  by_cases c : isOwner % 2 = 1 ∨ bps = 0
  · rw [ite_eq_left c] at hbit
    have hbit' : (W ||| flag (B = 0)) &&& 1 ≠ 0 := by
      intro e; rw [e] at hbit; exact absurd hbit (by decide)
    refine Reaches.next_at (pc := 2519) (by simp [sbpf]) (i2519 f)
      (exec_jmp_to (pc := 2519) (t := 2530) (by simp [sbpf]) (by decide +kernel)
        (by simpa [sbpf, Cond.eval, Cond.evalBy, Operand.sx] using hbit')) ?_
    exact .done ⟨by simp [sbpf], by simp [sbpf], Or.inl ⟨c, by at_frame, by simp [sbpf]⟩⟩
  · rw [ite_eq_right c] at hbit
    have hbit' : (W ||| flag (B = 0)) &&& 1 = 0 := UInt64.toNat_inj.mp hbit
    refine Reaches.next_at (pc := 2519) (by simp [sbpf]) (i2519 f)
      (exec_jmp_false (by simpa [sbpf, Cond.eval, Cond.evalBy, Operand.sx] using hbit')) ?_
    exact .done ⟨by simp [sbpf], by simp [sbpf], Or.inr ⟨c, by at_frame,
      by simp [sbpf, hB, h6]⟩⟩

/-- pc 2520 to 2521: **the rate is capped at 200 bps.** -/
theorem fee_cap {m : Machine} {bps : Nat}
    (st : At F n v o t total isOwner closeVal fs M 2520 m) (h3 : (m.getReg 3).toNat = bps) :
    Reaches (prog f) 2 m fun m' =>
      At F n v o t total isOwner closeVal fs M 2522 m' ∧ (m'.getReg 3).toNat = min bps 200 ∧
        m'.getReg 1 = m.getReg 1 ∧ m'.getReg 8 = m.getReg 8 := by
  obtain ⟨hpc, hfr, hr10, hr9, s, hmem, hsz, hs, hcl⟩ := st
  refine step_select (v := if m.getReg 3 < 200 then m.getReg 3 else 200) (pc := 2520) hpc
    (i2520 f) (i2521 f) (by decide)
    (by by_cases h : m.getReg 3 < 200 <;> simp [sbpf, Operand.sx, Cond.eval, Cond.evalBy, h]) ?_
  refine .done ⟨by at_frame, ?_, by simp [sbpf], by simp [sbpf]⟩
  simp only [sbpf]
  split <;> rename_i h <;> rw [UInt64.lt_iff_toNat_lt] at h <;>
    simp only [UInt64.reduceToNat] at * <;> omega

/-- pc 2522 to 2529: **fee = basis × bps / 10000**, exact (no wrap-around
in the 128-bit product, none in the 64-bit result). -/
theorem fee_muldiv (room : Room F n) (depth : fs.length + 2 < maxCallDepth) {m : Machine}
    {basis bps : Nat} (st : At F n v o t total isOwner closeVal fs M 2522 m)
    (h1 : (m.getReg 1).toNat = basis) (h3 : (m.getReg 3).toNat = bps) (cap : bps ≤ 200) :
    Reaches (prog f) 212 m fun m' =>
      At F n v o t total isOwner closeVal fs M 2530 m' ∧
        (m'.getReg 0).toNat = basis * bps / 10000 ∧ m'.getReg 8 = m.getReg 8 := by
  obtain ⟨hpc, hfr, hr10, hr9, s, hmem, hsz, hs, hcl⟩ := st
  obtain ⟨lo, hi, hz⟩ := room
  have hb64 : basis < 2 ^ 64 := by rw [← h1]; exact UInt64.toNat_lt _
  have hprod : basis * bps ≤ basis * 200 := Nat.mul_le_mul_left _ cap
  -- the multiply call
  refine Reaches.bind (a := 3) (b := 209) (cut := fun m' =>
      Called 4251 F ⟨m.getReg 6, m.getReg 7, m.getReg 8, m.getReg 9, m.getReg 10, 2524⟩ fs M s m' ∧
      (m'.getReg 1).toNat = basis ∧ m'.getReg 2 = 0 ∧ (m'.getReg 3).toNat = bps ∧
      m'.getReg 4 = 0) ?_ ?_ (by decide)
  · xalus 2522 2523
    refine Reaches.next_at (pc := 2524) (by simp [sbpf, hpc]) (i2524 f)
      (exec_call_to (pc := 2524) (t := 4251) (version f) (by simp [sbpf, hpc]) (by decide)
        (text_size f (by decide)) (by simp only [sbpf, hfr]; omega)) ?_
    exact .done ⟨⟨by simp [sbpf], by simp [sbpf, hfr], by uint_omega, by simp [sbpf, hmem]⟩,
      by simp [sbpf, h1], by simp [sbpf], by simp [sbpf, h3], by simp [sbpf]⟩
  rintro m1 ⟨c1, a1, a2, a3, a4⟩
  refine (mul_spec f c1 (by omega) (by omega)).bind (b := 166) ?_ (by decide)
  rintro m2 ⟨⟨p2, f2, q6, q7, q8, q9, q10, s2, hm2, hb2⟩, hprod2⟩
  simp only at p2 q6 q7 q8 q9 q10
  rw [a1, a2, a3, a4] at hprod2
  simp only [UInt64.reduceToNat, Nat.mul_zero, Nat.add_zero] at hprod2
  rw [Nat.mod_eq_of_lt (by omega)] at hprod2
  have hsz2 := hb2.1
  -- the divide call
  refine Reaches.bind (a := 5) (b := 161) (cut := fun m' =>
      Called 4326 F ⟨m2.getReg 6, m2.getReg 7, m2.getReg 8, m2.getReg 9, m2.getReg 10, 2529⟩ fs M s2 m' ∧
      m'.getReg 1 = m2.getReg 0 ∧ m'.getReg 2 = m2.getReg 1 ∧ m'.getReg 3 = 10000 ∧
      m'.getReg 4 = 0) ?_ ?_ (by decide)
  · have hpc := p2
    have hr10' : (m2.getReg 10).toNat = 0x200000000 + F := by rw [q10]; exact hr10
    xalus 2525 2526 2527 2528
    refine Reaches.next_at (pc := 2529) (by simp [sbpf, hpc]) (i2529 f)
      (exec_call_to (pc := 2529) (t := 4326) (version f) (by simp [sbpf, hpc]) (by decide)
        (text_size f (by decide)) (by simp only [sbpf, f2]; omega)) ?_
    exact .done ⟨⟨by simp [sbpf], by simp [sbpf, f2], by uint_omega, by simp [sbpf, hm2]⟩,
      by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf]⟩
  rintro m3 ⟨c3, b1, b2, b3, b4⟩
  refine (div_spec f c3 (by rw [b3]; decide) (by rw [b3]; decide) b4 depth (by omega)
    (by omega)).bind (b := 0) ?_ (by decide)
  rintro m4 ⟨⟨p4, f4, w6, w7, w8, w9, w10, s4, hm4, hb4⟩, hq⟩
  simp only at p4 w6 w7 w8 w9 w10
  rw [b1, b2, b3, hprod2] at hq
  simp only [UInt64.reduceToNat] at hq
  have below := hb2.trans hb4
  refine .done ⟨⟨p4, f4, by rw [w10, q10]; exact hr10, by rw [w9, q9]; exact hr9, s4, hm4,
    by rw [below.1, hsz], hs.below lo below, by rw [below.slot (by omega)]; exact hcl⟩, ?_,
    by rw [w8, q8]⟩
  omega

/-- **pc 2511 to 2529, all cases: `r0` is the fee.** -/
theorem fee_spec (room : Room F n) (depth : fs.length + 2 < maxCallDepth) {m : Machine}
    {basis bps : Nat} (st : At F n v o t total isOwner closeVal fs M 2511 m)
    (h1 : (m.getReg 1).toNat = basis) (h6 : (m.getReg 6).toNat = bps) :
    Reaches (prog f) 223 m fun m' => At F n v o t total isOwner closeVal fs M 2530 m' ∧
      (m'.getReg 0).toNat = feeOf isOwner bps basis ∧ m'.getReg 8 = m.getReg 8 := by
  refine (fee_zero_branch f room st h6).bind (b := 214) ?_ (by decide)
  rintro m1 ⟨e1, e8, ⟨c, s1, e0⟩ | ⟨c, s1, e3⟩⟩
  · exact .done ⟨s1, by rw [e0]; simp [feeOf, effectiveBps, c], e8⟩
  · refine (fee_cap f s1 e3).bind (b := 212) ?_ (by decide)
    rintro m2 ⟨s2, g3, g1, g8⟩
    refine (fee_muldiv f room depth s2 (by rw [g1, e1]) g3 (by omega)).bind (b := 0) ?_
      (by decide)
    rintro m3 ⟨s3, k0, k8⟩
    exact .done ⟨s3, by rw [k0, h1]; simp [feeOf, effectiveBps, c], by rw [k8, g8, e8]⟩

/-! ## pc 2530 to 2710: the lamport moves -/

/-- The account records the block touches are whole windows of the image. -/
structure Rec (M : Memory) (b : ByteArray) (r : Nat) : Prop where
  win : Win M b r 88
  fit : r + 88 ≤ b.size
  small : b.size < 2 ^ 32

theorem Rec.put {M : Memory} {b : ByteArray} {r p : Nat} (h : Rec M b r) (hp : Rec M b p)
    (x : Nat) : Rec (put M (p + 72) x 8) (storeLE b (p + 72) x 8) r :=
  ⟨h.win.put (hp.win.sub (by omega) (by omega) (by decide)) (by decide)
      (by have := hp.fit; omega) x,
    by simp only [storeLE_size]; exact h.fit, by simp only [storeLE_size]; exact h.small⟩

/-- Lamports of the record at `r`. -/
abbrev lam (b : ByteArray) (r : Nat) : Nat := u64At b (r + 72)

/-- On the way to the error return with `ProgramError` index `code`. -/
structure Err (fs : List Frame) (code : Nat) (m : Machine) : Prop where
  pc : m.pc = 3487
  frames : m.frames = fs
  r7 : (m.getReg 7).toNat = code

theorem byte_toNat (b : ByteArray) (r : Nat) :
    (UInt64.ofNat (loadLE b r 1)).toNat = byteAt b r := by
  have := loadLE_lt b r 1
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem u64_toNat (b : ByteArray) (r : Nat) : (UInt64.ofNat (loadLE b r 8)).toNat = u64At b r := by
  have := loadLE_lt b r 8
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- pc 2530 to 2548: the vault keeps `total - pay`. -/
theorem move_vault (room : Room F n) {m : Machine} {b : ByteArray} {pay : Nat}
    (st : At F n v o t total isOwner closeVal fs M 2530 m) (rv : Rec M b v)
    (h8 : (m.getReg 8).toNat = pay) :
    Reaches (prog f) 19 m fun m' =>
      (15 < byteAt b v ∧ Err fs 11 m') ∨
      (byteAt b v ≤ 15 ∧
        At F n v o t total isOwner closeVal fs (put M (v + 72) (total - pay) 8) 2549 m' ∧
        m'.getReg 0 = m.getReg 0 ∧ m'.getReg 8 = m.getReg 8 ∧ m'.getReg 1 = 1 ∧
        m'.getReg 7 = 11) := by
  obtain ⟨hpc, hfr, hr10, hr9, s, hmem, hsz, hs, hcl⟩ := st
  obtain ⟨lo, hi, hz⟩ := room
  obtain ⟨win, fit, small⟩ := rv
  obtain ⟨V, hV⟩ : ∃ V, slot s (F - 2720) = V := ⟨_, rfl⟩
  have hva := hs.vault
  rw [hV] at hva
  obtain ⟨T, hT⟩ : ∃ T, slot s (F - 2712) = T := ⟨_, rfl⟩
  have htot := hs.total
  rw [hT] at htot
  obtain ⟨P, hP⟩ : ∃ P, m.getReg 8 = P := ⟨_, rfl⟩
  rw [hP] at h8
  have hbyte := byte_toNat b v
  have wbyte : Win M b v 1 := win.sub (by omega) (by omega) (by decide)
  xalus 2530 2531
  refine step_stack_load (gaps f) (s := F - 2720) (pc := 2532) (M := M) (stk := s)
    (by simp [sbpf, hpc]) (i2532 f) (by simp [sbpf, hmem]) (by omega) (by omega) (by uint_omega) hV ?_
  refine step_win_load (pc := 2533) (M := M) (b := b) (stk := s) (o := v) (by simp [sbpf, hpc])
    (i2533 f) (by simp [sbpf, hmem]) wbyte (by omega) (by uint_omega) ?_
  simp only [MemSz.bytes]
  generalize hX : UInt64.ofNat (loadLE b v 1) = X at *
  by_cases c : 15 < byteAt b v
  · xjt 2534 3487
    exact .done (Or.inl ⟨c, by simp [sbpf], by simp [sbpf, hfr], by simp [sbpf]⟩)
  · xjf 2534
    refine step_stack_load (gaps f) (s := F - 2720) (pc := 2535) (M := M) (stk := s)
      (by simp [sbpf, hpc]) (i2535 f) (by simp [sbpf, hmem]) (by omega) (by omega) (by uint_omega) hV ?_
    refine step_win_store (pc := 2536) (M := M) (b := b) (stk := s) (o := v) (by simp [sbpf, hpc])
      (i2536 f) (by simp [sbpf, hmem]) wbyte (by omega) (by uint_omega) ?_
    simp only [MemSz.bytes, sbpf, Operand.sx, ne_eq, Fin.reduceEq, not_false_eq_true]
    rw [hbyte, put_byte_same wbyte]
    refine step_stack_load (gaps f) (s := F - 2712) (pc := 2537) (M := M) (stk := s)
      (by simp [sbpf, hpc]) (i2537 f) (by simp [sbpf]) (by omega) (by omega) (by uint_omega) hT ?_
    xalus 2538 2539 2540 2541
    xflag 2542 2543 (T < T - P) using hP
    xalu 2544
    xsat 2545 2546 T P using hP
    refine step_stack_load (gaps f) (s := F - 2720) (pc := 2547) (M := M) (stk := s)
      (by simp [sbpf]) (i2547 f) (by simp [sbpf]) (by omega) (by omega) (by uint_omega) hV ?_
    refine step_win_store (pc := 2548) (M := M) (b := b) (stk := s) (o := v + 72) (by simp [sbpf])
      (i2548 f) (by simp [sbpf]) (win.sub (by omega) (by simp [MemSz.bytes]) (by decide)) (by omega)
      (by uint_omega) ?_
    have hval : (satSub T P).toNat = total - pay := by rw [satSub_toNat, htot, h8]
    refine .done (Or.inr ⟨by omega, ⟨by simp [sbpf], by simp [sbpf, hfr], by simp [sbpf, hr10],
      by simp [sbpf, hr9], s, ?_, hsz, hs, hcl⟩, by simp [sbpf], by simp [sbpf], by simp [sbpf],
      by simp [sbpf]⟩)
    simp [sbpf, Operand.sx, MemSz.bytes, hval]

theorem and_127 {x : U64} (h : x.toNat ≤ 15) : (x &&& 127).toNat = x.toNat := by
  rw [UInt64.toNat_and]
  show x.toNat &&& (2 ^ 7 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

/-- pc 2549 to 2565 and 2688 to 2692: the owner destination gets `pay - fee`. -/
theorem move_owner (room : Room F n) {m : Machine} {b : ByteArray} {pay fee : Nat}
    (st : At F n v o t total isOwner closeVal fs M 2549 m) (ro : Rec M b o)
    (h8 : (m.getReg 8).toNat = pay) (h0 : (m.getReg 0).toNat = fee) (h1 : m.getReg 1 = 1)
    (h7 : m.getReg 7 = 11) :
    Reaches (prog f) 20 m fun m' =>
      (¬ (byteAt b o ≤ 15 ∧ lam b o + (pay - fee) < 2 ^ 64) ∧ ∃ code, (code = 11 ∨ code = 23) ∧
        Err fs code m') ∨
      ((byteAt b o ≤ 15 ∧ lam b o + (pay - fee) < 2 ^ 64) ∧
        At F n v o t total isOwner closeVal fs (put M (o + 72) (lam b o + (pay - fee)) 8) 2693 m' ∧
        m'.getReg 0 = m.getReg 0 ∧ m'.getReg 7 = 11) := by
  obtain ⟨hpc, hfr, hr10, hr9, s, hmem, hsz, hs, hcl⟩ := st
  obtain ⟨lo, hi, hz⟩ := room
  obtain ⟨win, fit, small⟩ := ro
  obtain ⟨P, hP⟩ : ∃ P, m.getReg 8 = P := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, m.getReg 0 = Q := ⟨_, rfl⟩
  rw [hP] at h8
  rw [hQ] at h0
  have hbyte := byte_toNat b o
  have hlam := u64_toNat b (o + 72)
  have wbyte : Win M b o 1 := win.sub (by omega) (by omega) (by decide)
  have wlam : Win M b (o + 72) 8 := win.sub (by omega) (by omega) (by decide)
  have hlt := loadLE_lt b (o + 72) 8
  have hpq := satSub_toNat P Q
  xalus 2549 2550 2551
  refine step_select (v := flag (P < P - Q)) (pc := 2552) (by simp [sbpf, hpc]) (i2552 f) (i2553 f)
    (by decide) (by simp [sbpf, Operand.sx, Cond.eval, Cond.evalBy, flag, hP, hQ]) ?_
  xalu 2554
  refine step_select (v := satSub P Q) (pc := 2555) (by simp [sbpf]) (i2555 f) (i2556 f)
    (by decide) (by
      by_cases h : P < P - Q <;>
        simp [sbpf, Operand.sx, Cond.eval, Cond.evalBy, flag, satSub, hP, hQ, h]) ?_
  generalize satSub P Q = A at *
  refine step_win_load (pc := 2557) (M := M) (b := b) (stk := s) (o := o + 72) (by simp [sbpf])
    (i2557 f) (by simp [sbpf, hmem]) wlam (by omega) (by uint_omega) ?_
  simp only [MemSz.bytes]
  generalize hL : UInt64.ofNat (loadLE b (o + 72) 8) = L at *
  xalus 2558 2559 2560
  refine step_select (v := flag (L + A < L)) (pc := 2561) (by simp [sbpf]) (i2561 f) (i2562 f)
    (by decide) (by simp [sbpf, Operand.sx, Cond.eval, Cond.evalBy, flag, h1]) ?_
  have hadd : (L + A < L) ↔ ¬ lam b o + (pay - fee) < 2 ^ 64 := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, hlam, hpq, h8, h0]
    have := P.toNat_lt
    simp only [lam] at *
    omega
  by_cases c : L + A < L
  · refine Reaches.next_at (pc := 2563) (by simp [sbpf]) (i2563 f)
      (exec_jmp_false (by simp [sbpf, Cond.eval, Cond.evalBy, Operand.sx, flag, c])) ?_
    xalu 2564
    xja 2565 3487
    exact .done (Or.inl ⟨fun h => hadd.mp c h.2, 23, Or.inr rfl, by simp [sbpf], by simp [sbpf, hfr],
      by simp [sbpf]⟩)
  have c' : lam b o + (pay - fee) < 2 ^ 64 := by
    refine Nat.lt_of_not_le fun h => c (hadd.mpr (by omega))
  refine Reaches.next_at (pc := 2563) (by simp [sbpf]) (i2563 f)
    (exec_jmp_to (pc := 2563) (t := 2688) (by simp [sbpf]) (by decide +kernel)
      (by simp [sbpf, Cond.eval, Cond.evalBy, Operand.sx, flag, c])) ?_
  have hsum : (L + A).toNat = lam b o + (pay - fee) := by
    rw [UInt64.toNat_add, hlam, hpq, h8, h0, Nat.mod_eq_of_lt c']
  refine step_win_load (pc := 2688) (M := M) (b := b) (stk := s) (o := o) (by simp [sbpf])
    (i2688 f) (by simp [sbpf, hmem]) wbyte (by omega) (by uint_omega) ?_
  simp only [MemSz.bytes]
  generalize hX : UInt64.ofNat (loadLE b o 1) = X at *
  by_cases g : byteAt b o ≤ 15
  · xjf 2689
    refine step_win_store (pc := 2690) (M := M) (b := b) (stk := s) (o := o + 72) (by simp [sbpf])
      (i2690 f) (by simp [sbpf, hmem]) wlam (by omega) (by uint_omega) ?_
    simp only [MemSz.bytes, sbpf, Operand.sx, ne_eq, Fin.reduceEq, not_false_eq_true]
    rw [hsum]
    xalu 2691
    refine step_win_store (pc := 2692) (M := put M (o + 72) (lam b o + (pay - fee)) 8)
      (b := storeLE b (o + 72) (lam b o + (pay - fee)) 8) (stk := s) (o := o) (by simp [sbpf])
      (i2692 f) (by simp [sbpf])
      (wbyte.put wlam (by decide) (by omega) _) (by omega) (by uint_omega) ?_
    simp only [MemSz.bytes, sbpf, Operand.sx]
    have hsame : (X &&& 127).toNat = loadLE (storeLE b (o + 72) (lam b o + (pay - fee)) 8) o 1 := by
      rw [and_127 (by rw [hbyte]; exact g), hbyte, loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega)]
    rw [hsame, put_byte_same (wbyte.put wlam (by decide) (by omega) _)]
    exact .done (Or.inr ⟨⟨g, c'⟩, ⟨by simp [sbpf], by simp [sbpf, hfr], by simp [sbpf, hr10],
      by simp [sbpf, hr9], s, by simp [sbpf], hsz, hs, hcl⟩, by simp [sbpf], by simp [sbpf, h7]⟩)
  · xjt 2689 3486
    xalu 3486
    exact .done (Or.inl ⟨fun h => g h.1, 11, Or.inl rfl, by simp [sbpf], by simp [sbpf, hfr],
      by simp [sbpf, h7]⟩)

/-- pc 2693 to 2710: the treasury gets the fee; with no fee nothing is written. -/
theorem move_treasury (room : Room F n) {m : Machine} {b : ByteArray} {fee : Nat}
    (st : At F n v o t total isOwner closeVal fs M 2693 m) (rt : Rec M b t)
    (h0 : (m.getReg 0).toNat = fee) (h7 : m.getReg 7 = 11) :
    Reaches (prog f) 18 m fun m' =>
      (fee ≠ 0 ∧ ¬ (byteAt b t ≤ 15 ∧ lam b t + fee < 2 ^ 64) ∧ ∃ code, (code = 11 ∨ code = 23) ∧
        Err fs code m') ∨
      ((fee ≠ 0 → byteAt b t ≤ 15 ∧ lam b t + fee < 2 ^ 64) ∧
        At F n v o t total isOwner closeVal fs
          (if fee = 0 then M else put M (t + 72) (lam b t + fee) 8) 2711 m') := by
  obtain ⟨hpc, hfr, hr10, hr9, s, hmem, hsz, hs, hcl⟩ := st
  obtain ⟨lo, hi, hz⟩ := room
  obtain ⟨win, fit, small⟩ := rt
  by_cases z : fee = 0
  · rw [ite_eq_left z]
    xjt 2693 2711
    exact .done (Or.inr ⟨fun h => absurd z h, by at_frame⟩)
  rw [ite_eq_right z]
  obtain ⟨Q, hQ⟩ : ∃ Q, m.getReg 0 = Q := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, slot s (F - 2672) = V := ⟨_, rfl⟩
  have hva := hs.treasury
  rw [hV] at hva
  xjf 2693
  rw [hQ] at h0
  have hbyte := byte_toNat b t
  have hlam := u64_toNat b (t + 72)
  have wbyte : Win M b t 1 := win.sub (by omega) (by omega) (by decide)
  have wlam : Win M b (t + 72) 8 := win.sub (by omega) (by omega) (by decide)
  have hlt := loadLE_lt b (t + 72) 8
  refine step_stack_load (gaps f) (s := F - 2672) (pc := 2694) (M := M) (stk := s)
    (by simp [sbpf, hpc]) (i2694 f) (by simp [sbpf, hmem]) (by omega) (by omega) (by uint_omega) hV ?_
  refine step_win_load (pc := 2695) (M := M) (b := b) (stk := s) (o := t + 72) (by simp [sbpf, hpc])
    (i2695 f) (by simp [sbpf, hmem]) wlam (by omega) (by uint_omega) ?_
  simp only [MemSz.bytes]
  generalize hL : UInt64.ofNat (loadLE b (t + 72) 8) = L at *
  xalus 2696 2697 2698 2699
  refine step_select (v := flag (L + Q < L)) (pc := 2700) (by simp [sbpf, hpc]) (i2700 f) (i2701 f)
    (by decide) (by simp [sbpf, Operand.sx, Cond.eval, Cond.evalBy, flag, hQ]) ?_
  xalu 2702
  have hadd : (L + Q < L) ↔ ¬ lam b t + fee < 2 ^ 64 := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, hlam, h0]
    have := Q.toNat_lt
    simp only [lam] at *
    omega
  by_cases c : L + Q < L
  · refine Reaches.next_at (pc := 2703) (by simp [sbpf]) (i2703 f)
      (exec_jmp_to (pc := 2703) (t := 2564) (by simp [sbpf]) (by decide +kernel)
        (by simp [sbpf, Cond.eval, Cond.evalBy, Operand.sx, flag, c])) ?_
    xalu 2564
    xja 2565 3487
    exact .done (Or.inl ⟨z, fun h => hadd.mp c h.2, 23, Or.inr rfl, by simp [sbpf],
      by simp [sbpf, hfr], by simp [sbpf]⟩)
  have c' : lam b t + fee < 2 ^ 64 := by
    refine Nat.lt_of_not_le fun h => c (hadd.mpr (by omega))
  refine Reaches.next_at (pc := 2703) (by simp [sbpf]) (i2703 f)
    (exec_jmp_false (by simp [sbpf, Cond.eval, Cond.evalBy, Operand.sx, flag, c])) ?_
  have hsum : (L + Q).toNat = lam b t + fee := by
    rw [UInt64.toNat_add, hlam, h0, Nat.mod_eq_of_lt c']
  refine step_stack_load (gaps f) (s := F - 2672) (pc := 2704) (M := M) (stk := s)
    (by simp [sbpf]) (i2704 f) (by simp [sbpf, hmem]) (by omega) (by omega) (by uint_omega) hV ?_
  refine step_win_load (pc := 2705) (M := M) (b := b) (stk := s) (o := t) (by simp [sbpf])
    (i2705 f) (by simp [sbpf, hmem]) wbyte (by omega) (by uint_omega) ?_
  simp only [MemSz.bytes]
  generalize hX : UInt64.ofNat (loadLE b t 1) = X at *
  by_cases g : byteAt b t ≤ 15
  · xjf 2706
    refine step_stack_load (gaps f) (s := F - 2672) (pc := 2707) (M := M) (stk := s)
      (by simp [sbpf]) (i2707 f) (by simp [sbpf, hmem]) (by omega) (by omega) (by uint_omega) hV ?_
    refine step_win_store (pc := 2708) (M := M) (b := b) (stk := s) (o := t + 72) (by simp [sbpf])
      (i2708 f) (by simp [sbpf, hmem]) wlam (by omega) (by uint_omega) ?_
    simp only [MemSz.bytes, sbpf, Operand.sx, ne_eq, Fin.reduceEq, not_false_eq_true]
    rw [hQ, hsum]
    xalu 2709
    refine step_win_store (pc := 2710) (M := put M (t + 72) (lam b t + fee) 8)
      (b := storeLE b (t + 72) (lam b t + fee) 8) (stk := s) (o := t) (by simp [sbpf])
      (i2710 f) (by simp [sbpf])
      (wbyte.put wlam (by decide) (by omega) _) (by omega) (by uint_omega) ?_
    simp only [MemSz.bytes, sbpf, Operand.sx]
    have hsame : (X &&& 127).toNat = loadLE (storeLE b (t + 72) (lam b t + fee) 8) t 1 := by
      rw [and_127 (by rw [hbyte]; exact g), hbyte, loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega)]
    rw [hsame, put_byte_same (wbyte.put wlam (by decide) (by omega) _)]
    exact .done (Or.inr ⟨fun _ => ⟨g, c'⟩, ⟨by simp [sbpf], by simp [sbpf, hfr],
      by simp [sbpf, hr10], by simp [sbpf, hr9], s, by simp [sbpf], hsz, hs, hcl⟩⟩)
  · xjt 2706 3486
    xalu 3486
    exact .done (Or.inl ⟨z, fun h => g h.1, 11, Or.inl rfl, by simp [sbpf], by simp [sbpf, hfr],
      by simp [sbpf, h7]⟩)

end

/-! ## The resulting account image -/

/-- The image after the three lamport writes, in program order. Each balance
is read from the image the previous write left, as the program does. -/
def settledImg (b : ByteArray) (v o t pay fee : Nat) : ByteArray :=
  let b1 := storeLE b (v + 72) (lam b v - pay) 8
  let b2 := storeLE b1 (o + 72) (lam b1 o + (pay - fee)) 8
  if fee = 0 then b2 else storeLE b2 (t + 72) (lam b2 t + fee) 8

/-- The same three writes on the VM's memory. -/
def settledMem (M : Memory) (b : ByteArray) (v o t pay fee : Nat) : Memory :=
  let b1 := storeLE b (v + 72) (lam b v - pay) 8
  let b2 := storeLE b1 (o + 72) (lam b1 o + (pay - fee)) 8
  let M2 := put (put M (v + 72) (lam b v - pay) 8) (o + 72) (lam b1 o + (pay - fee)) 8
  if fee = 0 then M2 else put M2 (t + 72) (lam b2 t + fee) 8

/-- The checks the program makes while it pays: no record is borrowed and
no credit overflows. -/
def Payable (b : ByteArray) (v o t pay fee : Nat) : Prop :=
  let b1 := storeLE b (v + 72) (lam b v - pay) 8
  let b2 := storeLE b1 (o + 72) (lam b1 o + (pay - fee)) 8
  byteAt b v ≤ 15 ∧ (byteAt b1 o ≤ 15 ∧ lam b1 o + (pay - fee) < 2 ^ 64) ∧
    (fee ≠ 0 → byteAt b2 t ≤ 15 ∧ lam b2 t + fee < 2 ^ 64)

/-- `settledMem` is backed by `settledImg`, so reads of the final memory are
reads of that image. -/
theorem settled_rec {M : Memory} {b : ByteArray} {v o t r : Nat} (rv : Rec M b v) (ro : Rec M b o)
    (rt : Rec M b t) (rr : Rec M b r) (pay fee : Nat) :
    Rec (settledMem M b v o t pay fee) (settledImg b v o t pay fee) r := by
  simp only [settledMem, settledImg]
  split
  · exact (rr.put rv _).put (ro.put rv _) _
  · exact ((rr.put rv _).put (ro.put rv _) _).put ((rt.put rv _).put (ro.put rv _) _) _

/-! ## Conservation -/

/-- Two records do not overlap. -/
def Apart (r s : Nat) : Prop := r + 88 ≤ s ∨ s + 88 ≤ r

/-- Lamports held by the records in `L`. -/
def lamSum (b : ByteArray) (L : List Nat) : Nat := (L.map (lam b)).sum

theorem lam_store_ne {b : ByteArray} {r s : Nat} (h : Apart r s) (x : Nat) :
    lam (storeLE b (r + 72) x 8) s = lam b s := by
  unfold Apart at h
  exact loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega)

theorem lam_store_same {b : ByteArray} {r x : Nat} (h : r + 88 ≤ b.size) (hx : x < 2 ^ 64) :
    lam (storeLE b (r + 72) x 8) r = x :=
  loadLE_storeLE_self _ _ _ _ (by omega) (by omega)

theorem byte_store (b : ByteArray) {r s : Nat} (h : r = s ∨ Apart r s) (x : Nat) :
    byteAt (storeLE b (r + 72) x 8) s = byteAt b s := by
  unfold Apart at h
  exact loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega)

theorem lamSum_congr {b c : ByteArray} {L : List Nat} (h : ∀ s ∈ L, lam c s = lam b s) :
    lamSum c L = lamSum b L := by
  simp only [lamSum]; rw [List.map_congr_left h]

/-- One store moves the total by the change of that one balance. -/
theorem lamSum_store {b : ByteArray} {L : List Nat} {r x : Nat} (sep : L.Pairwise Apart) (hr : r ∈ L)
    (fit : r + 88 ≤ b.size) (hx : x < 2 ^ 64) :
    lamSum (storeLE b (r + 72) x 8) L + lam b r = lamSum b L + x := by
  induction L with
  | nil => cases hr
  | cons a L ih =>
    rw [List.pairwise_cons] at sep
    have cons : ∀ c, lamSum c (a :: L) = lam c a + lamSum c L := fun c => by simp [lamSum]
    rw [cons, cons]
    rcases List.mem_cons.mp hr with e | e
    · subst e
      rw [lam_store_same fit hx, lamSum_congr fun s hs => lam_store_ne (sep.1 s hs) x]
      omega
    · have h : Apart r a := (sep.1 r e).symm
      have := ih sep.2 e
      rw [lam_store_ne h]; omega

/-- **Conservation.** Over any set of non-overlapping records containing
the vault, the owner destination and the treasury, the lamport total is
the same before and after. The three need not be different accounts. -/
theorem settled_conserves {b : ByteArray} {L : List Nat} {v o t pay fee : Nat}
    (sep : L.Pairwise Apart) (hv : v ∈ L) (ho : o ∈ L) (ht : t ∈ L) (fit : ∀ r ∈ L, r + 88 ≤ b.size)
    (hp : pay ≤ lam b v) (hf : fee ≤ pay) (ok : Payable b v o t pay fee) :
    lamSum (settledImg b v o t pay fee) L = lamSum b L := by
  obtain ⟨_, ⟨_, c1⟩, c2⟩ := ok
  have hlt : lam b v < 2 ^ 64 := loadLE_lt b (v + 72) 8
  have s1 := lamSum_store (b := b) (x := lam b v - pay) sep hv (fit v hv) (by omega)
  have fo := fit o ho
  have ft := fit t ht
  have z1 : (storeLE b (v + 72) (lam b v - pay) 8).size = b.size := storeLE_size _ _ _ _
  simp only [settledImg]
  generalize storeLE b (v + 72) (lam b v - pay) 8 = b1 at *
  have s2 := lamSum_store (b := b1) (x := lam b1 o + (pay - fee)) sep ho (by omega) c1
  have z2 : (storeLE b1 (o + 72) (lam b1 o + (pay - fee)) 8).size = b1.size := storeLE_size _ _ _ _
  generalize storeLE b1 (o + 72) (lam b1 o + (pay - fee)) 8 = b2 at *
  by_cases z : fee = 0
  · rw [ite_eq_left z]; omega
  · rw [ite_eq_right z]
    have s3 := lamSum_store (b := b2) (x := lam b2 t + fee) sep ht (by omega) (c2 z).2
    omega

/-- **Nothing else changes.** Any byte range that avoids the three lamport
fields reads the same before and after. -/
theorem settled_frame {b : ByteArray} {v o t pay fee j k : Nat}
    (hv : j + k ≤ v + 72 ∨ v + 80 ≤ j) (ho : j + k ≤ o + 72 ∨ o + 80 ≤ j)
    (ht : j + k ≤ t + 72 ∨ t + 80 ≤ j) :
    loadLE (settledImg b v o t pay fee) j k = loadLE b j k := by
  simp only [settledImg]
  split
  · rw [loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega), loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega)]
  · rw [loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega), loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega),
      loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega)]

/-- **The three balances**, when the accounts are different. -/
theorem settled_balances {b : ByteArray} {v o t pay fee : Nat} (hvo : Apart v o) (hvt : Apart v t)
    (hot : Apart o t) (fv : v + 88 ≤ b.size) (fo : o + 88 ≤ b.size) (ft : t + 88 ≤ b.size)
    (ok : Payable b v o t pay fee) :
    lam (settledImg b v o t pay fee) v = lam b v - pay ∧
    lam (settledImg b v o t pay fee) o = lam b o + (pay - fee) ∧
    lam (settledImg b v o t pay fee) t = lam b t + fee := by
  obtain ⟨_, ⟨_, c1⟩, c2⟩ := ok
  have hlt : lam b v < 2 ^ 64 := loadLE_lt b (v + 72) 8
  have e1 := lam_store_same (b := b) (r := v) (x := lam b v - pay) fv (by omega)
  have e2 := lam_store_ne (b := b) hvo (lam b v - pay)
  have e3 := lam_store_ne (b := b) hvt (lam b v - pay)
  have z1 : (storeLE b (v + 72) (lam b v - pay) 8).size = b.size := storeLE_size _ _ _ _
  simp only [settledImg]
  generalize storeLE b (v + 72) (lam b v - pay) 8 = b1 at *
  have g1 := lam_store_same (b := b1) (r := o) (x := lam b1 o + (pay - fee)) (by omega) c1
  have g2 := lam_store_ne (b := b1) (Or.symm hvo : Apart o v) (lam b1 o + (pay - fee))
  have g3 := lam_store_ne (b := b1) hot (lam b1 o + (pay - fee))
  have z2 : (storeLE b1 (o + 72) (lam b1 o + (pay - fee)) 8).size = b1.size := storeLE_size _ _ _ _
  generalize storeLE b1 (o + 72) (lam b1 o + (pay - fee)) 8 = b2 at *
  by_cases z : fee = 0
  · rw [ite_eq_left z]; omega
  · rw [ite_eq_right z]
    have k1 := lam_store_same (b := b2) (r := t) (x := lam b2 t + fee) (by omega) (c2 z).2
    have k2 := lam_store_ne (b := b2) (Or.symm hvt : Apart t v) (lam b2 t + fee)
    have k3 := lam_store_ne (b := b2) (Or.symm hot : Apart t o) (lam b2 t + fee)
    omega

/-- For different accounts the checks read the original balances. -/
theorem payable_of_distinct {b : ByteArray} {v o t pay fee : Nat} (hvo : Apart v o)
    (hvt : Apart v t) (hot : Apart o t) (bv : byteAt b v ≤ 15) (bo : byteAt b o ≤ 15)
    (bt : byteAt b t ≤ 15) (co : lam b o + (pay - fee) < 2 ^ 64) (ct : lam b t + fee < 2 ^ 64) :
    Payable b v o t pay fee := by
  refine ⟨bv, ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩
  · rw [byte_store _ (Or.inr hvo)]; exact bo
  · rw [lam_store_ne hvo]; exact co
  · rw [byte_store _ (Or.inr hot), byte_store _ (Or.inr hvt)]; exact bt
  · rw [lam_store_ne hot, lam_store_ne hvt]; exact ct

/-! ## The whole block -/

section
variable (f : FeatureSet) {F n v o t isOwner closeVal : Nat} {fs : List Frame} {M : Memory}
  {b : ByteArray}

/-- pc 2530 to 2710: the three writes, or an error return. -/
theorem pay_spec (room : Room F n) {m : Machine} {pay fee : Nat}
    (st : At F n v o t (lam b v) isOwner closeVal fs M 2530 m)
    (rv : Rec M b v) (ro : Rec M b o) (rt : Rec M b t)
    (h8 : (m.getReg 8).toNat = pay) (h0 : (m.getReg 0).toNat = fee) :
    Reaches (prog f) 57 m fun m' =>
      (Payable b v o t pay fee ∧
        At F n v o t (lam b v) isOwner closeVal fs (settledMem M b v o t pay fee) 2711 m') ∨
      (¬ Payable b v o t pay fee ∧ ∃ code, (code = 11 ∨ code = 23) ∧ Err fs code m') := by
  refine (move_vault f room st rv h8).bind (b := 38) ?_ (by decide)
  rintro m1 (⟨c, e⟩ | ⟨c, s1, e0, e8, e1, e7⟩)
  · exact .done (Or.inr ⟨fun h => by have := h.1; omega, 11, Or.inl rfl, e⟩)
  refine (move_owner f (pay := pay) (fee := fee) room s1 (ro.put rv _) (by rw [e8]; exact h8) (by rw [e0]; exact h0) e1
    e7).bind (b := 18) ?_ (by decide)
  rintro m2 (⟨c2, e⟩ | ⟨c2, s2, g0, g7⟩)
  · exact .done (Or.inr ⟨fun h => c2 h.2.1, e⟩)
  refine (move_treasury f (fee := fee) room s2 ((rt.put rv _).put (ro.put rv _) _) (by rw [g0, e0]; exact h0)
    g7).bind (b := 0) ?_ (by decide)
  rintro m3 (⟨z, c3, e⟩ | ⟨c3, s3⟩)
  · exact .done (Or.inr ⟨fun h => c3 (h.2.2 z), e⟩)
  · exact .done (Or.inl ⟨⟨c, c2, c3⟩, s3⟩)

/-- The handler's state at pc 2460, once every check has passed: the locals
the rest of the handler reads, and the three account records. -/
structure SettleStart (F n v o t isOwner want status absent rent bps : Nat) (fs : List Frame)
    (M : Memory) (b : ByteArray) (m : Machine) : Prop where
  room : Room F n
  depth : fs.length + 2 < maxCallDepth
  vault : Rec M b v
  ownerDest : Rec M b o
  treasury : Rec M b t
  pc : m.pc = 2460
  frames : m.frames = fs
  r10 : (m.getReg 10).toNat = 0x200000000 + F
  r9 : (m.getReg 9).toNat = 0x400000000 + o
  r7 : (m.getReg 7).toNat = rent
  r6 : (m.getReg 6).toNat = bps
  mem : ∃ s, m.mem = onStack M s ∧ s.size = n ∧ Slots F v t (lam b v) isOwner s ∧
    (slot s (F - 2704)).toNat = want ∧ (slot s (F - 2680)).toNat = status ∧
    (slot s (F - 2664)).toNat = absent

/-- pc 2460 to 2466: `can_close`. -/
theorem close_gate {want status absent rent bps : Nat} {m : Machine}
    (st : SettleStart F n v o t isOwner want status absent rent bps fs M b m) :
    Reaches (prog f) 7 m fun m' => m'.getReg 6 = m.getReg 6 ∧ m'.getReg 7 = m.getReg 7 ∧
      At F n v o t (lam b v) isOwner want fs M
        (if Closes want status absent then 2467 else 2497) m' := by
  obtain ⟨⟨lo, hi, hz⟩, _, _, _, _, hpc, hfr, hr10, hr9, h7, h6, s, hmem, hsz, hs, hcl, hst, hab⟩ := st
  obtain ⟨W, hW⟩ : ∃ W, slot s (F - 2704) = W := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, slot s (F - 2680) = S := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, slot s (F - 2664) = A := ⟨_, rfl⟩
  have hw : W.toNat = want := by rw [← hW]; exact hcl
  rw [hS] at hst
  rw [hA] at hab
  refine step_stack_load (gaps f) (s := F - 2704) (pc := 2460) (M := M) (stk := s) hpc (i2460 f) hmem
    (by omega) (by omega) (by uint_omega) hW ?_
  by_cases c1 : want = 1
  · xjf 2461
    refine step_stack_load (gaps f) (s := F - 2680) (pc := 2462) (M := M) (stk := s)
      (by simp [sbpf, hpc]) (i2462 f) (by simp [sbpf, hmem]) (by omega) (by omega) (by uint_omega) hS ?_
    by_cases c2 : status = 2
    · rw [ite_eq_left (show Closes want status absent from ⟨c1, Or.inl c2⟩)]
      xjt 2463 2467
      exact .done ⟨by simp [sbpf], by simp [sbpf], by at_frame⟩
    · xjf 2463
      refine step_stack_load (gaps f) (s := F - 2664) (pc := 2464) (M := M) (stk := s)
        (by simp [sbpf, hpc]) (i2464 f) (by simp [sbpf, hmem]) (by omega) (by omega) (by uint_omega) hA ?_
      xalu 2465
      have bit : (A &&& 1).toNat = absent % 2 := by
        rw [UInt64.toNat_and, hab]; exact Nat.and_one_is_mod _
      generalize A &&& 1 = Z at *
      by_cases c3 : absent % 2 = 1
      · rw [ite_eq_left (show Closes want status absent from ⟨c1, Or.inr c3⟩)]
        xjf 2466
        exact .done ⟨by simp [sbpf], by simp [sbpf], by at_frame⟩
      · rw [ite_eq_right (show ¬ Closes want status absent from
          fun h => h.2.elim (fun h => c2 h) (fun h => c3 h))]
        xjt 2466 2497
        exact .done ⟨by simp [sbpf], by simp [sbpf], by at_frame⟩
  · rw [ite_eq_right (show ¬ Closes want status absent from fun h => c1 h.1)]
    xjt 2461 2497
    exact .done ⟨by simp [sbpf], by simp [sbpf], by at_frame⟩

/-- **`SettleSolToOwner`, pc 2460 to 2710, every case.** With `pay` and
`fee` as the arithmetic model defines them, the block either
* pays nothing because nothing is due, memory untouched;
* makes exactly the writes of `settledMem` and arrives at pc 2711; or
* returns an error because a record is borrowed or a credit overflows. -/
theorem settle_block {want status absent rent bps : Nat} {m : Machine}
    (st : SettleStart F n v o t isOwner want status absent rent bps fs M b m) :
    let pay := payout (Closes want status absent) (lam b v) rent
    let fee := feeOf isOwner bps (lam b v - rent)
    let cv := if Closes want status absent then 1 else 0
    Reaches (prog f) 301 m fun m' =>
      (pay = 0 ∧ ∃ c, At F n v o t (lam b v) isOwner c fs M 2659 m') ∨
      (pay ≠ 0 ∧ Payable b v o t pay fee ∧
        At F n v o t (lam b v) isOwner cv fs (settledMem M b v o t pay fee) 2711 m') ∨
      (pay ≠ 0 ∧ ¬ Payable b v o t pay fee ∧ ∃ code, (code = 11 ∨ code = 23) ∧ Err fs code m') := by
  intro pay fee cv
  have finish : ∀ (m1 : Machine), pay ≠ 0 → At F n v o t (lam b v) isOwner cv fs M 2511 m1 →
      m1.getReg 6 = m.getReg 6 → (m1.getReg 8).toNat = pay → (m1.getReg 1).toNat = lam b v - rent →
      Reaches (prog f) 280 m1 fun m' =>
        (pay = 0 ∧ ∃ c, At F n v o t (lam b v) isOwner c fs M 2659 m') ∨
        (pay ≠ 0 ∧ Payable b v o t pay fee ∧
          At F n v o t (lam b v) isOwner cv fs (settledMem M b v o t pay fee) 2711 m') ∨
        (pay ≠ 0 ∧ ¬ Payable b v o t pay fee ∧ ∃ code, (code = 11 ∨ code = 23) ∧ Err fs code m') := by
    intro m1 nz s1 e6 e8 e1
    refine (fee_spec f (basis := lam b v - rent) (bps := bps) st.room st.depth s1 e1 (by rw [e6]; exact st.r6)).bind (b := 57) ?_ (by decide)
    rintro m2 ⟨s2, g0, g8⟩
    refine (pay_spec f (pay := pay) (fee := fee) st.room s2 st.vault st.ownerDest st.treasury (by rw [g8]; exact e8) g0).bind
      (b := 0) ?_ (by decide)
    rintro m3 (⟨h, s3⟩ | ⟨h, e⟩)
    · exact .done (Or.inr (Or.inl ⟨nz, h, s3⟩))
    · exact .done (Or.inr (Or.inr ⟨nz, h, e⟩))
  refine (close_gate f st).bind (b := 294) ?_ (by decide)
  rintro m1 ⟨e6, e7, s1⟩
  have h7 : (m1.getReg 7).toNat = rent := by rw [e7]; exact st.r7
  by_cases c : Closes want status absent
  · have hpay : pay = lam b v := by simp [pay, payout, c]
    have hcv : cv = 1 := by simp [cv, c]
    rw [ite_eq_left c] at s1
    refine (close_amounts f st.room s1 h7).bind (b := 280) ?_ (by decide)
    rintro m2 (⟨z, s2⟩ | ⟨z, s2, g6, g8, g1⟩)
    · exact .done (Or.inl ⟨by omega, _, s2⟩)
    · exact finish m2 (by omega) (by rw [hcv]; exact s2) (g6.trans e6) (by omega) g1
  · have hpay : pay = lam b v - rent := by simp [pay, payout, c]
    have hcv : cv = 0 := by simp [cv, c]
    rw [ite_eq_right c] at s1
    refine (open_amounts f st.room s1 h7).bind (b := 280) ?_ (by decide)
    rintro m2 (⟨z, s2⟩ | ⟨z, s2, g6, g8, g1⟩)
    · exact .done (Or.inl ⟨by omega, _, s2⟩)
    · exact finish m2 (by omega) (by rw [hcv]; exact s2) (g6.trans e6) (by omega) g1

end

end BytecodeProofs.Zappos01
