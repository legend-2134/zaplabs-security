-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Zappos01.Handlers
import BytecodeProofs.Zappos01.Trace

/-!
# ZAPPOS01 from entrypoint to exit

For every input the runtime can serialize (any number of accounts, any
memory layout), every syscall handler and every feature set:

* `unknown_tag_rejected`: empty data or a first byte above 10 exits with
  `InvalidInstructionData`.
* `unsigned_rejected`: if `accounts[0]` did not sign (or there are no
  accounts), **every** instruction exits with an error. `unsignedIndex`
  says which one. `unsigned_missing_signature` is the case where the
  handler's length guards pass: always `MissingRequiredSignature`.

No syscall is executed on these paths, so pc 3807 (the only
`sol_invoke_signed_c`) is never reached. The input memory at exit is the
original with the borrow markers of the first 128 records cleared, so no
lamport balance and no account data changed (`Input.lamports_unchanged`,
`Input.record_unchanged`).
-/

namespace BytecodeProofs.Zappos01
open Svm

/-- `ProgramError::InvalidInstructionData` as the VM's return value. -/
def invalidInstructionData : U64 := 0x300000000

/-- First instruction-data byte. -/
abbrev tagOf (b : ByteArray) : Nat := byteAt b (dataOff b + 8)

/-- The `ProgramError` index returned when `accounts[0]` did not sign. -/
def unsignedIndex (b : ByteArray) : Nat :=
  if dataLen b = 0 ∨ 10 < tagOf b then 2
  else if min (count b) 128 < minAccounts (tagOf b) ∨ dataLen b < minData (tagOf b) then 2
  else if tagOf b = 7 ∧ 1 < byteAt b (dataOff b + 9) then 1
  else 7

theorem unsignedIndex_cases (b : ByteArray) :
    unsignedIndex b = 1 ∨ unsignedIndex b = 2 ∨ unsignedIndex b = 7 := by
  unfold unsignedIndex; repeat' split
  all_goals simp

theorem minAccounts_pos (t : Nat) : 2 ≤ minAccounts t := by
  unfold minAccounts; split <;> decide

/-- Unknown tag or no data, from the dispatch to the shared return. -/
theorem unknown_returns (f : FeatureSet) {M : Memory} {b : ByteArray} (env : Input M b)
    {m : Machine} (st : H M b 343 m) (ht : dataLen b = 0 ∨ 10 < tagOf b) :
    Reaches (prog f) 47 m (Ret M b 2) := by
  by_cases h0 : dataLen b = 0
  · exact (empty_data f st h0).reaches (by decide)
  have hT : 10 < byteAt b (dataOff b + 8) := ht.resolve_left h0
  refine ((disp_tag f env st h0).reaches (Nat.le_refl _)).bind (b := 44) ?_ (by decide)
  rintro m1 ⟨s1, h1⟩
  refine ((disp_rest f env s1 h1 h0 (by omega)).reaches (Nat.le_refl _)).bind (b := 37) ?_ (by decide)
  rintro m2 ⟨s2, h2⟩
  refine ((disp_high f env s2 h2 (by omega)).reaches (Nat.le_refl _)).bind (b := 27) ?_ (by decide)
  rintro m3 ⟨s3, h3⟩
  exact (branch_unknown f s3 h3 (by omega)).reaches (by decide)

/-- Each handler, entered with an unsigned (or absent) `accounts[0]`,
reaches the shared return with `unsignedIndex`. -/
theorem unsigned_returns (f : FeatureSet) {M : Memory} {b : ByteArray} (env : Input M b)
    (hu : count b = 0 ∨ Unsigned b) {m : Machine} (st : H M b 343 m) :
    Reaches (prog f) 47 m (Ret M b (unsignedIndex b)) := by
  by_cases hbad : dataLen b = 0 ∨ 10 < tagOf b
  · have : unsignedIndex b = 2 := by simp [unsignedIndex, hbad]
    rw [this]; exact unknown_returns f env st hbad
  have h0 : dataLen b ≠ 0 := fun h => hbad (Or.inl h)
  have hle : tagOf b ≤ 10 := by omega
  refine ((disp_tag f env st h0).reaches (Nat.le_refl _)).bind (b := 44) ?_ (by decide)
  rintro m1 ⟨s1, h1⟩
  -- the index for a given known tag
  have short : ∀ t, tagOf b = t → (min (count b) 128 < minAccounts t ∨ dataLen b < minData t) →
      unsignedIndex b = 2 := by
    intro t e h; subst e; simp [unsignedIndex, h]
  have full : ∀ t, tagOf b = t → ¬ (min (count b) 128 < minAccounts t ∨ dataLen b < minData t) →
      ¬ (t = 7 ∧ 1 < byteAt b (dataOff b + 9)) → unsignedIndex b = 7 := by
    intro t e h h7; subst e; simp only [unsignedIndex, hbad, h, h7, ite_false]
  have uns : ∀ t, ¬ (min (count b) 128 < minAccounts t ∨ dataLen b < minData t) → Unsigned b := by
    intro t h
    rcases hu with h' | h'
    · have := minAccounts_pos t; omega
    · exact h'
  by_cases ht : tagOf b = 10
  · refine ((branch10 f s1 (h1.trans ht)).reaches (Nat.le_refl _)).bind (b := 40) ?_ (by decide)
    intro m2 s2
    by_cases g : min (count b) 128 < minAccounts 10 ∨ dataLen b < minData 10
    · rw [short 10 ht g]
      exact (short10 f s2 h0 g).bind (b := 0) (fun _ h => (RunsTo.done h).reaches (by decide)) (by decide)
    · rw [full 10 ht g (by omega)]
      simp only [minAccounts, minData] at g
      exact (unsigned10 f env (uns 10 (by simpa only [minAccounts, minData] using g)) s2 (by omega) (by omega)).reaches (by decide)
  have n10 := ht; clear ht
  by_cases ht : tagOf b = 1
  · refine ((branch1 f s1 (h1.trans ht)).reaches (Nat.le_refl _)).bind (b := 40) ?_ (by decide)
    intro m2 s2
    by_cases g : min (count b) 128 < minAccounts 1 ∨ dataLen b < minData 1
    · rw [short 1 ht g]
      exact (short1 f s2 h0 g).bind (b := 0) (fun _ h => (RunsTo.done h).reaches (by decide)) (by decide)
    · rw [full 1 ht g (by omega)]
      simp only [minAccounts, minData] at g
      exact (unsigned1 f env (uns 1 (by simpa only [minAccounts, minData] using g)) s2 (by omega) (by omega)).reaches (by decide)
  have n1 := ht; clear ht
  by_cases ht : tagOf b = 2
  · refine ((branch2 f s1 (h1.trans ht)).reaches (Nat.le_refl _)).bind (b := 40) ?_ (by decide)
    intro m2 s2
    by_cases g : min (count b) 128 < minAccounts 2 ∨ dataLen b < minData 2
    · rw [short 2 ht g]
      exact (short2 f s2 h0 g).bind (b := 0) (fun _ h => (RunsTo.done h).reaches (by decide)) (by decide)
    · rw [full 2 ht g (by omega)]
      simp only [minAccounts, minData] at g
      exact (unsigned2 f env (uns 2 (by simpa only [minAccounts, minData] using g)) s2 (by omega) (by omega)).reaches (by decide)
  have n2 := ht; clear ht
  refine ((disp_rest f env s1 h1 h0 ⟨n10, n1, n2⟩).reaches (Nat.le_refl _)).bind (b := 37) ?_ (by decide)
  rintro m2 ⟨s2, h2⟩
  by_cases ht : tagOf b = 3
  · refine ((branch3 f s2 (h2.trans ht)).reaches (Nat.le_refl _)).bind (b := 35) ?_ (by decide)
    intro m3 s3
    by_cases g : min (count b) 128 < minAccounts 3 ∨ dataLen b < minData 3
    · rw [short 3 ht g]
      exact (short3 f s3 h0 g).bind (b := 0) (fun _ h => (RunsTo.done h).reaches (by decide)) (by decide)
    · rw [full 3 ht g (by omega)]
      simp only [minAccounts, minData] at g
      exact (unsigned3 f env (uns 3 (by simpa only [minAccounts, minData] using g)) s3 (by omega) (by omega)).reaches (by decide)
  have n3 := ht; clear ht
  by_cases ht : tagOf b = 4
  · refine ((branch4 f s2 (h2.trans ht)).reaches (Nat.le_refl _)).bind (b := 35) ?_ (by decide)
    intro m3 s3
    by_cases g : min (count b) 128 < minAccounts 4 ∨ dataLen b < minData 4
    · rw [short 4 ht g]
      exact (short4 f s3 h0 g).bind (b := 0) (fun _ h => (RunsTo.done h).reaches (by decide)) (by decide)
    · rw [full 4 ht g (by omega)]
      simp only [minAccounts, minData] at g
      exact (unsigned4 f env (uns 4 (by simpa only [minAccounts, minData] using g)) s3 (by omega) (by omega)).reaches (by decide)
  have n4 := ht; clear ht
  refine ((disp_high f env s2 h2 ⟨n3, n4⟩).reaches (Nat.le_refl _)).bind (b := 27) ?_ (by decide)
  rintro m3 ⟨s3, h3⟩
  by_cases ht : tagOf b = 5
  · refine ((branch5 f s3 (h3.trans ht)).reaches (Nat.le_refl _)).bind (b := 21) ?_ (by decide)
    intro m4 s4
    by_cases g : min (count b) 128 < minAccounts 5 ∨ dataLen b < minData 5
    · rw [short 5 ht g]
      exact (short5 f s4 h0 g).bind (b := 0) (fun _ h => (RunsTo.done h).reaches (by decide)) (by decide)
    · rw [full 5 ht g (by omega)]
      simp only [minAccounts, minData] at g
      exact (unsigned5 f env (uns 5 (by simpa only [minAccounts, minData] using g)) s4 (by omega) (by omega)).reaches (by decide)
  have n5 := ht; clear ht
  by_cases ht : tagOf b = 6
  · refine ((branch6 f s3 (h3.trans ht)).reaches (Nat.le_refl _)).bind (b := 21) ?_ (by decide)
    intro m4 s4
    by_cases g : min (count b) 128 < minAccounts 6 ∨ dataLen b < minData 6
    · rw [short 6 ht g]
      exact (short6 f s4 h0 g).bind (b := 0) (fun _ h => (RunsTo.done h).reaches (by decide)) (by decide)
    · rw [full 6 ht g (by omega)]
      simp only [minAccounts, minData] at g
      exact (unsigned6 f env (uns 6 (by simpa only [minAccounts, minData] using g)) s4 (by omega) (by omega)).reaches (by decide)
  have n6 := ht; clear ht
  by_cases ht : tagOf b = 7
  · refine ((branch7 f s3 (h3.trans ht)).reaches (Nat.le_refl _)).bind (b := 21) ?_ (by decide)
    intro m4 s4
    by_cases g : min (count b) 128 < minAccounts 7 ∨ dataLen b < minData 7
    · rw [short 7 ht g]
      exact (short7 f s4 h0 g).bind (b := 0) (fun _ h => (RunsTo.done h).reaches (by decide)) (by decide)
    · have g' := g
      simp only [minAccounts, minData] at g'
      by_cases hv : 1 < byteAt b (dataOff b + 9)
      · have : unsignedIndex b = 1 := by
          have hg := g
          rw [← ht] at hg
          unfold unsignedIndex
          rw [ite_eq_right hbad, ite_eq_right hg, ite_eq_left ⟨ht, hv⟩]
        rw [this]; exact (invalid7 f env s4 (by omega) (by omega) hv).reaches (by decide)
      · rw [full 7 ht g (by omega)]
        exact (unsigned7 f env (uns 7 g) s4 (by omega) (by omega) (by omega)).reaches (by decide)
  have n7 := ht; clear ht
  by_cases ht : tagOf b = 8
  · refine ((branch8 f s3 (h3.trans ht)).reaches (Nat.le_refl _)).bind (b := 21) ?_ (by decide)
    intro m4 s4
    by_cases g : min (count b) 128 < minAccounts 8 ∨ dataLen b < minData 8
    · rw [short 8 ht g]
      exact (short8 f s4 h0 g).bind (b := 0) (fun _ h => (RunsTo.done h).reaches (by decide)) (by decide)
    · rw [full 8 ht g (by omega)]
      simp only [minAccounts, minData] at g
      exact (unsigned8 f env (uns 8 (by simpa only [minAccounts, minData] using g)) s4 (by omega) (by omega)).reaches (by decide)
  have n8 := ht; clear ht
  by_cases ht : tagOf b = 9
  · refine ((branch9 f s3 (h3.trans ht)).reaches (Nat.le_refl _)).bind (b := 21) ?_ (by decide)
    intro m4 s4
    by_cases g : min (count b) 128 < minAccounts 9 ∨ dataLen b < minData 9
    · rw [short 9 ht g]
      exact (short9 f s4 h0 g).bind (b := 0) (fun _ h => (RunsTo.done h).reaches (by decide)) (by decide)
    · rw [full 9 ht g (by omega)]
      simp only [minAccounts, minData] at g
      exact (unsigned9 f env (uns 9 (by simpa only [minAccounts, minData] using g)) s4 (by omega) (by omega)).reaches (by decide)
  have n9 := ht; clear ht
  by_cases ht : tagOf b = 0
  · refine ((branch0 f s3 (h3.trans ht)).reaches (Nat.le_refl _)).bind (b := 21) ?_ (by decide)
    intro m4 s4
    by_cases g : min (count b) 128 < minAccounts 0 ∨ dataLen b < minData 0
    · rw [short 0 ht g]
      exact (short0 f s4 h0 g).bind (b := 0) (fun _ h => (RunsTo.done h).reaches (by decide)) (by decide)
    · rw [full 0 ht g (by omega)]
      simp only [minAccounts, minData] at g
      exact (unsigned0 f env (uns 0 (by simpa only [minAccounts, minData] using g)) s4 (by omega) (by omega)).reaches (by decide)
  have n0 := ht; clear ht
  omega

/-! ## The program as a whole -/

theorem start_of_init (f : FeatureSet) (M : Memory) (buf : ByteArray) (cu : Nat) (r2 : U64) :
    Start M buf ((prog f).initState cu M r2).toMachine := by
  refine ⟨prog_entryPc f, rfl, rfl, ?_, rfl⟩
  show (stackRegionStart + UInt64.ofNat
    (if (prog f).version.manualStackFrameBump then stackMax else stackFrameSize)).toNat = _
  rw [version f]; decide

/-- The run from `Program.initState` exits with `code` within
`28 n + 107` instructions, executes no syscall, never reaches the CPI
instruction, and leaves the input memory as `walkMem`. -/
def ExitsClean (f : FeatureSet) (M : Memory) (b : ByteArray) (code : U64) : Prop :=
  ∀ {σ : Type} (h : SyscallHandler σ) (env : σ) (cu : Nat) (r2 : U64), 28 * count b + 107 ≤ cu →
    ∃ (t : Nat) (m' : Machine) (stk : ByteArray), t ≤ 28 * count b + 107 ∧
      Svm.run (prog f) h ((prog f).initState cu M r2) env =
        .exit ({ m' with cu := cu - t } : VmState) env ∧
      m'.getReg 0 = code ∧
      m'.mem = onStack (walkMem M b (min (count b) 128)) stk ∧
      ∀ n s, Machine.Steps (prog f) n ((prog f).initState cu M r2).toMachine s → s.pc ≠ 3807

theorem exits_clean (f : FeatureSet) {M : Memory} {b : ByteArray} (inp : Input M b) {idx : Nat}
    (hi : idx = 1 ∨ idx = 2 ∨ idx = 7)
    (mid : ∀ m, H M b 343 m → Reaches (prog f) 47 m (Ret M b idx)) :
    ExitsClean f M b (errorCode idx) := by
  intro σ h env cu r2 hcu
  have path : Reaches (prog f) (28 * count b + 88) ((prog f).initState cu M r2).toMachine
      (Ret M b idx) :=
    (walk f inp (start_of_init f M b cu r2)).bind (b := 68)
      (fun m1 s1 => (call_process f inp s1).bind (b := 47) mid (by decide)) (by omega)
  obtain ⟨t, m', ht, hx, hr, stk, _, _, hm⟩ := path.exits (b := 19)
    (post := fun m' => m'.getReg 0 = errorCode idx ∧ MemOk M b m')
    (fun m1 s1 => ret_exits f hi s1) (Nat.le_refl _)
  exact ⟨t, m', stk, by omega, hx.run h env cu (by omega), hr, hm,
    never_at_syscall hx (version f) (i3807 f)⟩

/-- **ZAPPOS01 rejects every unknown opcode and empty data.** -/
theorem unknown_tag_rejected (f : FeatureSet) {M : Memory} {b : ByteArray} (inp : Input M b)
    (htag : dataLen b = 0 ∨ 10 < tagOf b) : ExitsClean f M b invalidInstructionData :=
  exits_clean f inp (idx := 2) (by decide) fun _ st => unknown_returns f inp st htag

/-- **Without the signature of `accounts[0]`, every instruction of ZAPPOS01
fails**, whatever the tag, the data and the other accounts are. -/
theorem unsigned_rejected (f : FeatureSet) {M : Memory} {b : ByteArray} (inp : Input M b)
    (hu : count b = 0 ∨ Unsigned b) : ExitsClean f M b (errorCode (unsignedIndex b)) :=
  exits_clean f inp (unsignedIndex_cases b) fun _ st => unsigned_returns f inp hu st

/-- The error of `unsigned_rejected` is never 0 (success). -/
theorem errorCode_ne_zero (n : Nat) : errorCode n ≠ 0 := by
  unfold errorCode; split <;> decide

/-- **All 11 instructions: unsigned means `MissingRequiredSignature`**, once
the handler's own length guards pass (and, for tag 7, `data[1] ≤ 1`). -/
theorem unsigned_missing_signature (f : FeatureSet) {M : Memory} {b : ByteArray} (inp : Input M b)
    (hu : Unsigned b) (htag : tagOf b ≤ 10) (hacc : minAccounts (tagOf b) ≤ min (count b) 128)
    (hdata : minData (tagOf b) ≤ dataLen b)
    (h7 : tagOf b = 7 → byteAt b (dataOff b + 9) ≤ 1) :
    ExitsClean f M b missingRequiredSignature := by
  have hd : 1 ≤ minData (tagOf b) := by unfold minData; split <;> decide
  have e : unsignedIndex b = 7 := by
    unfold unsignedIndex
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by intro h; have := h7 h.1; omega)]
  intro σ h env cu r2 hcu
  have r := unsigned_rejected f inp (Or.inr hu) h env cu r2 hcu
  rw [e] at r; exact r

end BytecodeProofs.Zappos01
