-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Zappos01.Main
import BytecodeProofs.Zappos01.SettleClose

/-!
# ZAPPOS01 `SettleSolToOwner`, from the parsed accounts to the checks

pc 4002 (all accounts parsed) through the call of `process_instruction`,
the dispatch on tag 4 and the signer check, to pc 584.
-/

namespace BytecodeProofs.Zappos01
open Svm Svm.Sys

section
variable (f : FeatureSet) (invoke : Invoker) {M : Memory} {b : ByteArray}
  {e : InvokeCtx} {Q : Machine → InvokeCtx → Prop}

/-- What is on the stack and in memory at pc 584, in terms of the input. -/
structure Entered (M : Memory) (b stk : ByteArray) (fr : Frame) (m : Machine) : Prop where
  cut : Cut 584 fr (walkMem M b (min (count b) 128)) stk m
  back : fr.pc = 4016
  big : Big stk
  table : Slot0 b (min (count b) 128) stk
  enough : 5 ≤ min (count b) 128
  data : 2 ≤ dataLen b
  signed : byteAt b 9 ≠ 0
  pid : loadLE stk 5472 8 = 0x400000000 + (dataOff b + 8 + dataLen b)
  r2 : (m.getReg 2).toNat = 0x400000000 + (dataOff b + 9)
  r4 : (m.getReg 4).toNat = 0x200000000
  r8 : (m.getReg 8).toNat = min (count b) 128
  r9 : (m.getReg 9).toNat = 0x400000000 + 8

/-- A handler that stops at the shared return with `idx` fails. -/
theorem run_ret {idx : Nat} (hi : idx = 1 ∨ idx = 2 ∨ idx = 7) {m : Machine} (st : Ret M b idx m)
    (bad : ∀ m' : Machine, m'.getReg 0 ≠ 0 → Q m' e) : Runs f invoke m e Q := by
  obtain ⟨t, m', -, hx, h0, -⟩ := ret_exits f hi st
  exact Always.of_exitsIn hx (bad m' (by rw [h0]; exact errorCode_ne_zero idx))

/-- pc 337, in `process_instruction`, to 584. -/
theorem run_process (env : Input M b) {m : Machine} {stk : ByteArray} {fr : Frame}
    (hpc : m.pc = 337) (hfr : m.frames = [fr]) (back : fr.pc = 4016)
    (hr1 : (m.getReg 1).toNat = 0x400000000 + (dataOff b + 8 + dataLen b))
    (hr2 : (m.getReg 2).toNat = 0x200000000) (hr3 : (m.getReg 3).toNat = min (count b) 128)
    (hr4 : (m.getReg 4).toNat = 0x400000000 + (dataOff b + 8))
    (hr5 : (m.getReg 5).toNat = dataLen b) (hr10 : (m.getReg 10).toNat = 0x200000000 + 8192)
    (hmem : m.mem = onStack (walkMem M b (min (count b) 128)) stk)
    (hstk : stk.size = M.stack.size) (hs0 : Slot0 b (min (count b) 128) stk) (big : Big stk)
    (tag : tagOf b = 4) (first : 0 < count b → byteAt b 8 = 255)
    (bad : ∀ m' : Machine, m'.getReg 0 ≠ 0 → Q m' e)
    (k : ∀ m' stk fr, Entered M b stk fr m' → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  have hsmall := env.wf.small
  have hfits := env.wf.fits
  have hmono : recOff b (min (count b) 128) ≤ dataOff b := recOff_mono b (Nat.min_le_left _ _)
  have nle : min (count b) 128 ≤ count b := Nat.min_le_left _ _
  have wt := env.walk env.trailer _ nle
  have keep := fun j k h => cleared_load_ge b (min (count b) 128) j k h
  have lo := big.lo
  have hi := big.hi
  ralus 337 338 339 340 341 342
  by_cases d0 : dataLen b = 0
  · rjt 343 1655
    exact run_ret f invoke (idx := 2) (by decide) ⟨by simp [sbpf], ⟨fr, by simp [sbpf, hfr], back⟩,
      by simp [sbpf], stk, hstk, hs0, by simp [sbpf, hmem]⟩ bad
  rjf 343
  have mem343 := hmem
  refine Always.stack_store' (gaps f) (M := walkMem M b (min (count b) 128)) (s := 5472) (pc := 344)
    (by simp [sbpf, hpc]) (i344 f) (by simp [sbpf]; exact hmem) (by show 5472 + 8 ≤ _; omega) hi
    (by uint_omega) (by simp only [sbpf, Operand.sx, ne_eq, Fin.reduceEq, not_false_eq_true]; rfl) ?_
  simp only [MemSz.bytes]
  generalize hs : storeLE stk 5472 _ 8 = s1
  have l1 : loadLE s1 5472 8 = 0x400000000 + (dataOff b + 8 + dataLen b) := by
    rw [← hs]; past_stores; exact hr1
  have hs1 : Slot0 b (min (count b) 128) s1 := by rw [← hs]; exact hs0.store (by omega)
  have z1 : s1.size = M.stack.size := by rw [← hs]; simp [hstk]
  have big1 : Big s1 := ⟨by omega, by omega⟩
  clear hs hs0
  have fit := env.wf.fits
  refine Always.data_load' (M := walkMem M b (min (count b) 128)) (b := cleared b (min (count b) 128))
    (stk := s1) (o := dataOff b + 8) (pc := 345) (by simp [sbpf, hpc]) (i345 f) (by simp [sbpf])
    (wt.sub (o' := dataOff b + 8) (k' := 1) (by omega) (by omega) (by omega)).rwin (by omega)
    (by uint_omega) ?_
  intro t et
  have et : t.toNat = 4 := (et.trans (keep _ _ (by omega))).trans tag
  rjf 346
  rjf 347
  rjf 348
  ralus 349 350 351 352
  rjf 353
  rjt 354 579
  have ret : ∀ (m1 : Machine) (idx : Nat), m1.pc = 1655 → m1.frames = [fr] → (m1.getReg 5).toNat = idx →
      m1.mem = onStack (walkMem M b (min (count b) 128)) s1 → (idx = 1 ∨ idx = 2 ∨ idx = 7) →
      Runs f invoke m1 e Q := fun m1 idx a1 a2 a3 a4 a5 =>
    run_ret f invoke a5 ⟨a1, ⟨fr, a2, back⟩, a3, s1, z1, hs1, a4⟩ bad
  by_cases c1 : min (count b) 128 < 5
  · rjt 579 1655
    exact ret _ 2 (by simp [sbpf]) (by simp [sbpf, hfr]) (by simp [sbpf]) (by simp [sbpf]) (by decide)
  rjf 579
  by_cases c2 : dataLen b = 1
  · rjt 580 1655
    exact ret _ 2 (by simp [sbpf]) (by simp [sbpf, hfr]) (by simp [sbpf]) (by simp [sbpf]) (by decide)
  rjf 580
  have s0 : loadLE s1 0 8 = 0x400000008 := hs1 0 8 (by omega) (.full (first (by omega)))
  refine Always.stack_load' (gaps f) (M := walkMem M b (min (count b) 128)) (stk := s1) (s := 0) (pc := 581)
    (by simp [sbpf, hpc]) (i581 f) (by simp [sbpf]) (by show 0 + 8 ≤ _; omega) (by omega) (by uint_omega) ?_
  intro a ea
  have ea : a.toNat = 0x400000008 := ea.trans s0
  have w9 : Win (walkMem M b (min (count b) 128)) (cleared b (min (count b) 128)) 9 1 :=
    env.walk ((env.header 0 (by omega) (first (by omega))).sub (by simp [recOff]) (by simp [recOff]) (by decide)) _ nle
  refine Always.data_load' (M := walkMem M b (min (count b) 128)) (b := cleared b (min (count b) 128))
    (stk := s1) (o := 9) (pc := 582) (by simp [sbpf, hpc]) (i582 f) (by simp [sbpf]) w9.rwin (by decide)
    (by uint_omega) ?_
  intro g eg
  have eg : g.toNat = byteAt b 9 :=
    eg.trans (cleared_load_unaligned _ _ _ _ (by decide) (by decide))
  by_cases c3 : byteAt b 9 = 0
  · have eg' : g.toNat = 0 := eg.trans c3
    rjt 583 1124
    ralu 1124
    rja 1125 1655
    exact ret _ 7 (by simp [sbpf]) (by simp [sbpf, hfr]) (by simp [sbpf]) (by simp [sbpf]) (by decide)
  have eg' : g.toNat ≠ 0 := by rw [eg]; exact c3
  rjf 583
  exact k _ s1 fr ⟨⟨by simp [sbpf, hpc], by simp [sbpf, hfr], by simpa [sbpf] using hr10, by simp [sbpf]⟩, back,
    big1, hs1, by omega, by omega, c3, l1, by uint_omega, by simpa [sbpf] using hr2,
    by simpa [sbpf] using hr3, by simpa [sbpf] using ea⟩

theorem run_entry (env : Input M b) {m : Machine} (st : Parsed M b m)
    (lo : 32768 ≤ M.stack.size) (hi : M.stack.size ≤ 2 ^ 32)
    (tag : tagOf b = 4) (first : 0 < count b → byteAt b 8 = 255)
    (bad : ∀ m' : Machine, m'.getReg 0 ≠ 0 → Q m' e)
    (k : ∀ m' stk fr, Entered M b stk fr m' → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr2, hr5, hr4, hr3, hr10, stk, hstk, hs0, hmem⟩ := st
  have hsmall := env.wf.small
  have hfits := env.wf.fits
  have hmono : recOff b (min (count b) 128) ≤ dataOff b := recOff_mono b (Nat.min_le_left _ _)
  have nle : min (count b) 128 ≤ count b := Nat.min_le_left _ _
  have csz := cleared_size b (min (count b) 128)
  have wt := env.walk env.trailer _ nle
  have keep := fun j k h => cleared_load_ge b (min (count b) 128) j k h
  ralu 4002
  have rlen : RWin (walkMem M b (min (count b) 128)) (cleared b (min (count b) 128)) (dataOff b) 8 :=
    (wt.sub (o' := dataOff b) (k' := 8) (by omega) (by omega) (by omega)).rwin
  refine Always.data_load' (M := walkMem M b (min (count b) 128)) (o := dataOff b) (pc := 4003)
    (by simp [sbpf, hpc]) (i4003 f) (by simp [sbpf]; exact hmem) rlen (by omega) (by uint_omega) ?_
  intro len elen
  have elen : len.toNat = dataLen b := elen.trans (keep _ _ hmono)
  ralus 4004 4005 4006
  rjf 4007
  ralus 4008 4009
  rjf 4010
  ralus 4011 4012 4013 4014 4015
  rcall 4016 337
  have big : Big stk := ⟨by omega, by omega⟩
  refine run_process f invoke env (stk := stk) (by simp [sbpf]) (by simp [sbpf, hfr]; rfl) rfl ?_ ?_ ?_ ?_ ?_ ?_
    (by simp [sbpf]; exact hmem) hstk hs0 big tag first bad k
  all_goals (simp only [sbpf]; uint_omega)

end

end BytecodeProofs.Zappos01
