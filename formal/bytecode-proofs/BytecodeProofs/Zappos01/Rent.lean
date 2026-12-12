-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Zappos01.Leaf

/-!
# `Rent::minimum_balance` (pc 3644)

The balance an account must keep, from the rent sysvar's two parameters.
-/

namespace BytecodeProofs.Zappos01
open Svm

/-- A read through a `Src`. -/
theorem Src.read {cfg : MemCfg} {M : Memory} {stk : ByteArray} {F a : Nat} {x addr : U64}
    {mem : Memory} (h : Src cfg M stk F a 8 x.toNat) (hm : mem = onStack M stk)
    (ha : addr = UInt64.ofNat a) : mem.read? cfg addr 8 = some x := by
  obtain ⟨l, t1, -, t3⟩ := h stk (Below.refl F stk)
  subst hm ha
  simp only [Memory.read?, t1, Option.map_some, Option.some.injEq]
  exact UInt64.toNat_inj.mp ((loadLE64_toNat _ _ 8 (by decide)).trans t3)

/-! ## Comparing two floats (pc 5371 and 4294, the same code twice) -/

/-- Entry `i` of the comparison routines' result table: -1, 0, 1, -1. -/
def cmpOf (i : Nat) : U64 := if i = 1 then 0 else if i = 2 then 1 else 0xffffffffffffffff

/-- Which entry: 0 below, 1 equal, 2 above, 3 unordered (a NaN). -/
def cmpIdx (a b : U64) : Nat :=
  if 0x7ff0000000000000 < a &&& 0x7fffffffffffffff then 3
  else if 0x7ff0000000000000 < b &&& 0x7fffffffffffffff then 3
  else if b &&& 0x7fffffffffffffff ||| a &&& 0x7fffffffffffffff = 0 then 1
  else if (b &&& a).toInt64 ≤ -1 then
    if b.toInt64 < a.toInt64 then 0 else if a = b then 1 else 2
  else if b.toInt64 ≤ a.toInt64 then if a = b then 1 else 2
  else 0

open Lean in
/-- The conditional jump at pc `N` to `T`, both ways, with the condition as `h`. -/
macro "rbr " n:num t:num h:ident : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let hpc := mkIdent `hpc
  `(tactic| (
    refine Always.branch (pc := $n) (t := $t) (by simp [sbpf, $hpc:ident]) ($i _) (by decide +kernel)
      (fun $h => ?_) (fun $h => ?_) <;>
    simp only [sbpf, Operand.sx, ne_eq, Fin.reduceEq, not_false_eq_true, Cond.eval, Cond.evalBy,
      decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne,
      bne_eq_false_iff_eq] at $h:ident))

section
variable (f : FeatureSet) (invoke : Invoker) {F : Nat} {fr : Frame} {rest : List Frame} {M : Memory}
  {stk : ByteArray} {e : InvokeCtx} {Q : Machine → InvokeCtx → Prop}

/-- pc 5397 on: the table entry for r3. -/
theorem cmp_tail_5371 {m : Machine} {s1 : ByteArray} (i : Nat) (hi : i < 4) (hpc : m.pc = 5397)
    (hfr : m.frames = fr :: rest) (hmem : m.mem = onStack M s1) (b1 : Below F stk s1)
    (hc : Constants M) (h3 : (m.getReg 3).toNat = i)
    (k : ∀ m', Returned F fr rest M stk m' → m'.getReg 0 = cmpOf i → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  ralu 5397
  rlddw 5398 5399 40
  ralu 5400
  have h3' : m.getReg 3 = UInt64.ofNat i := by rw [← h3, UInt64.ofNat_toNat]
  have hs := Src.const (f := f) (stk := s1) (F := F) (a := 40 + 8 * i) (k := 8)
    (x := (cmpOf i).toNat) hc (by omega) (by decide) (by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide +kernel)
  refine Always.load (v := cmpOf i) (pc := 5401) (by simp [sbpf, hpc]) (i5401 f)
    (hs.read (by simp [sbpf, hmem]) ?_) ?_
  · simp only [sbpf, h3']
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide
  · refine Always.ret (pc := 5402) (by simp [sbpf, hpc]) (i5402 f) (fr := fr) (rest := rest)
      (by simp [sbpf, hfr]) (k _ ?_ ?_)
    · exact ⟨rfl, rfl, by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf],
        s1, by simp [sbpf, hmem], b1⟩
    · simp [sbpf]

theorem cmp_spec_5371 {m : Machine} (st : Called 5371 F fr rest M stk m) (hc : Constants M)
    (k : ∀ m', Returned F fr rest M stk m' →
      m'.getReg 0 = cmpOf (cmpIdx (m.getReg 1) (m.getReg 2)) → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := st
  have fin : ∀ (m1 : Machine) (i : Nat), m1.pc = 5397 → m1.frames = fr :: rest →
      m1.mem = onStack M stk → i < 4 → (m1.getReg 3).toNat = i → i = cmpIdx (m.getReg 1) (m.getReg 2) →
      Runs f invoke m1 e Q := fun m1 i a1 a2 a3 a4 a5 a6 =>
    cmp_tail_5371 f invoke i a4 a1 a2 a3 (Below.refl F stk) hc a5 fun m' r v => k m' r (by rw [v, a6])
  generalize ha : m.getReg 1 = a at *
  generalize hb : m.getReg 2 = b at *
  unfold cmpIdx at fin
  ralu 5371
  rlddw 5372 5373 0x7fffffffffffffff
  ralus 5374 5375
  rlddw 5376 5377 0x7ff0000000000000
  have neg : (18446744073709551615 : U64).toInt64 = -1 := by decide
  rbr 5378 5397 c1 <;> simp only [ha, hb] at c1
  · exact fin _ 3 (by simp [sbpf, hpc]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem]) (by decide)
      (by simp [sbpf]) (by simp only [c1, ite_true, ite_false])
  ralus 5379 5380
  rbr 5381 5397 c2 <;> simp only [ha, hb] at c2
  · exact fin _ 3 (by simp [sbpf, hpc]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem]) (by decide)
      (by simp [sbpf]) (by simp only [c1, c2, ite_true, ite_false])
  ralu 5382
  rbr 5383 5390 c3 <;> simp only [ha, hb] at c3
  · ralu 5390
    rja 5391 5397
    exact fin _ 1 (by simp [sbpf, hpc]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem]) (by decide)
      (by simp [sbpf]) (by simp only [c1, c2, c3, ite_true, ite_false])
  ralus 5384 5385
  rbr 5386 5392 c4 <;> simp only [ha, hb, neg] at c4
  · ralu 5392
    rbr 5393 5397 c5 <;> simp only [ha, hb] at c5
    · exact fin _ 0 (by simp [sbpf, hpc]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem]) (by decide)
        (by simp [sbpf]) (by simp only [c1, c2, c3, c4, c5, ite_true, ite_false])
    ralu 5394
    rbr 5395 5397 c6 <;> simp only [ha, hb] at c6
    · exact fin _ 1 (by simp [sbpf, hpc]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem]) (by decide)
        (by simp [sbpf]) (by simp only [c1, c2, c3, c4, c5, ite_true, ite_false]; exact (ite_eq_left c6).symm)
    ralu 5396
    exact fin _ 2 (by simp [sbpf, hpc]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem]) (by decide)
      (by simp [sbpf]) (by simp only [c1, c2, c3, c4, c5, ite_true, ite_false]; exact (ite_eq_right c6).symm)
  ralu 5387
  rbr 5388 5394 c5 <;> simp only [ha, hb] at c5
  · ralu 5394
    rbr 5395 5397 c6 <;> simp only [ha, hb] at c6
    · exact fin _ 1 (by simp [sbpf, hpc]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem]) (by decide)
        (by simp [sbpf]) (by simp only [c1, c2, c3, c4, c5, ite_true, ite_false]; exact (ite_eq_left c6).symm)
    ralu 5396
    exact fin _ 2 (by simp [sbpf, hpc]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem]) (by decide)
      (by simp [sbpf]) (by simp only [c1, c2, c3, c4, c5, ite_true, ite_false]; exact (ite_eq_right c6).symm)
  rja 5389 5397
  exact fin _ 0 (by simp [sbpf, hpc]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem]) (by decide)
      (by simp [sbpf]) (by simp only [c1, c2, c3, c4, c5, ite_true, ite_false])

/-- pc 4320 on: the table entry for r3. -/
theorem cmp_tail_4294 {m : Machine} {s1 : ByteArray} (i : Nat) (hi : i < 4) (hpc : m.pc = 4320)
    (hfr : m.frames = fr :: rest) (hmem : m.mem = onStack M s1) (b1 : Below F stk s1)
    (hc : Constants M) (h3 : (m.getReg 3).toNat = i)
    (k : ∀ m', Returned F fr rest M stk m' → m'.getReg 0 = cmpOf i → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  ralu 4320
  rlddw 4321 4322 40
  ralu 4323
  have h3' : m.getReg 3 = UInt64.ofNat i := by rw [← h3, UInt64.ofNat_toNat]
  have hs := Src.const (f := f) (stk := s1) (F := F) (a := 40 + 8 * i) (k := 8)
    (x := (cmpOf i).toNat) hc (by omega) (by decide) (by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide +kernel)
  refine Always.load (v := cmpOf i) (pc := 4324) (by simp [sbpf, hpc]) (i4324 f)
    (hs.read (by simp [sbpf, hmem]) ?_) ?_
  · simp only [sbpf, h3']
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide
  · refine Always.ret (pc := 4325) (by simp [sbpf, hpc]) (i4325 f) (fr := fr) (rest := rest)
      (by simp [sbpf, hfr]) (k _ ?_ ?_)
    · exact ⟨rfl, rfl, by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf],
        s1, by simp [sbpf, hmem], b1⟩
    · simp [sbpf]

theorem cmp_spec_4294 {m : Machine} (st : Called 4294 F fr rest M stk m) (hc : Constants M)
    (k : ∀ m', Returned F fr rest M stk m' →
      m'.getReg 0 = cmpOf (cmpIdx (m.getReg 1) (m.getReg 2)) → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := st
  have fin : ∀ (m1 : Machine) (i : Nat), m1.pc = 4320 → m1.frames = fr :: rest →
      m1.mem = onStack M stk → i < 4 → (m1.getReg 3).toNat = i → i = cmpIdx (m.getReg 1) (m.getReg 2) →
      Runs f invoke m1 e Q := fun m1 i a1 a2 a3 a4 a5 a6 =>
    cmp_tail_4294 f invoke i a4 a1 a2 a3 (Below.refl F stk) hc a5 fun m' r v => k m' r (by rw [v, a6])
  generalize ha : m.getReg 1 = a at *
  generalize hb : m.getReg 2 = b at *
  unfold cmpIdx at fin
  ralu 4294
  rlddw 4295 4296 0x7fffffffffffffff
  ralus 4297 4298
  rlddw 4299 4300 0x7ff0000000000000
  have neg : (18446744073709551615 : U64).toInt64 = -1 := by decide
  rbr 4301 4320 c1 <;> simp only [ha, hb] at c1
  · exact fin _ 3 (by simp [sbpf, hpc]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem]) (by decide)
      (by simp [sbpf]) (by simp only [c1, ite_true, ite_false])
  ralus 4302 4303
  rbr 4304 4320 c2 <;> simp only [ha, hb] at c2
  · exact fin _ 3 (by simp [sbpf, hpc]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem]) (by decide)
      (by simp [sbpf]) (by simp only [c1, c2, ite_true, ite_false])
  ralu 4305
  rbr 4306 4313 c3 <;> simp only [ha, hb] at c3
  · ralu 4313
    rja 4314 4320
    exact fin _ 1 (by simp [sbpf, hpc]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem]) (by decide)
      (by simp [sbpf]) (by simp only [c1, c2, c3, ite_true, ite_false])
  ralus 4307 4308
  rbr 4309 4315 c4 <;> simp only [ha, hb, neg] at c4
  · ralu 4315
    rbr 4316 4320 c5 <;> simp only [ha, hb] at c5
    · exact fin _ 0 (by simp [sbpf, hpc]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem]) (by decide)
        (by simp [sbpf]) (by simp only [c1, c2, c3, c4, c5, ite_true, ite_false])
    ralu 4317
    rbr 4318 4320 c6 <;> simp only [ha, hb] at c6
    · exact fin _ 1 (by simp [sbpf, hpc]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem]) (by decide)
        (by simp [sbpf]) (by simp only [c1, c2, c3, c4, c5, ite_true, ite_false]; exact (ite_eq_left c6).symm)
    ralu 4319
    exact fin _ 2 (by simp [sbpf, hpc]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem]) (by decide)
      (by simp [sbpf]) (by simp only [c1, c2, c3, c4, c5, ite_true, ite_false]; exact (ite_eq_right c6).symm)
  ralu 4310
  rbr 4311 4317 c5 <;> simp only [ha, hb] at c5
  · ralu 4317
    rbr 4318 4320 c6 <;> simp only [ha, hb] at c6
    · exact fin _ 1 (by simp [sbpf, hpc]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem]) (by decide)
        (by simp [sbpf]) (by simp only [c1, c2, c3, c4, c5, ite_true, ite_false]; exact (ite_eq_left c6).symm)
    ralu 4319
    exact fin _ 2 (by simp [sbpf, hpc]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem]) (by decide)
      (by simp [sbpf]) (by simp only [c1, c2, c3, c4, c5, ite_true, ite_false]; exact (ite_eq_right c6).symm)
  rja 4312 4320
  exact fin _ 0 (by simp [sbpf, hpc]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem]) (by decide)
      (by simp [sbpf]) (by simp only [c1, c2, c3, c4, c5, ite_true, ite_false])

/-- `f64 * f64` (pc 5118 only calls 5120). -/
theorem fmul_spec {m : Machine} (st : Called 5118 F fr rest M stk m) (hF : F + 12288 ≤ stk.size)
    (hz : stk.size ≤ 2 ^ 32)
    (k : ∀ m', Returned F fr rest M stk m' → m'.getReg 0 = leaf 5120 (m.getReg 1) (m.getReg 2) →
      Runs f invoke m' e Q) : Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := st
  rcall 5118 5120
  refine leaf_spec f invoke start_5120 (called_of_call (rest := fr :: rest) hfr hmem hr10 (by omega))
    (by rw [Nat.add_assoc]; exact hF) hz ?_
  rintro m1 ⟨p1, p2, -, -, -, -, -, s1, p3, p4⟩ v
  have hpc : m1.pc = 5119 := p1
  refine Always.ret hpc (i5119 f) p2 (k _ ⟨rfl, rfl, by simp [sbpf], by simp [sbpf], by simp [sbpf],
    by simp [sbpf], by simp [sbpf], s1, p3, p4.mono (by omega)⟩ ?_)
  rw [show ∀ x : Machine, (x.setPc (fr.pc + 1)).getReg 0 = x.getReg 0 from fun _ => rfl]
  simp only [sbpf]
  simpa [sbpf] using v

end

/-- `Rent::minimum_balance`: `(n + 128) * lpby`, doubled if the threshold is
the float 2.0, else multiplied by it as floats and converted back, where a
value above the largest float below 2^64 saturates and a negative value or
NaN gives 0. Only for products below 2^64: the program panics on others. -/
def minBalance (lpby thr n : U64) : U64 :=
  if thr = 0x4000000000000000 then ((n + 128) * lpby) <<< 1
  else
    let p := leaf 5120 thr (leaf 5010 ((n + 128) * lpby) 0)
    if cmpIdx p 0x43efffffffffffff = 2 then 0xffffffffffffffff
    else if cmpIdx p 0 = 1 ∨ cmpIdx p 0 = 2 then leaf 5074 p 0 else 0

/-- With mainnet's current rent parameters (2575 lamports per byte, threshold
1.0, read on 2026-12-12) a 144-byte vault must keep 700,400 lamports. -/
theorem minBalance_live : minBalance 2575 0x3ff0000000000000 144 = 700400 := by decide +kernel

/-- With the former parameters (3480 lamports per byte, threshold 2.0). -/
theorem minBalance_former : minBalance 3480 0x4000000000000000 144 = 1893120 := by decide +kernel

section
variable (f : FeatureSet) (invoke : Invoker) {F : Nat} {fr : Frame} {rest : List Frame} {M : Memory}
  {stk : ByteArray} {e : InvokeCtx} {Q : Machine → InvokeCtx → Prop}

theorem cmpIdx_lt (a b : U64) : cmpIdx a b < 4 := by unfold cmpIdx; repeat' split
                                                     all_goals decide

/-- Inside the function: frame, memory and the caller's stack as at entry. -/
structure Inside (pc F : Nat) (fr : Frame) (rest : List Frame) (M : Memory) (stk : ByteArray)
    (m : Machine) : Prop where
  pc : m.pc = pc
  frames : m.frames = fr :: rest
  r10 : (m.getReg 10).toNat = 0x200000000 + (F + 4096)
  mem : ∃ s, m.mem = onStack M s ∧ Below F stk s

/-- After a call at `pc` that returned. -/
theorem Returned.inside {pc : Nat} {m0 m1 : Machine} {s : ByteArray}
    (h : Returned (F + 4096) (frameOf m0 pc) (fr :: rest) M s m1) (b : Below F stk s)
    (h10 : (m0.getReg 10).toNat = 0x200000000 + (F + 4096)) :
    Inside (pc + 1) F fr rest M stk m1 := by
  obtain ⟨s1, h1, h2⟩ := h.mem
  exact ⟨h.pc, h.frames, by rw [h.r10]; exact h10, s1, h1, b.trans (h2.mono (by omega))⟩

theorem rent_panic {m : Machine} (hpc : m.pc = 3692) : Runs f invoke m e Q := by
  rcall 3692 4135
  rcall 4135 4132
  exact run_abort f invoke (by simp [sbpf])

/-- pc 3691: the exit. -/
theorem rent_exit {m : Machine} (h : Inside 3691 F fr rest M stk m)
    (k : ∀ m', Returned F fr rest M stk m' → m'.getReg 0 = m.getReg 0 → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, -, s1, h1, h2⟩ := h
  exact Always.ret hpc (i3691 f) hfr (k _ ⟨rfl, rfl, by simp [sbpf], by simp [sbpf], by simp [sbpf],
    by simp [sbpf], by simp [sbpf], s1, h1, h2⟩ (by simp [sbpf]))

/-- pc 3652 to 3663: the product fits 64 bits, or the program panics; the
threshold 2.0 is a shift. -/
theorem rent_a {m : Machine} {x thr : U64} (h : Inside 3652 F fr rest M stk m)
    (r6 : m.getReg 6 = thr) (hx : m.getReg 1 = 0 → m.getReg 0 = x)
    (two : thr = 0x4000000000000000 → ∀ m', Inside 3691 F fr rest M stk m' → m'.getReg 0 = x <<< 1 →
      Runs f invoke m' e Q)
    (other : thr ≠ 0x4000000000000000 → ∀ m', Inside 3664 F fr rest M stk m' → m'.getReg 0 = x →
      m'.getReg 6 = thr → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, s1, hmem, b1⟩ := h
  ralu 3652
  rbr 3653 3655 c1
  · ralu 3655
    rlddw 3656 3657 0x4000000000000000
    rbr 3658 3663 c2
    · rjt 3663 3692
      exact rent_panic f invoke (by simp [sbpf])
    · rjt 3659 3692
      exact rent_panic f invoke (by simp [sbpf])
  have c1 : m.getReg 1 = 0 := by simpa using c1
  have hx := hx c1
  ralus 3654 3655
  rlddw 3656 3657 0x4000000000000000
  rbr 3658 3663 c2
  · rw [r6] at c2
    rjf 3663
    exact other c2 _ ⟨by simp [sbpf], by simp [sbpf, hfr], by simpa [sbpf] using hr10, s1,
      by simp [sbpf, hmem], b1⟩ (by simp [sbpf, hx]) (by simp [sbpf, r6])
  · rw [r6] at c2
    rjf 3659
    rbr 3660 3692 c3
    · exact rent_panic f invoke (by simp [sbpf])
    ralu 3661
    rja 3662 3691
    exact two (by simpa using c2) _ ⟨by simp [sbpf], by simp [sbpf, hfr], by simpa [sbpf] using hr10,
      s1, by simp [sbpf, hmem], b1⟩ (by simp [sbpf, hx])

/-- `leaf_spec1` with the argument and the result named. -/
theorem leaf_named {pc : Nat} (start : goes pc 2 401 = true) {m : Machine} {x y : U64}
    (hy : leaf pc x 0 = y) (hx : m.getReg 1 = x) (st : Called pc F fr rest M stk m)
    (hF : F + 8192 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32)
    (k : ∀ m', Returned F fr rest M stk m' → m'.getReg 0 = y → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  subst hx; subst hy
  exact leaf_spec1 f invoke start st hF hz k

/-- `fmul_spec` with the arguments and the result named. -/
theorem fmul_named {m : Machine} {a b y : U64} (hy : leaf 5120 a b = y) (ha : m.getReg 1 = a)
    (hb : m.getReg 2 = b) (st : Called 5118 F fr rest M stk m) (hF : F + 12288 ≤ stk.size)
    (hz : stk.size ≤ 2 ^ 32)
    (k : ∀ m', Returned F fr rest M stk m' → m'.getReg 0 = y → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  subst ha; subst hb; subst hy
  exact fmul_spec f invoke st hF hz k

/-- pc 3664 to 3672: multiply as floats, convert back. The intermediate
values are variables, so that no kernel has to unfold `leaf` on them. -/
theorem rent_b_named {m : Machine} {x thr y1 y2 y3 : U64} (hy1 : leaf 5010 x 0 = y1)
    (hy2 : leaf 5120 thr y1 = y2) (hy3 : leaf 5074 y2 0 = y3) (h : Inside 3664 F fr rest M stk m)
    (hF : F + 16384 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32)
    (r0 : m.getReg 0 = x) (r6 : m.getReg 6 = thr)
    (k : ∀ m', Inside 3672 F fr rest M stk m' → m'.getReg 6 = y2 → m'.getReg 0 = y3 → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, s1, hmem, b1⟩ := h
  have z1 := b1.1
  have hF1 : F + 4096 + 8192 ≤ s1.size := by rw [Nat.add_assoc, z1]; omega
  ralu 3664
  rcall 3665 5010
  refine leaf_named f invoke start_5010 hy1 (by simp [sbpf, r0]) (called_of_call (rest := fr :: rest) (F := F + 4096)
    (by simp [sbpf, hfr]) (by simp [sbpf, hmem]; rfl) (by simp [sbpf]; exact hr10) (by omega))
    hF1 (by omega) ?_
  intro m1 rt v
  have q6 := rt.r6
  simp [sbpf, r6, frameOf] at q6
  obtain ⟨hpc1, hfr1, hr101, s2, hmem1, b2⟩ := rt.inside b1 (by simp [sbpf]; exact hr10)
  clear rt hpc hfr hr10 hmem r0 r6
  have hpc := hpc1; have z2 := b2.1
  have hF2 : F + 4096 + 12288 ≤ s2.size := by rw [Nat.add_assoc, z2]; omega
  ralus 3666 3667
  rcall 3668 5118
  refine fmul_named f invoke hy2 (by simp [sbpf, q6]) (by simp [sbpf, v]) (called_of_call (rest := fr :: rest) (F := F + 4096)
    (by simp [sbpf, hfr1]) (by simp [sbpf, hmem1]; rfl) (by simp [sbpf]; exact hr101) (by omega))
    hF2 (by omega) ?_
  intro m2 rt v2
  obtain ⟨hpc2, hfr2, hr102, s3, hmem2, b3⟩ := rt.inside b2 (by simp [sbpf]; exact hr101)
  clear rt hpc hfr1 hr101 hmem1 q6 hpc1
  have hpc := hpc2; have z3 := b3.1
  have hF3 : F + 4096 + 8192 ≤ s3.size := by rw [Nat.add_assoc, z3]; omega
  ralus 3669 3670
  rcall 3671 5074
  refine leaf_named f invoke start_5074 hy3 (by simp [sbpf, v2]) (called_of_call (rest := fr :: rest) (F := F + 4096)
    (by simp [sbpf, hfr2]) (by simp [sbpf, hmem2]; rfl) (by simp [sbpf]; exact hr102) (by omega))
    hF3 (by omega) ?_
  intro m3 rt v3
  have q6 := rt.r6
  simp [sbpf, v2, frameOf] at q6
  exact k m3 (rt.inside b3 (by simp [sbpf]; exact hr102)) q6 v3

theorem rent_b {m : Machine} {x thr : U64} (h : Inside 3664 F fr rest M stk m)
    (hF : F + 16384 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32)
    (r0 : m.getReg 0 = x) (r6 : m.getReg 6 = thr)
    (k : ∀ m', Inside 3672 F fr rest M stk m' → m'.getReg 6 = leaf 5120 thr (leaf 5010 x 0) →
      m'.getReg 0 = leaf 5074 (leaf 5120 thr (leaf 5010 x 0)) 0 → Runs f invoke m' e Q) :
    Runs f invoke m e Q :=
  rent_b_named f invoke rfl rfl rfl h hF hz r0 r6 k

/-- The low 32 bits, sign-extended. -/
def sext (x : U64) : U64 := ((x <<< 32).toInt64 >>> (32 : U64).toInt64).toUInt64

/-- The sign of a comparison result. -/
theorem cmpOf_ext (a b : U64) :
    ((sext (cmpOf (cmpIdx a b))).toInt64 < (0 : Int64) ↔ ¬ (cmpIdx a b = 1 ∨ cmpIdx a b = 2)) ∧
    ((0 : Int64) < (sext (cmpOf (cmpIdx a b))).toInt64 ↔ cmpIdx a b = 2) := by
  have h := cmpIdx_lt a b
  generalize cmpIdx a b = i at *
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide

/-- pc 3672 to 3691: out-of-range floats. -/
theorem rent_c {m : Machine} {p v : U64} (h : Inside 3672 F fr rest M stk m) (hc : Constants M)
    (hF : F + 16384 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32) (r6 : m.getReg 6 = p) (r0 : m.getReg 0 = v)
    (k : ∀ m', Inside 3691 F fr rest M stk m' → m'.getReg 0 =
      (if cmpIdx p 0x43efffffffffffff = 2 then 0xffffffffffffffff
       else if cmpIdx p 0 = 1 ∨ cmpIdx p 0 = 2 then v else 0) → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, s1, hmem, b1⟩ := h
  have z1 := b1.1
  ralus 3672 3673 3674 3675
  rcall 3676 5371
  refine cmp_spec_5371 f invoke (called_of_call (rest := fr :: rest) (F := F + 4096)
    (by simp [sbpf, hfr]) (by simp [sbpf, hmem]; rfl) (by simp [sbpf]; exact hr10) (by omega)) hc ?_
  intro m1 rt w
  have q6 := rt.r6
  have q7 := rt.r7
  have q8 := rt.r8
  simp [sbpf, r6, r0, frameOf] at q6 q7 q8 w
  obtain ⟨hpc1, hfr1, hr101, s2, hmem1, b2⟩ := rt.inside b1 (by simp [sbpf]; exact hr10)
  clear rt hpc hfr hr10 hmem r0 r6
  have hpc := hpc1; have z2 := b2.1
  obtain ⟨e1, -⟩ := cmpOf_ext p 0
  have tail : ∀ m2 : Machine, m2.pc = 3681 → m2.frames = fr :: rest → m2.getReg 10 = m1.getReg 10 →
      m2.mem = onStack M s2 → m2.getReg 6 = p →
      m2.getReg 8 = (if cmpIdx p 0 = 1 ∨ cmpIdx p 0 = 2 then v else 0) → Runs f invoke m2 e Q := by
    intro m2 hpc hfr h10 hmem q6 q8
    ralu 3681
    rlddw 3682 3683 0x43efffffffffffff
    rcall 3684 4294
    refine cmp_spec_4294 f invoke (called_of_call (rest := fr :: rest) (F := F + 4096)
      (by simp [sbpf, hfr]) (by simp [sbpf, hmem]; rfl) (by simp [sbpf, h10]; exact hr101) (by omega))
      hc ?_
    intro m3 rt w
    have q8' := rt.r8
    simp [sbpf, q6, frameOf] at w q8'
    obtain ⟨hpc3, hfr3, hr103, s3, hmem3, b3⟩ := rt.inside b2 (by simp [sbpf, h10]; exact hr101)
    clear hpc
    have hpc := hpc3
    obtain ⟨-, e2⟩ := cmpOf_ext p 0x43efffffffffffff
    ralus 3685 3686
    refine Always.reg (v := sext (m3.getReg 0)) (pc := 3687) (by simp [sbpf, hpc]) (i3687 f) exec_arsh64
      (by simp [sbpf, sext, Operand.sx]; try rfl) ?_
    ralu 3688
    rbr 3689 3691 c
    · rw [w] at c
      exact k _ ⟨by simp [sbpf], by simp [sbpf, hfr3], by simpa [sbpf] using hr103, s3,
        by simp [sbpf, hmem3], b3⟩ (by rw [ite_eq_left (e2.mp c)]; simp [sbpf])
    · rw [w] at c
      ralu 3690
      exact k _ ⟨by simp [sbpf, hpc], by simp [sbpf, hfr3], by simpa [sbpf] using hr103, s3,
        by simp [sbpf, hmem3], b3⟩ (by
          rw [ite_eq_right (fun x => c (e2.mpr x))]; simp [sbpf]; exact q8'.trans q8)
  ralu 3677
  refine Always.reg (v := sext (m1.getReg 0)) (pc := 3678) (by simp [sbpf, hpc]) (i3678 f) exec_arsh64
    (by simp [sbpf, sext, Operand.sx]; try rfl) ?_
  rbr 3679 3681 c
  · rw [w] at c
    exact tail _ (by simp [sbpf]) (by simp [sbpf, hfr1]) (by simp [sbpf]) (by simp [sbpf, hmem1])
      (by simp [sbpf, q6]) (by rw [ite_eq_right (e1.mp c)]; simp [sbpf, q8])
  · rw [w] at c
    ralu 3680
    exact tail _ (by simp [sbpf, hpc]) (by simp [sbpf, hfr1]) (by simp [sbpf]) (by simp [sbpf, hmem1])
      (by simp [sbpf, q6]) (by
        rw [ite_eq_left (Decidable.not_not.mp (fun x => c (e1.mpr x)))]; simp [sbpf, q7])

theorem min_balance_spec {m : Machine} (st : Called 3644 F fr rest M stk m) (hc : Constants M)
    (hF : F + 16384 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32)
    (k : ∀ m', Returned F fr rest M stk m' →
      m'.getReg 0 = minBalance (m.getReg 1) (m.getReg 2) (m.getReg 3) → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := st
  generalize h1 : m.getReg 1 = lp at *
  generalize h2 : m.getReg 2 = thr at *
  generalize h3 : m.getReg 3 = n at *
  ralus 3644 3645 3646 3647 3648 3649 3650
  rcall 3651 4251
  refine Always.of_reaches (mul_spec f (called_of_call (rest := fr :: rest) (by simp [sbpf, hfr])
    (by simp [sbpf, hmem]; rfl) (by simp [sbpf]; exact hr10) (by omega)) (by omega) hz) ?_
  rintro m1 ⟨rt, hx⟩
  have r6 := rt.r6
  simp [sbpf, h2, frameOf] at r6
  simp [sbpf, h1, h3] at hx
  have l0 := (m1.getReg 0).toNat_lt
  refine rent_a f invoke (x := (n + 128) * lp) (thr := thr) (rt.inside (Below.refl F stk)
    (by simp [sbpf]; exact hr10)) r6 (fun c => ?_) (fun c m2 i2 v2 => ?_) (fun c m2 i2 v2 r62 => ?_)
  · rw [c] at hx
    refine UInt64.toNat_inj.mp ?_
    have w : (n.toNat + 128) % 18446744073709551616 = (n + 128).toNat := by
      rw [UInt64.toNat_add]; rfl
    rw [w, show (0 : U64).toNat = 0 from rfl] at hx
    rw [UInt64.toNat_mul]
    generalize (n + 128).toNat * lp.toNat = y at *
    omega
  · refine rent_exit f invoke i2 fun m' r v => k m' r ?_
    rw [v, v2, minBalance, ite_eq_left c]
  · refine rent_b f invoke i2 hF hz v2 r62 fun m3 i3 w6 w0 => ?_
    refine rent_c f invoke i3 hc hF hz w6 w0 fun m4 i4 w => ?_
    refine rent_exit f invoke i4 fun m' r v => k m' r ?_
    rw [v, w, minBalance, ite_eq_right c]

end

end BytecodeProofs.Zappos01
