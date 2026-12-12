-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Zappos01.Calls
import BytecodeProofs.Zappos01.Settle

/-!
# ZAPPOS01: the functions the settle checks call

Each theorem has the form "if every return of the function leads on to
`Q`, then so does calling it". What the function returns is the hypothesis
of that continuation.
-/

namespace BytecodeProofs.Zappos01
open Svm Svm.Sys

section
variable (f : FeatureSet) (invoke : Invoker) {F : Nat} {fr : Frame} {rest : List Frame} {M : Memory}
  {stk : ByteArray} {e : InvokeCtx} {Q : Machine → InvokeCtx → Prop}

/-! ## Comparing public keys -/

/-- pc 4234: `memcmp` on 32 bytes. -/
theorem cmp_spec {m : Machine} {x y : Nat} (st : Called 4234 F fr rest M stk m)
    (hF : F + 4096 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32)
    (h1 : Src (prog f).memCfg M stk F (m.getReg 1).toNat 32 x)
    (h2 : Src (prog f).memCfg M stk F (m.getReg 2).toNat 32 y) (h3 : (m.getReg 3).toNat = 32)
    (k : ∀ m', Returned F fr rest M stk m' → (m'.getReg 0 <<< 32 >>> 32 = 0 ↔ x = y) →
      Runs f invoke m' e Q) : Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := st
  refine Always.stack_store (gaps f) (s := F) (pc := 4234) hpc (i4234 f) hmem (by show F + 4 ≤ _; omega)
    hz (by uint_omega) ?_
  simp only [MemSz.bytes]
  generalize hv : (Operand.sx (.imm 0) m).toNat = v0
  have b1 : Below F stk (storeLE stk F v0 4) := (Below.refl F stk).store _ _ (Nat.le_refl _)
  have z1 : (storeLE stk F v0 4).size = stk.size := by simp
  generalize storeLE stk F v0 4 = s1 at b1 z1 ⊢
  ralus 4235 4236
  refine run_memcmp f invoke (M := M) (stk := s1) (s := F) (x := x) (y := y) (by simp [sbpf, hpc])
    (by simp [sbpf]) (by simpa [sbpf] using h1 _ b1) (by simpa [sbpf] using h2 _ b1)
    (by simpa [sbpf] using h3) (by uint_omega) (by omega) (by omega) ?_
  rintro m1 s2 sp hcmp ⟨hpc, hfr1, -, hregs, hm1⟩
  have b2 : Below F stk s2 := b1.trans (sp.below (Nat.le_refl _))
  have hr10' : (m1.getReg 10).toNat = 0x200000000 + (F + 4096) := by
    rw [hregs 10 (by decide)]; simp only [sbpf]; simpa [sbpf] using hr10
  have hfr1 : m1.frames = fr :: rest := by rw [hfr1]; simp [sbpf, hfr]
  clear hregs
  refine Always.stack_load (gaps f) (s := F) (pc := 4238) hpc (i4238 f) hm1
    (by show F + 4 ≤ _; have := b2.1; omega) (by have := b2.1; omega) (by uint_omega) rfl ?_
  obtain ⟨w, hw⟩ : ∃ w, loadLE64 s2 F MemSz.w.bytes = w := ⟨_, rfl⟩
  rw [hw]
  ralu 4239
  refine Always.reg (pc := 4240) (by simp [sbpf, hpc]) (i4240 f) exec_arsh64 rfl ?_
  refine Always.ret (pc := 4241) (by simp [sbpf, hpc]) (i4241 f) (fr := fr) (rest := rest)
    (by simp [sbpf, hfr1]) ?_
  refine k _ ?_ ?_
  · constructor
    case mem => exact ⟨s2, by simp [sbpf, hm1], b2⟩
    all_goals simp [sbpf]
  · rw [← hcmp]
    have hlt := loadLE_lt s2 F 4
    have e1 : w.toNat = loadLE s2 F 4 := by rw [← hw]; exact loadLE64_toNat _ _ _ (by decide)
    have e2 := sext_lsh w
    have e3 := toNat_lo32 w
    have e4 : (w <<< 32 >>> 32 = 0) ↔ loadLE s2 F 4 = 0 := by
      rw [← UInt64.toNat_inj, e3, e1]; simp only [UInt64.reduceToNat]; omega
    rw [← e4, ← e2]
    simp [sbpf, Operand.sx]

/-- **pc 3840: 32-byte `==`.** -/
theorem eq_spec {m : Machine} {x y : Nat} (st : Called 3840 F fr rest M stk m)
    (hF : F + 8192 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32)
    (h1 : Src (prog f).memCfg M stk F (m.getReg 1).toNat 32 x)
    (h2 : Src (prog f).memCfg M stk F (m.getReg 2).toNat 32 y)
    (k : ∀ m', Returned F fr rest M stk m' → m'.getReg 0 = flag (x = y) → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := st
  ralu 3840
  refine Always.call (pc := 3841) (t := 4234) (version f) (by simp [sbpf, hpc]) (i3841 f) (by decide)
    (text_size f (by decide)) ?_
  refine cmp_spec f invoke (F := F + 4096) (x := x) (y := y) (M := M) (stk := stk)
    (called_of_call (rest := fr :: rest) (by simp [sbpf, hfr]) (by simp [sbpf, hmem])
      (by simp [sbpf]; exact hr10) (by omega)) (by omega) hz ?_ ?_ ?_ ?_
  · simpa [sbpf] using h1.below (Below.refl _ _) (by omega)
  · simpa [sbpf] using h2.below (Below.refl _ _) (by omega)
  · simp [sbpf]
  rintro m1 ⟨hpc, hfr1, -, -, -, -, -, s1, hm1, hb1⟩ hr
  simp only [frameOf] at hpc
  obtain ⟨W, hW⟩ : ∃ W, m1.getReg 0 <<< 32 >>> 32 = W := ⟨_, rfl⟩
  rw [hW] at hr
  ralus 3842 3843
  refine Always.reg (v := W) (pc := 3844) (by simp [sbpf, hpc]) (i3844 f) exec_rsh64
    (by simp [sbpf, Operand.sx]; exact hW) ?_
  ralu 3845
  have fin : ∀ m2 : Machine, m2.pc = 3848 → m2.frames = fr :: rest → m2.mem = onStack M s1 →
      m2.getReg 0 = flag (x = y) → Runs f invoke m2 e Q := by
    intro m2 hpc hf hm h0
    refine Always.ret (pc := 3848) hpc (i3848 f) hf ?_
    refine k _ ?_ (by simpa [sbpf] using h0)
    constructor
    case mem => exact ⟨s1, by simp [sbpf, hm], hb1.mono (by omega)⟩
    all_goals simp [sbpf]
  by_cases c : x = y
  · have z := hr.mpr c
    subst z
    rjt 3846 3848
    exact fin _ (by simp [sbpf]) (by simp [sbpf, hfr1]) (by simp [sbpf, hm1]) (by simp [sbpf, flag, c])
  · have z : W.toNat ≠ 0 := fun h => c (hr.mp (UInt64.toNat_inj.mp h))
    rjf 3846
    ralu 3847
    exact fin _ (by simp -failIfUnchanged [sbpf, hpc]) (by simp [sbpf, hfr1]) (by simp [sbpf, hm1]) (by simp [sbpf, flag, c])

/-- **pc 3849: 32-byte `==`, second copy.** -/
theorem eq_spec2 {m : Machine} {x y : Nat} (st : Called 3849 F fr rest M stk m)
    (hF : F + 8192 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32)
    (h1 : Src (prog f).memCfg M stk F (m.getReg 1).toNat 32 x)
    (h2 : Src (prog f).memCfg M stk F (m.getReg 2).toNat 32 y)
    (k : ∀ m', Returned F fr rest M stk m' → m'.getReg 0 = flag (x = y) → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := st
  ralu 3849
  refine Always.call (pc := 3850) (t := 4234) (version f) (by simp [sbpf, hpc]) (i3850 f) (by decide)
    (text_size f (by decide)) ?_
  refine cmp_spec f invoke (F := F + 4096) (x := x) (y := y) (M := M) (stk := stk)
    (called_of_call (rest := fr :: rest) (by simp [sbpf, hfr]) (by simp [sbpf, hmem])
      (by simp [sbpf]; exact hr10) (by omega)) (by omega) hz ?_ ?_ ?_ ?_
  · simpa [sbpf] using h1.below (Below.refl _ _) (by omega)
  · simpa [sbpf] using h2.below (Below.refl _ _) (by omega)
  · simp [sbpf]
  rintro m1 ⟨hpc, hfr1, -, -, -, -, -, s1, hm1, hb1⟩ hr
  simp only [frameOf] at hpc
  obtain ⟨W, hW⟩ : ∃ W, m1.getReg 0 <<< 32 >>> 32 = W := ⟨_, rfl⟩
  rw [hW] at hr
  ralus 3851 3852
  refine Always.reg (v := W) (pc := 3853) (by simp [sbpf, hpc]) (i3853 f) exec_rsh64
    (by simp [sbpf, Operand.sx]; exact hW) ?_
  ralu 3854
  have fin : ∀ m2 : Machine, m2.pc = 3857 → m2.frames = fr :: rest → m2.mem = onStack M s1 →
      m2.getReg 0 = flag (x = y) → Runs f invoke m2 e Q := by
    intro m2 hpc hf hm h0
    refine Always.ret (pc := 3857) hpc (i3857 f) hf ?_
    refine k _ ?_ (by simpa [sbpf] using h0)
    constructor
    case mem => exact ⟨s1, by simp [sbpf, hm], hb1.mono (by omega)⟩
    all_goals simp [sbpf]
  by_cases c : x = y
  · have z := hr.mpr c
    subst z
    rjt 3855 3857
    exact fin _ (by simp [sbpf]) (by simp [sbpf, hfr1]) (by simp [sbpf, hm1]) (by simp [sbpf, flag, c])
  · have z : W.toNat ≠ 0 := fun h => c (hr.mp (UInt64.toNat_inj.mp h))
    rjf 3855
    ralu 3856
    exact fin _ (by simp -failIfUnchanged [sbpf, hpc]) (by simp [sbpf, hfr1]) (by simp [sbpf, hm1]) (by simp [sbpf, flag, c])

/-- **pc 3878: 32-byte `!=`.** -/
theorem ne_spec {m : Machine} {x y : Nat} (st : Called 3878 F fr rest M stk m)
    (hF : F + 8192 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32)
    (h1 : Src (prog f).memCfg M stk F (m.getReg 1).toNat 32 x)
    (h2 : Src (prog f).memCfg M stk F (m.getReg 2).toNat 32 y)
    (k : ∀ m', Returned F fr rest M stk m' → m'.getReg 0 = flag (x ≠ y) → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := st
  ralu 3878
  refine Always.call (pc := 3879) (t := 4234) (version f) (by simp [sbpf, hpc]) (i3879 f) (by decide)
    (text_size f (by decide)) ?_
  refine cmp_spec f invoke (F := F + 4096) (x := x) (y := y) (M := M) (stk := stk)
    (called_of_call (rest := fr :: rest) (by simp [sbpf, hfr]) (by simp [sbpf, hmem])
      (by simp [sbpf]; exact hr10) (by omega)) (by omega) hz ?_ ?_ ?_ ?_
  · simpa [sbpf] using h1.below (Below.refl _ _) (by omega)
  · simpa [sbpf] using h2.below (Below.refl _ _) (by omega)
  · simp [sbpf]
  rintro m1 ⟨hpc, hfr1, -, -, -, -, -, s1, hm1, hb1⟩ hr
  simp only [frameOf] at hpc
  obtain ⟨W, hW⟩ : ∃ W, m1.getReg 0 <<< 32 >>> 32 = W := ⟨_, rfl⟩
  rw [hW] at hr
  ralus 3880 3881
  refine Always.reg (v := W) (pc := 3882) (by simp [sbpf, hpc]) (i3882 f) exec_rsh64
    (by simp [sbpf, Operand.sx]; exact hW) ?_
  ralu 3883
  have fin : ∀ m2 : Machine, m2.pc = 3886 → m2.frames = fr :: rest → m2.mem = onStack M s1 →
      m2.getReg 0 = flag (x ≠ y) → Runs f invoke m2 e Q := by
    intro m2 hpc hf hm h0
    refine Always.ret (pc := 3886) hpc (i3886 f) hf ?_
    refine k _ ?_ (by simpa [sbpf] using h0)
    constructor
    case mem => exact ⟨s1, by simp [sbpf, hm], hb1.mono (by omega)⟩
    all_goals simp [sbpf]
  by_cases c : x = y
  · have z := hr.mpr c
    subst z
    rjf 3884
    ralu 3885
    exact fin _ (by simp [sbpf, hpc]) (by simp [sbpf, hfr1]) (by simp [sbpf, hm1]) (by simp [sbpf, flag, c])
  · have z : W.toNat ≠ 0 := fun h => c (hr.mp (UInt64.toNat_inj.mp h))
    rjt 3884 3886
    exact fin _ (by simp [sbpf]) (by simp [sbpf, hfr1]) (by simp [sbpf, hm1]) (by simp [sbpf, flag, c])

/-! ## Finding a program address -/

/-- **pc 3814: `find_program_address` with one seed.** The result buffer at
`G` holds a tag byte, the address and the bump. -/
theorem find_spec {m : Machine} {G sp sl sv pid : Nat} (st : Called 3814 F fr rest M stk m)
    (hF : F + 4096 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32) (hG : G + 34 ≤ F)
    (h1 : (m.getReg 1).toNat = 0x200000000 + G)
    (h2 : Src (prog f).memCfg M stk F (m.getReg 2).toNat 16 (sp + 256 ^ 8 * sl))
    (hsp : sp < 256 ^ 8) (hl : sl ≠ 0) (hv : Src (prog f).memCfg M stk F sp sl sv)
    (h3 : (m.getReg 3).toNat = 1) (h4 : Src (prog f).memCfg M stk F (m.getReg 4).toNat 32 pid)
    (k : ∀ m' stk', Back fr rest (onStack M stk') m' → Kept G 34 F stk stk' →
      (loadLE stk' G 1 = 0 ∨ ∃ pidB seedB addr, pidB.size = 32 ∧ loadLE pidB 0 32 = pid ∧
        seedB.size = sl ∧ loadLE seedB 0 sl = sv ∧ IsPda pidB #[seedB] addr ∧
        loadLE stk' (G + 1) 32 = loadLE addr 0 32) → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := st
  ralus 3814 3815
  rss 3816 F
  generalize hv0 : UInt64.toNat _ = v0
  have b1 : Below F stk (storeLE stk F v0 1) := (Below.refl F stk).store _ _ (Nat.le_refl _)
  generalize storeLE stk F v0 1 = s1 at b1 ⊢
  ralus 3817 3818 3819 3820 3821 3822 3823
  have hz1 := b1.1
  refine run_find_pda f invoke (M := M) (stk := s1) (t := F) (sp := sp) (sl := sl) (sv := sv) (pid := pid)
    (by simp [sbpf, hpc]) rfl (by simpa [sbpf] using h2 _ b1) (by simp [sbpf, h3]) hsp hl (hv _ b1)
    (by simpa [sbpf] using h4 _ b1) (by uint_omega) (by uint_omega) (by omega) (by omega) ?_ ?_
  · rintro m1 ⟨hpc1, hfr1, h0, hregs, hmem1⟩
    have r6 : (m1.getReg 6).toNat = 0x200000000 + G := by
      rw [hregs 6 (by decide)]; simpa [sbpf] using h1
    have hfr1 : m1.frames = fr :: rest := by rw [hfr1]; simp [sbpf, hfr]
    clear hregs hpc hmem
    have hpc := hpc1; have hmem := hmem1
    have h0 : (m1.getReg 0).toNat = 1 := by rw [h0]; rfl
    ralu 3825
    rjt 3826 3838
    rss 3838 G
    refine Always.ret (pc := 3839) (by simp [sbpf]) (i3839 f) (fr := fr) (rest := rest)
      (by simp [sbpf, hfr1]) ?_
    refine k _ (storeLE s1 G 0 1) ?_ ((Kept.of_below b1).store _ _ (by omega)) (Or.inl ?_)
    · constructor <;> simp [sbpf]
    · rw [loadLE_storeLE_self _ _ _ _ (by omega) (by decide)]
  · rintro m1 s2 pidB seedB addr q1 q2 q3 q4 q5 sp2 q6 ⟨hpc1, hfr1, h0, hregs, hmem1⟩
    have r6 : (m1.getReg 6).toNat = 0x200000000 + G := by
      rw [hregs 6 (by decide)]; simpa [sbpf] using h1
    have r10 : (m1.getReg 10).toNat = 0x200000000 + (F + 4096) := by
      rw [hregs 10 (by decide)]; simpa [sbpf] using hr10
    have hfr1 : m1.frames = fr :: rest := by rw [hfr1]; simp [sbpf, hfr]
    clear hregs hpc hmem hr10
    have hpc := hpc1; have hmem := hmem1
    have hz2 := sp2.size
    have b2 : Kept G 34 F stk s2 := Kept.of_below (b1.trans (sp2.below (Nat.le_refl _)))
    have h0 : (m1.getReg 0).toNat = 0 := by rw [h0]; rfl
    ralu 3825
    rjf 3826
    rsl 3827 (F + 25) v3 e3
    rss 3828 (G + 25)
    rsl 3829 (F + 17) v2 e2
    rss 3830 (G + 17)
    rsl 3831 (F + 9) v1 e1
    rss 3832 (G + 9)
    rsl 3833 (F + 1) v4 e4
    rss 3834 (G + 1)
    rsl 3835 F v5 e5
    rss 3836 (G + 33)
    ralu 3837
    rss 3838 G
    refine Always.ret (pc := 3839) (by simp [sbpf, hpc]) (i3839 f) (fr := fr) (rest := rest)
      (by simp [sbpf, hfr1]) ?_
    past_stores at e2
    past_stores at e1
    past_stores at e4
    refine k _ _ ⟨by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf],
      by simp [sbpf], by simp [sbpf], rfl⟩ ?_ (Or.inr ⟨pidB, seedB, addr, q1, q2, q3, q4, q5, ?_⟩)
    · repeat (refine Kept.store ?_ _ _ (by omega))
      exact b2
    · rw [← q6]
      apply words32 <;> simp -failIfUnchanged only [Nat.add_assoc, Nat.reduceAdd] <;> past_stores <;> assumption

/-! ## The config account -/

/-- **pc 12: `assert_config_pda`.** It returns Ok (26) only if the account
belongs to the program and sits at the program address of `"cfg"`. -/
theorem config_spec {m : Machine} {b : ByteArray} {c pid : Nat} (st : Called 12 F fr rest M stk m)
    (hro : Constants M) (hF : F + 12288 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32)
    (hw : RWin M b c 88) (hc : c + 88 ≤ 2 ^ 32)
    (h1 : Src (prog f).memCfg M stk F (m.getReg 1).toNat 32 pid)
    (h2 : (m.getReg 2).toNat = 0x400000000 + c)
    (k : ∀ m', Returned F fr rest M stk m' →
      (m'.getReg 0 = 17 ∨ m'.getReg 0 = 13 ∨
        (m'.getReg 0 = 26 ∧ ownerAt b c = pid ∧ CfgPda pid (keyAt b c))) → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := st
  have hF' : F + 4096 + 8192 ≤ stk.size := by rw [Nat.add_assoc]; exact hF
  ralus 12 13 14 15 16
  rcall 17 3840
  refine eq_spec f invoke (F := F + 4096) (x := ownerAt b c) (y := pid) (M := M) (stk := stk)
    (called_of_call (rest := fr :: rest) (by simp [sbpf, hfr]) (by simp [sbpf, hmem])
      (by simp [sbpf]; exact hr10) (by omega)) hF' hz ?_ ?_ ?_
  · have e : (m.getReg 2 + 40).toNat = 0x400000000 + (c + 40) := by uint_omega
    have := Src.data (cfg := (prog f).memCfg) (stk := stk) (F := F + 4096)
      (hw.sub (o' := c + 40) (k' := 32) (by omega) (by omega) (by omega)) (by omega)
    rw [← e] at this
    simpa [sbpf] using this
  · simpa [sbpf] using h1.below (Below.refl _ _) (by omega)
  rintro m1 ⟨hpc, hfr1, r6, r7, -, -, r10, s1, hmem, hb1⟩ hr
  simp [frameOf, sbpf] at hpc r6 r7 r10
  rw [← r10] at hr10
  have hz1 := hb1.1
  have key := hw.sub (o' := c + 8) (k' := 32) (by omega) (by omega) (by omega)
  have q1 : Src (prog f).memCfg M s1 F (m1.getReg 7).toNat 32 pid := by
    rw [r7]; exact h1.below (hb1.mono (by omega)) (Nat.le_refl _)
  have q2 : (m1.getReg 6).toNat = 0x400000000 + c := by rw [r6]; exact h2
  have hb1 : Below F stk s1 := hb1.mono (by omega)
  clear h1 h2 r6 r7 r10 hw
  ralus 18 19
  by_cases own : ¬ ownerAt b c = pid
  · have z : (m1.getReg 0).toNat = 0 := by rw [hr]; simp [flag, own]
    rjt 20 53
    refine Always.ret (pc := 53) (by simp [sbpf]) (i53 f) (fr := fr) (rest := rest)
      (by simp [sbpf, hfr1]) ?_
    refine k _ ⟨by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf],
      by simp [sbpf], by simp [sbpf], s1, by simp [sbpf, hmem], hb1⟩ (Or.inl (by simp [sbpf]))
  have own := Decidable.not_not.mp own
  have z : (m1.getReg 0).toNat = 1 := by rw [hr]; simp [flag, own]
  rjf 20
  ralus 21 22
  rlddw 23 24 344
  ralus 25 26
  rcall 27 3814
  refine find_spec f invoke (F := F + 4096) (G := F) (sp := 8) (sl := 3) (sv := 0x676663) (pid := pid)
    (M := M) (stk := s1)
    (called_of_call (rest := fr :: rest) (by simp [sbpf, hfr1]) (by simp [sbpf, hmem])
      (by simp [sbpf]; exact hr10) (by omega)) (by omega) (by omega) (by omega) (by uint_omega) ?_
    (by decide) (by decide) ?_ (by simp [sbpf]) ?_ ?_
  · have := Src.const (f := f) (stk := s1) (F := F + 4096) (a := 344) (k := 16)
      (x := 8 + 256 ^ 8 * 3) hro (by decide) (by decide) (by decide +kernel)
    simpa [sbpf] using this
  · exact Src.const hro (by decide) (by decide) (by decide +kernel)
  · simpa [sbpf] using q1.below (Below.refl _ _) (by omega)
  rintro m2 s2 ⟨hpc, hfr2, r6, r7, -, -, r10, hmem⟩ hb2 res
  simp [frameOf, sbpf] at hpc r6 r7 r10
  rw [← r10] at hr10
  rw [← r6] at q2
  have hz2 := hb2.size
  have hb2 : Below F stk s2 := hb1.trans (hb2.below (by omega))
  clear r6 r7 r10 q1 z hr hfr1
  rsl 28 F v0 e0
  rcases res with res | ⟨pidB, seedB, addr, a1, a2, a3, a4, a5, a6⟩
  · rjt 29 54
    rcall 54 4132
    exact run_abort f invoke (by simp [sbpf])
  by_cases v00 : v0.toNat = 0
  · rjt 29 54
    rcall 54 4132
    exact run_abort f invoke (by simp [sbpf])
  rjf 29
  rsl 30 (F + 33) t0 g0
  rss 31 (F + 72)
  rsl 32 (F + 25) t1 g1
  rss 33 (F + 64)
  rsl 34 (F + 17) t2 g2
  rss 35 (F + 56)
  rsl 36 (F + 9) t3 g3
  rss 37 (F + 48)
  rsl 38 (F + 1) t4 g4
  rss 39 (F + 40)
  rss 40 (F + 24)
  rss 41 (F + 16)
  rss 42 (F + 8)
  rss 43 F
  past_stores at g1
  past_stores at g2
  past_stores at g3
  past_stores at g4
  generalize h3 : storeLE _ F t4.toNat 8 = s3
  have hb3 : Below F stk s3 := by
    rw [← h3]
    repeat (refine Below.store ?_ _ _ (by omega))
    exact hb2
  have adr : loadLE s3 F 32 = loadLE addr 0 32 := by
    rw [← a6, ← h3]
    apply words32 <;> simp -failIfUnchanged only [Nat.add_assoc, Nat.reduceAdd] <;> past_stores <;>
      assumption
  have hz3 : s3.size = stk.size := hb3.1
  clear h3 g0 g1 g2 g3 g4 e0 v00 a6
  ralus 44 45 46 47
  rcall 48 3878
  refine ne_spec f invoke (F := F + 4096) (x := keyAt b c) (y := loadLE s3 F 32) (M := M) (stk := s3)
    (called_of_call (rest := fr :: rest) (by simp [sbpf, hfr2]) (by simp [sbpf])
      (by simp [sbpf]; exact hr10) (by omega)) (by rw [hz3]; exact hF') (by omega) ?_ ?_ ?_
  · have e1 : (m2.getReg 6 + 8).toNat = 0x400000000 + (c + 8) := by uint_omega
    have := Src.data (cfg := (prog f).memCfg) (stk := s3) (F := F + 4096) key (by omega)
    rw [← e1] at this
    simpa [sbpf] using this
  · have e1 : (m2.getReg 10 + 0xfffffffffffff000).toNat = 0x200000000 + F := by uint_omega
    have := Src.stack (cfg := (prog f).memCfg) (gaps f) (M := M) (stk := s3) (F := F + 4096) (s := F)
      (k := 32) (by omega) (by omega) (by omega)
    rw [← e1] at this
    simpa [sbpf] using this
  rintro m3 ⟨hpc, hfr3, -, -, -, -, r10, s4, hmem, hb4⟩ hr
  simp [frameOf] at hpc
  have hb4 : Below F stk s4 := hb3.trans (hb4.mono (by omega))
  ralus 49 50
  by_cases same : keyAt b c = loadLE s3 F 32
  · have z : (m3.getReg 0).toNat = 0 := by rw [hr]; simp [flag, same]
    rjf 51
    ralu 52
    refine Always.ret (pc := 53) (by simp [sbpf, hpc]) (i53 f) (fr := fr) (rest := rest)
      (by simp [sbpf, hfr3]) ?_
    refine k _ ⟨by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf],
      by simp [sbpf], by simp [sbpf], s4, by simp [sbpf, hmem], hb4⟩
      (Or.inr (Or.inr ⟨by simp [sbpf], own, pidB, seedB, addr, a1, a2, a3, a4, a5, ?_⟩))
    rw [same, adr]
  · have z : (m3.getReg 0).toNat = 1 := by rw [hr]; simp [flag, same]
    rjt 51 53
    refine Always.ret (pc := 53) (by simp [sbpf]) (i53 f) (fr := fr) (rest := rest)
      (by simp [sbpf, hfr3]) ?_
    refine k _ ⟨by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf],
      by simp [sbpf], by simp [sbpf], s4, by simp [sbpf, hmem], hb4⟩ (Or.inr (Or.inl (by simp [sbpf])))

/-! ## Who may call -/

/-- **pc 3520: `is_authorized_keeper`.** -/
theorem keeper_spec {m : Machine} {b : ByteArray} {d len key : Nat}
    (st : Called 3520 F fr rest M stk m) (hro : Constants M) (hF : F + 12288 ≤ stk.size)
    (hz : stk.size ≤ 2 ^ 32) (hw : RWin M b d 176) (hd : d + 176 ≤ 2 ^ 32)
    (h1 : (m.getReg 1).toNat = 0x400000000 + d) (h2 : (m.getReg 2).toNat = len) (hl : 176 ≤ len)
    (h3 : Src (prog f).memCfg M stk F (m.getReg 3).toNat 32 key)
    (k : ∀ m', Returned F fr rest M stk m' → m'.getReg 0 = flag (Keeper b d key) →
      Runs f invoke m' e Q) : Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := st
  have hF' : F + 4096 + 8192 ≤ stk.size := by rw [Nat.add_assoc]; exact hF
  have fin : ∀ (m9 : Machine) (s9 : ByteArray), m9.pc = 3548 → m9.frames = fr :: rest →
      m9.mem = onStack M s9 → Below F stk s9 → m9.getReg 9 = flag (Keeper b d key) →
      Runs f invoke m9 e Q := by
    intro m9 s9 hpc hf hm hb h9
    ralu 3548
    refine Always.ret (pc := 3549) (by simp [sbpf, hpc]) (i3549 f) (fr := fr) (rest := rest)
      (by simp [sbpf, hf]) ?_
    exact k _ ⟨by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf],
      by simp [sbpf], by simp [sbpf], s9, by simp [sbpf, hm], hb⟩ (by simpa [sbpf] using h9)
  ralus 3520 3521 3522 3523
  rlddw 3524 3525 104
  rcall 3526 3840
  refine eq_spec f invoke (F := F + 4096) (x := key) (y := 0) (M := M) (stk := stk)
    (called_of_call (rest := fr :: rest) (by simp [sbpf, hfr]) (by simp [sbpf, hmem])
      (by simp [sbpf]; exact hr10) (by omega)) hF' hz ?_ ?_ ?_
  · simpa [sbpf] using h3.below (Below.refl _ _) (by omega)
  · have := Src.const (f := f) (stk := stk) (F := F + 4096) (a := 104) (k := 32)
      (x := 0) hro (by decide) (by decide) (by decide +kernel)
    simpa [sbpf] using this
  rintro m1 ⟨hpc, hfr1, r6, r7, r8, -, r10, s1, hmem, hb1⟩ hr
  simp [frameOf, sbpf] at hpc r6 r7 r8 r10
  rw [← r10] at hr10; rw [← r8] at h1; rw [← r6] at h2
  have hz1 := hb1.1
  have h3 : Src (prog f).memCfg M s1 F (m1.getReg 7).toNat 32 key := by
    rw [r7]; exact h3.below (hb1.mono (by omega)) (Nat.le_refl _)
  have hb1 : Below F stk s1 := hb1.mono (by omega)
  clear r6 r7 r8 r10
  ralu 3527
  by_cases zero : key = 0
  · have z : (m1.getReg 0).toNat = 1 := by rw [hr]; simp [flag, zero]
    rjt 3528 3548
    exact fin _ s1 (by simp [sbpf]) (by simp [sbpf, hfr1]) (by simp [sbpf, hmem]) hb1
      (by simp [sbpf, flag, Keeper, zero])
  have z : (m1.getReg 0).toNat = 0 := by rw [hr]; simp [flag, zero]
  rjf 3528
  rjf 3529
  ralus 3530 3531 3532
  rcall 3533 3849
  refine eq_spec2 f invoke (F := F + 4096) (x := loadLE b (d + 40) 32) (y := key) (M := M) (stk := s1)
    (called_of_call (rest := fr :: rest) (by simp [sbpf, hfr1]) (by simp [sbpf, hmem])
      (by simp [sbpf]; exact hr10) (by omega)) (by rw [hz1]; exact hF') (by omega) ?_ ?_ ?_
  · have e1 : (m1.getReg 8 + 40).toNat = 0x400000000 + (d + 40) := by uint_omega
    have := Src.data (cfg := (prog f).memCfg) (stk := s1) (F := F + 4096)
      (hw.sub (o' := d + 40) (k' := 32) (by omega) (by omega) (by omega)) (by omega)
    rw [← e1] at this
    simpa [sbpf] using this
  · simpa [sbpf] using h3.below (Below.refl _ _) (by omega)
  clear z hr hpc
  rintro m2 ⟨hpc, hfr2, r6, r7, r8, r9, r10, s2, hmem, hb2⟩ hr
  simp [frameOf, sbpf] at hpc r6 r7 r8 r9 r10
  rw [← r10] at hr10; rw [← r8] at h1; rw [← r6] at h2
  have hz2 := hb2.1.trans hz1
  have h3 : Src (prog f).memCfg M s2 F (m2.getReg 7).toNat 32 key := by
    rw [r7]; exact h3.below (hb2.mono (by omega)) (Nat.le_refl _)
  have hb2 : Below F stk s2 := hb1.trans (hb2.mono (by omega))
  clear r6 r7 r8 r9 r10
  ralu 3534
  by_cases c1 : loadLE b (d + 40) 32 = key
  · have z : (m2.getReg 0).toNat = 1 := by rw [hr]; simp [flag, c1]
    rjt 3535 3548
    exact fin _ s2 (by simp [sbpf]) (by simp [sbpf, hfr2]) (by simp [sbpf, hmem]) hb2
      (by simp [sbpf, flag, Keeper, zero, c1])
  have z : (m2.getReg 0).toNat = 0 := by rw [hr]; simp [flag, c1]
  rjf 3535
  rjf 3536
  ralus 3537 3538 3539
  rcall 3540 3849
  refine eq_spec2 f invoke (F := F + 4096) (x := loadLE b (d + 72) 32) (y := key) (M := M) (stk := s2)
    (called_of_call (rest := fr :: rest) (by simp [sbpf, hfr2]) (by simp [sbpf, hmem])
      (by simp [sbpf]; exact hr10) (by omega)) (by rw [hz2]; exact hF') (by omega) ?_ ?_ ?_
  · have e1 : (m2.getReg 8 + 72).toNat = 0x400000000 + (d + 72) := by uint_omega
    have := Src.data (cfg := (prog f).memCfg) (stk := s2) (F := F + 4096)
      (hw.sub (o' := d + 72) (k' := 32) (by omega) (by omega) (by omega)) (by omega)
    rw [← e1] at this
    simpa [sbpf] using this
  · simpa [sbpf] using h3.below (Below.refl _ _) (by omega)
  clear z hr hpc
  rintro m3 ⟨hpc, hfr3, r6, r7, r8, r9, r10, s3, hmem, hb3⟩ hr
  simp [frameOf, sbpf] at hpc r6 r7 r8 r9 r10
  rw [← r10] at hr10; rw [← r8] at h1; rw [← r6] at h2
  have hz3 := hb3.1.trans hz2
  have h3 : Src (prog f).memCfg M s3 F (m3.getReg 7).toNat 32 key := by
    rw [r7]; exact h3.below (hb3.mono (by omega)) (Nat.le_refl _)
  have hb3 : Below F stk s3 := hb2.trans (hb3.mono (by omega))
  clear r6 r7 r8 r10
  by_cases c2 : loadLE b (d + 72) 32 = key
  · have z : (m3.getReg 0).toNat = 1 := by rw [hr]; simp [flag, c2]
    rjt 3541 3548
    exact fin _ s3 (by simp [sbpf]) (by simp [sbpf, hfr3]) (by simp [sbpf, hmem]) hb3
      (by simp [sbpf, flag, Keeper, zero, c2, r9])
  have z : (m3.getReg 0).toNat = 0 := by rw [hr]; simp [flag, c2]
  rjf 3541
  rjf 3542
  clear r9
  ralus 3543 3544 3545
  rcall 3546 3849
  refine eq_spec2 f invoke (F := F + 4096) (x := loadLE b (d + 104) 32) (y := key) (M := M) (stk := s3)
    (called_of_call (rest := fr :: rest) (by simp [sbpf, hfr3]) (by simp [sbpf, hmem])
      (by simp [sbpf]; exact hr10) (by omega)) (by rw [hz3]; exact hF') (by omega) ?_ ?_ ?_
  · have e1 : (m3.getReg 8 + 104).toNat = 0x400000000 + (d + 104) := by uint_omega
    have := Src.data (cfg := (prog f).memCfg) (stk := s3) (F := F + 4096)
      (hw.sub (o' := d + 104) (k' := 32) (by omega) (by omega) (by omega)) (by omega)
    rw [← e1] at this
    simpa [sbpf] using this
  · simpa [sbpf] using h3.below (Below.refl _ _) (by omega)
  clear z hr hpc
  rintro m4 ⟨hpc, hfr4, r6, r7, r8, r9, r10, s4, hmem, hb4⟩ hr
  simp [frameOf, sbpf] at hpc r6 r7 r8 r9 r10
  have hb4 : Below F stk s4 := hb3.trans (hb4.mono (by omega))
  ralu 3547
  refine fin _ s4 (by simp [sbpf, hpc]) (by simp [sbpf, hfr4]) (by simp [sbpf, hmem]) hb4 ?_
  simp [sbpf, hr, flag, Keeper, zero, Ne.symm c1, Ne.symm c2, eq_comm]

/-- **pc 3560: `assert_caller_allowed`.** Ok (26) if the caller is the owner,
or the vault is not locked and the caller is a configured keeper; else 7. -/
theorem caller_spec {m : Machine} {b : ByteArray} {d len key owner lock : Nat}
    (st : Called 3560 F fr rest M stk m) (hro : Constants M) (hF : F + 16384 ≤ stk.size)
    (hz : stk.size ≤ 2 ^ 32) (hw : RWin M b d 176) (hd : d + 176 ≤ 2 ^ 32)
    (h1 : (m.getReg 1).toNat = 0x400000000 + d) (h2 : (m.getReg 2).toNat = len) (hl : 176 ≤ len)
    (h3 : Src (prog f).memCfg M stk F (m.getReg 3).toNat 32 key)
    (h4 : Src (prog f).memCfg M stk F (m.getReg 4).toNat 32 owner)
    (h5 : (m.getReg 5).toNat = lock)
    (k : ∀ m', Returned F fr rest M stk m' →
      (m'.getReg 0 = 7 ∨ (m'.getReg 0 = 26 ∧ (key = owner ∨ (lock = 0 ∧ Keeper b d key)))) →
      Runs f invoke m' e Q) : Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := st
  have hF1 : F + 4096 + 8192 ≤ stk.size := by rw [Nat.add_assoc]; omega
  have hF2 : F + 4096 + 12288 ≤ stk.size := by rw [Nat.add_assoc]; exact hF
  have fin : ∀ (m9 : Machine) (s9 : ByteArray), m9.pc = 3581 → m9.frames = fr :: rest →
      m9.mem = onStack M s9 → Below F stk s9 →
      (m9.getReg 0 = 7 ∨ (m9.getReg 0 = 26 ∧ (key = owner ∨ (lock = 0 ∧ Keeper b d key)))) →
      Runs f invoke m9 e Q := by
    intro m9 s9 hpc hf hm hb h0
    refine Always.ret (pc := 3581) hpc (i3581 f) hf ?_
    exact k _ ⟨by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf],
      by simp [sbpf], by simp [sbpf], s9, by simp [sbpf, hm], hb⟩ (by simpa [sbpf] using h0)
  ralus 3560 3561 3562 3563 3564 3565
  rcall 3566 3840
  refine eq_spec f invoke (F := F + 4096) (x := key) (y := owner) (M := M) (stk := stk)
    (called_of_call (rest := fr :: rest) (by simp [sbpf, hfr]) (by simp [sbpf, hmem])
      (by simp [sbpf]; exact hr10) (by omega)) hF1 hz ?_ ?_ ?_
  · simpa [sbpf] using h3.below (Below.refl _ _) (by omega)
  · simpa [sbpf] using h4.below (Below.refl _ _) (by omega)
  rintro m1 ⟨hpc, hfr1, r6, r7, r8, r9, r10, s1, hmem, hb1⟩ hr
  simp [frameOf, sbpf] at hpc r6 r7 r8 r9 r10
  rw [← r10] at hr10; rw [← r8] at h1; rw [← r7] at h2; rw [← r9] at h5
  have hz1 := hb1.1
  have h3 : Src (prog f).memCfg M s1 F (m1.getReg 6).toNat 32 key := by
    rw [r6]; exact h3.below (hb1.mono (by omega)) (Nat.le_refl _)
  have hb1 : Below F stk s1 := hb1.mono (by omega)
  clear r6 r7 r8 r9 r10 h4
  ralus 3567 3568
  by_cases own : key = owner
  · have z : (m1.getReg 0).toNat = 1 := by rw [hr]; simp [flag, own]
    rjt 3569 3571
    have step : ∀ (m9 : Machine), m9.pc = 3571 → m9.frames = fr :: rest → m9.mem = onStack M s1 →
        m9.getReg 0 = 26 → (m9.getReg 1).toNat = 1 → Runs f invoke m9 e Q := by
      intro m9 hpc hf hm h0 h1
      refine Always.branch hpc (i3571 f) (t := 3581) (by decide) (fun _ => ?_) (fun _ => ?_)
      · exact fin _ s1 (by simp [sbpf]) (by simp [sbpf, hf]) (by simp [sbpf, hm]) hb1
          (Or.inr ⟨by simp [sbpf, h0], Or.inl own⟩)
      · rjt 3572 3581
        exact fin _ s1 (by simp [sbpf]) (by simp [sbpf, hf]) (by simp [sbpf, hm]) hb1
          (Or.inr ⟨by simp [sbpf, h0], Or.inl own⟩)
    exact step _ (by simp [sbpf]) (by simp [sbpf, hfr1]) (by simp [sbpf, hmem]) (by simp [sbpf])
      (by simp [sbpf, z])
  have z : (m1.getReg 0).toNat = 0 := by rw [hr]; simp [flag, own]
  rjf 3569
  ralu 3570
  by_cases hk : ¬ lock = 0
  · rjt 3571 3581
    exact fin _ s1 (by simp [sbpf]) (by simp [sbpf, hfr1]) (by simp [sbpf, hmem]) hb1
      (Or.inl (by simp [sbpf]))
  have hk := Decidable.not_not.mp hk
  rjf 3571
  rjf 3572
  ralus 3573 3574 3575
  rcall 3576 3520
  refine keeper_spec f invoke (F := F + 4096) (b := b) (d := d) (len := len) (key := key) (M := M)
    (stk := s1) (called_of_call (rest := fr :: rest) (by simp [sbpf, hfr1]) (by simp [sbpf, hmem])
      (by simp [sbpf]; exact hr10) (by omega)) hro (by rw [hz1]; exact hF2) (by omega) hw hd
    (by simp [sbpf, h1]) (by simp [sbpf, h2]) hl ?_ ?_
  · simpa [sbpf] using h3.below (Below.refl _ _) (by omega)
  clear z hr hpc
  rintro m2 ⟨hpc, hfr2, -, -, -, -, -, s2, hmem, hb2⟩ hr
  simp [frameOf] at hpc
  have hb2 : Below F stk s2 := hb1.trans (hb2.mono (by omega))
  ralus 3577 3578
  by_cases kp : Keeper b d key
  · have z : (m2.getReg 0).toNat = 1 := by rw [hr]; simp [flag, kp]
    rjt 3579 3581
    exact fin _ s2 (by simp [sbpf]) (by simp [sbpf, hfr2]) (by simp [sbpf, hmem]) hb2
      (Or.inr ⟨by simp [sbpf], Or.inr ⟨hk, kp⟩⟩)
  · have z : (m2.getReg 0).toNat = 0 := by rw [hr]; simp [flag, kp]
    rjf 3579
    ralu 3580
    exact fin _ s2 (by simp [sbpf, hpc]) (by simp [sbpf, hfr2]) (by simp [sbpf, hmem]) hb2
      (Or.inl (by simp [sbpf]))

/-! ## The rent sysvar -/

/-- **pc 4197: `Rent::get`.** Success tag 0 at `G`, the sysvar's bytes at `G + 8`. -/
theorem rent_spec {m : Machine} {G : Nat} (st : Called 4197 F fr rest M stk m)
    (hF : F + 4096 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32) (hG : G + 32 ≤ F)
    (h1 : (m.getReg 1).toNat = 0x200000000 + G)
    (k : ∀ m' r stk', e.sysvars.rent = some r → Back fr rest (onStack M stk') m' →
      Kept G 32 F stk stk' → loadLE stk' G 4 = 0 → loadLE stk' (G + 8) 8 = loadLE (rentBytes r) 0 8 →
      loadLE stk' (G + 16) 8 = loadLE (rentBytes r) 8 8 → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := st
  ralus 4197 4198 4199
  refine run_rent f invoke (M := M) (stk := stk) (s := F) (by simp [sbpf, hpc]) (by simp [sbpf, hmem])
    (by uint_omega) (by omega) (by omega) ?_
  rintro m1 r s1 hr sp q ⟨hpc1, hfr1, h0, hregs, hmem1⟩
  have r6 : (m1.getReg 6).toNat = 0x200000000 + G := by
    rw [hregs 6 (by decide)]; simpa [sbpf] using h1
  have r10 : (m1.getReg 10).toNat = 0x200000000 + (F + 4096) := by
    rw [hregs 10 (by decide)]; simpa [sbpf] using hr10
  have hfr1 : m1.frames = fr :: rest := by rw [hfr1]; simp [sbpf, hfr]
  have h0 : (m1.getReg 0).toNat = 0 := by rw [h0]; rfl
  clear hregs hpc hmem hr10
  have hpc := hpc1; have hmem := hmem1
  have hz1 := sp.size
  have b1 : Kept G 32 F stk s1 := Kept.of_below (sp.below (Nat.le_refl _))
  have q0 := q 0 8 (by decide)
  have q1 := q 8 8 (by decide)
  rjt 4201 4218
  ralus 4218 4219
  rsl 4220 (F + 16) v2 e2
  rss 4221 (G + 24)
  rsl 4222 (F + 8) v1 e1
  rss 4223 (G + 16)
  rsl 4224 F v0 e0
  rss 4225 (G + 8)
  ralu 4226
  rja 4227 4232
  rss 4232 G
  refine Always.ret (pc := 4233) (by simp [sbpf]) (i4233 f) (fr := fr) (rest := rest)
    (by simp [sbpf, hfr1]) ?_
  past_stores at e1
  past_stores at e0
  refine k _ r _ hr ⟨by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf],
    by simp [sbpf], by simp [sbpf], rfl⟩ ?_ ?_ ?_ ?_
  · repeat (refine Kept.store ?_ _ _ (by omega))
    exact b1
  · rw [loadLE_storeLE_self _ _ _ _ (by simp only [storeLE_size]; omega) (by decide)]; rfl
  · past_stores; rw [e0, ← q0]; rfl
  · past_stores; rw [e1, ← q1]

/-! ## Borrowing account data -/

/-- Account memory while the record at `r` is borrowed once more. -/
abbrev lent (M : Memory) (b : ByteArray) (r : Nat) : Memory := put M r (byteAt b r + 1) 1
abbrev lentImg (b : ByteArray) (r : Nat) : ByteArray := storeLE b r (byteAt b r + 1) 1

theorem borrow_tail {m : Machine} {c : ByteArray} {G r : Nat} (hF : F + 4096 ≤ stk.size)
    (hz : stk.size ≤ 2 ^ 32) (hG : G + 32 ≤ F) (fit : r + 88 ≤ c.size) (small : c.size < 2 ^ 32)
    (hw : RWin M c r 88) (hpc : m.pc = 4146) (hfr : m.frames = fr :: rest)
    (hr10 : (m.getReg 10).toNat = 0x200000000 + (F + 4096)) (hmem : m.mem = onStack M stk)
    (h1 : (m.getReg 1).toNat = 0x200000000 + G) (h2 : (m.getReg 2).toNat = 0x400000000 + r)
    (k : ∀ m' stk', Back fr rest (onStack M stk') m' → Kept G 32 F stk stk' →
      loadLE stk' G 8 = 0x400000000 + (r + 88) →
      loadLE stk' (G + 8) 8 = u64At c (r + 80) → loadLE stk' (G + 16) 8 = 0x400000000 + r →
      loadLE stk' (G + 24) 1 = 0 → Runs f invoke m' e Q) : Runs f invoke m e Q := by
  rdl 4146 (r + 80) (hw.sub (o' := r + 80) (k' := 8) (by omega) (by omega) (by decide)) n en
  rss 4147 (G + 8)
  rss 4148 (G + 16)
  rss 4149 (G + 24)
  ralu 4150
  rja 4151 4154
  rss 4154 G
  refine Always.ret (pc := 4155) (by simp [sbpf]) (i4155 f) (fr := fr) (rest := rest)
    (by simp [sbpf, hfr]) ?_
  refine k _ _ ⟨by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf],
    by simp [sbpf], by simp [sbpf], rfl⟩ ?_ ?_ ?_ ?_ ?_
  · repeat (refine Kept.store ?_ _ _ (by omega))
    exact Kept.refl _ _ _ _
  · past_stores; uint_omega
  · past_stores; exact en
  · past_stores; exact h2
  · past_stores
    rw [loadLE_storeLE_self _ _ _ _ (by simp only [storeLE_size]; omega) (by decide)]; rfl

/-- **pc 4137: `AccountInfo::try_borrow_data`.** On success the borrow count
goes up by one and the buffer at `G` holds data pointer, length, pointer to
the borrow byte and the shift 0. -/
theorem borrow_spec {m : Machine} {b : ByteArray} {G r : Nat} (st : Called 4137 F fr rest M stk m)
    (hF : F + 4096 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32) (hG : G + 32 ≤ F)
    (hr : Rec M b r) (h1 : (m.getReg 1).toNat = 0x200000000 + G)
    (h2 : (m.getReg 2).toNat = 0x400000000 + r)
    (busy : ∀ m' stk', Back fr rest (onStack M stk') m' → Kept G 32 F stk stk' →
      loadLE stk' G 8 = 0 → loadLE stk' (G + 8) 4 = 11 → Runs f invoke m' e Q)
    (k : ∀ m' stk', Back fr rest (onStack (lent M b r) stk') m' → Kept G 32 F stk stk' →
      byteAt b r + 1 < 256 → loadLE stk' G 8 = 0x400000000 + (r + 88) →
      loadLE stk' (G + 8) 8 = u64At b (r + 80) → loadLE stk' (G + 16) 8 = 0x400000000 + r →
      loadLE stk' (G + 24) 1 = 0 → Runs f invoke m' e Q) : Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := st
  have hz' := hr.small
  have fit := hr.fit
  have h88 := hr.win.rwin
  have x256 : byteAt b r < 256 := loadLE_lt b r 1
  rdl 4137 r (h88.sub (o' := r) (k' := 1) (by omega) (by omega) (by decide)) x ex
  have ex : x.toNat = byteAt b r := ex
  have refused : ∀ m9 : Machine, m9.pc = 4152 → m9.frames = fr :: rest → m9.mem = onStack M stk →
      m9.getReg 1 = m.getReg 1 → Runs f invoke m9 e Q := by
    intro m9 hpc hf hmem e1
    rw [← e1] at h1
    rss 4152 (G + 8)
    ralu 4153
    rss 4154 G
    refine Always.ret (pc := 4155) (by simp [sbpf, hpc]) (i4155 f) (fr := fr) (rest := rest)
      (by simp [sbpf, hf]) ?_
    refine busy _ _ ⟨by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf],
      by simp [sbpf], by simp [sbpf], rfl⟩ ?_ ?_ ?_
    · repeat (refine Kept.store ?_ _ _ (by omega))
      exact Kept.refl _ _ _ _
    · rw [loadLE_storeLE_self _ _ _ _ (by simp only [storeLE_size]; omega) (by decide)]; rfl
    · past_stores
      rw [loadLE_storeLE_self _ _ _ _ (by omega) (by decide)]; rfl
  ralus 4138 4139
  by_cases c8 : ¬ (x.toNat &&& 8) = 0
  · rjt 4140 4152
    exact refused _ (by simp [sbpf]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem]) (by simp [sbpf])
  have c8 := Decidable.not_not.mp c8
  rjf 4140
  ralus 4141 4142
  by_cases c7 : (x.toNat &&& 7) = 7
  · rjt 4143 4152
    exact refused _ (by simp [sbpf]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem]) (by simp [sbpf])
  rjf 4143
  have lt : byteAt b r + 1 < 256 := by
    rcases Nat.lt_or_ge (byteAt b r + 1) 256 with h | h
    · exact h
    · have : x = 255 := UInt64.toNat_inj.mp (by rw [ex]; show byteAt b r = 255; omega)
      rw [this] at c7; exact absurd (by decide) c7
  clear refused
  ralu 4144
  rws 4145 r (hr.win.sub (o' := r) (k' := 1) (by omega) (by omega) (by decide))
  have ev : (x + 1).toNat = byteAt b r + 1 := by uint_omega
  simp only [sbpf, Operand.sx]
  rw [ev]
  have h88' : RWin (lent M b r) (lentImg b r) r 88 :=
    h88.put (h88.sub (by omega) (by omega) (by decide)) (by omega) _
  have same : u64At (lentImg b r) (r + 80) = u64At b (r + 80) :=
    loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega)
  exact borrow_tail f invoke (m := _) hF hz hG (c := lentImg b r) (by simp only [storeLE_size]; exact fit)
    (by simp only [storeLE_size]; exact hz') h88' (by simp [sbpf, hpc]) (by simp [sbpf, hfr])
    (by simpa [sbpf] using hr10) (by simp [sbpf]) (by simpa [sbpf] using h1) (by simpa [sbpf] using h2)
    fun m' stk' a1 a2 a3 a4 a5 a6 => k m' stk' a1 a2 lt a3 (a4.trans same) a5 a6

/-- Account memory `lent M b r` is account memory with a window on `lentImg b r`. -/
theorem drop_mem {b : ByteArray} {r : Nat} (hr : Rec M b r) :
    put (lent M b r) r (byteAt b r) 1 = M :=
  put_back (hr.win.rwin.sub (o' := r) (k' := 1) (by omega) (by omega) (by decide)) _

theorem drop_tail {m : Machine} {c : ByteArray} {r x : Nat} (small : r < 2 ^ 32)
    (hw : Win M c r 88) (hpc : m.pc = 0) (hfr : m.frames = fr :: rest) (hmem : m.mem = onStack M stk)
    (h1 : (m.getReg 1).toNat = 0x400000000 + r) (lo : m.getReg 2 &&& 255 = 0)
    (seen : byteAt c r = x + 1)
    (k : ∀ m' : Machine, m'.pc = fr.pc + 1 → m'.frames = rest → m'.getReg 6 = fr.r6 →
      m'.getReg 7 = fr.r7 → m'.getReg 8 = fr.r8 → m'.getReg 9 = fr.r9 → m'.getReg 10 = fr.r10 →
      m'.mem = onStack (put M r x 1) stk → Runs f invoke m' e Q) : Runs f invoke m e Q := by
  ralu 0
  rw [lo]
  rjf 1
  ralus 2 3 4 5
  rdl 6 r (hw.rwin.sub (o' := r) (k' := 1) (by omega) (by omega) (by decide)) y ey
  have ey : y.toNat = x + 1 := ey.trans seen
  rjf 7
  ralu 8
  rws 9 r (hw.sub (o' := r) (k' := 1) (by omega) (by omega) (by decide))
  have e1 : (1 : U64) <<< ((0 : U64) % 64) = 1 := by decide
  have ev : (y - 1).toNat = x := by have := y.toNat_lt; uint_omega
  simp only [sbpf, Operand.sx, e1]
  rw [ev]
  refine Always.ret (pc := 10) (by simp [sbpf, hpc]) (i10 f) (fr := fr) (rest := rest)
    (by simp [sbpf, hfr]) ?_
  exact k _ (by simp [sbpf]) (by simp [sbpf]) (by simp [sbpf]) (by simp [sbpf]) (by simp [sbpf])
    (by simp [sbpf]) (by simp [sbpf]) (by simp [sbpf])

/-- **pc 0: dropping the borrow** puts the borrow count back. -/
theorem drop_spec {m : Machine} {b : ByteArray} {r : Nat} (st : Called 0 F fr rest (lent M b r) stk m)
    (hr : Rec M b r) (lt : byteAt b r + 1 < 256) (h1 : (m.getReg 1).toNat = 0x400000000 + r)
    (h2 : (m.getReg 2).toNat % 256 = 0)
    (k : ∀ m', Returned F fr rest M stk m' → Runs f invoke m' e Q) : Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := st
  have small := hr.small
  have fit := hr.fit
  have hw := hr.win.put (hr.win.sub (o' := r) (k' := 1) (by omega) (by omega) (by decide)) (by decide)
    (by omega) (byteAt b r + 1)
  have back := drop_mem hr
  have lo : (m.getReg 2 &&& 255).toNat = 0 := by
    rw [UInt64.toNat_and]
    show _ &&& (2 ^ 8 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact h2
  have lo : m.getReg 2 &&& 255 = 0 := UInt64.toNat_inj.mp lo
  have seen : byteAt (lentImg b r) r = byteAt b r + 1 :=
    loadLE_storeLE_self _ _ _ _ (by omega) (by omega)
  refine drop_tail f invoke (m := m) (r := r) (c := lentImg b r) (by omega) hw hpc hfr hmem h1 lo seen ?_
  intro m' a1 a2 a3 a4 a5 a6 a7 hm
  rw [back] at hm
  exact k m' ⟨a1, a2, a3, a4, a5, a6, a7, stk, hm, Below.refl _ _⟩

end

end BytecodeProofs.Zappos01
