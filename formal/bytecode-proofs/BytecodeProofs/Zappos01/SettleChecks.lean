-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Zappos01.Helpers

/-!
# ZAPPOS01 `SettleSolToOwner`, the checks (pc 584 to 2459)

Entered after the signer check, with the caller's record in r9. Every path
either fails (the program exits with a nonzero value) or arrives at pc 2460,
where `Settle.lean` takes over, having established all of `Checked`.

The block is cut at its internal calls. Stack offsets are absolute: the
handler's frame is `[4096, 8192)`, callee frames start at 8192.
-/

namespace BytecodeProofs.Zappos01
open Svm Svm.Sys

section
variable (f : FeatureSet) (invoke : Invoker) {fr : Frame} {M : Memory} {stk : ByteArray}
  {e : InvokeCtx} {Q : Machine → InvokeCtx → Prop}

/-! ## Failing -/

/-- From the shared return (pc 1655) with one of the error indices the
checks use, the program exits with a nonzero value. -/
theorem refused {m : Machine} (hpc : m.pc = 1655) (hfr : m.frames = [fr]) (back : fr.pc = 4016)
    {code : Nat} (h5 : (m.getReg 5).toNat = code)
    (hc : code = 3 ∨ code = 7 ∨ code = 11 ∨ code = 13 ∨ code = 17)
    (bad : ∀ m' : Machine, m'.getReg 0 ≠ 0 → Q m' e) : Runs f invoke m e Q := by
  ralus 1655 1656
  refine Always.ret (pc := 1657) (by simp [sbpf, hpc]) (i1657 f) (fr := fr) (rest := [])
    (by simp [sbpf, hfr]) ?_
  have go : ∀ m1 : Machine, m1.pc = 4017 → m1.frames = [] → (m1.getReg 0).toNat = code →
      Runs f invoke m1 e Q := by
    clear hpc hfr h5
    intro m1 hpc hfr h0
    have hz : (m1.getReg 0 <<< 32 >>> 32).toNat = code := by
      rw [toNat_lo32, h0]; rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
    ralus 4017 4018 4019 4020
    simp only [UInt64.reduceMod]
    generalize m1.getReg 0 <<< 32 >>> 32 = Z at *
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rjt 4021 4023
      rjf 4023
      rjf 4024
      rjf 4025
      rjt 4026 4119
      rlddw 4119 4120 17179869184
      rja 4121 4022
      refine Always.of_exit (i := .exit) (by simpa [sbpf] using i4022 f) (by simp [exec, sbpf, hfr]; rfl) (bad _ ?_)
      simp [sbpf]
    · rjt 4021 4023
      rjf 4023
      rjf 4024
      rjf 4025
      rjf 4026
      rjf 4027
      rjf 4028
      rjf 4029
      rjt 4030 4116
      rlddw 4116 4117 34359738368
      rja 4118 4022
      refine Always.of_exit (i := .exit) (by simpa [sbpf] using i4022 f) (by simp [exec, sbpf, hfr]; rfl) (bad _ ?_)
      simp [sbpf]
    · rjt 4021 4023
      rjf 4023
      rjf 4024
      rjf 4025
      rjf 4026
      rjf 4027
      rjf 4028
      rjf 4029
      rjf 4030
      rjf 4031
      rjf 4032
      rjf 4033
      rjt 4034 4060
      rlddw 4060 4061 51539607552
      rja 4062 4022
      refine Always.of_exit (i := .exit) (by simpa [sbpf] using i4022 f) (by simp [exec, sbpf, hfr]; rfl) (bad _ ?_)
      simp [sbpf]
    · rjt 4021 4023
      rjf 4023
      rjf 4024
      rjf 4025
      rjf 4026
      rjf 4027
      rjf 4028
      rjf 4029
      rjf 4030
      rjf 4031
      rjf 4032
      rjf 4033
      rjf 4034
      rjf 4035
      rjt 4036 4092
      rlddw 4092 4093 60129542144
      rja 4094 4022
      refine Always.of_exit (i := .exit) (by simpa [sbpf] using i4022 f) (by simp [exec, sbpf, hfr]; rfl) (bad _ ?_)
      simp [sbpf]
    · rjt 4021 4023
      rjf 4023
      rjf 4024
      rjf 4025
      rjf 4026
      rjf 4027
      rjf 4028
      rjf 4029
      rjf 4030
      rjf 4031
      rjf 4032
      rjf 4033
      rjf 4034
      rjf 4035
      rjf 4036
      rjf 4037
      rjf 4038
      rjf 4039
      rjt 4040 4072
      rlddw 4072 4073 77309411328
      rja 4074 4022
      refine Always.of_exit (i := .exit) (by simpa [sbpf] using i4022 f) (by simp [exec, sbpf, hfr]; rfl) (bad _ ?_)
      simp [sbpf]
  exact go _ (by simp [sbpf, back]) (by simp [sbpf]) (by simpa [sbpf] using h5)

/-! ## The accounts as the block sees them -/

/-- A full account record at `r`: header writable, data readable. -/
structure Acct (M : Memory) (b : ByteArray) (r : Nat) : Prop where
  hdr : Rec M b r
  fit : r + 88 + lenAt b r ≤ b.size
  data : ∀ n, 0 < n → n ≤ lenAt b r → RWin M b (r + 88) n

/-- Writing the borrow byte of the record at `s` leaves header and data of
the record at `r` alone (apart from that byte itself). -/
def Away (b : ByteArray) (r s : Nat) : Prop := s = r ∨ s + 88 ≤ r ∨ r + 88 + lenAt b r ≤ s

/-- In the handler, between two calls. -/
structure Cut (pc : Nat) (fr : Frame) (M : Memory) (stk : ByteArray) (m : Machine) : Prop where
  pc : m.pc = pc
  frames : m.frames = [fr]
  r10 : (m.getReg 10).toNat = 0x200000000 + 8192
  mem : m.mem = onStack M stk

/-- The stack has room for the handler and its callees. -/
structure Big (stk : ByteArray) : Prop where
  lo : 32768 ≤ stk.size
  hi : stk.size ≤ 2 ^ 32

theorem Big.below {s : ByteArray} {F : Nat} (h : Big stk) (b : Below F stk s) : Big s :=
  ⟨by rw [b.1]; exact h.lo, by rw [b.1]; exact h.hi⟩

theorem Big.kept {s : ByteArray} {G w F : Nat} (h : Big stk) (b : Kept G w F stk s) : Big s :=
  ⟨by rw [b.size]; exact h.lo, by rw [b.size]; exact h.hi⟩

/-- pc 584 to 597: the wanted-close flag and `assert_config_pda`. -/
theorem check_config {m : Machine} {b : ByteArray} {c w p : Nat} (big : Big stk)
    (hro : Constants M) (cut : Cut 584 fr M stk m) (back : fr.pc = 4016) (hc : Rec M b c)
    (hw : RWin M b w 1) (w32 : w < 2 ^ 32) (h2 : (m.getReg 2).toNat = 0x400000000 + w)
    (h4 : (m.getReg 4).toNat = 0x200000000) (l8 : loadLE stk 8 8 = 0x400000000 + c)
    (lp : loadLE stk 5472 8 = 0x400000000 + p) (hp : RWin M b p 32) (p32 : p + 32 ≤ 2 ^ 32)
    (bad : ∀ m' : Machine, m'.getReg 0 ≠ 0 → Q m' e)
    (k : ∀ m' s, Cut 597 fr M s m' → Big s → Kept 5480 16 8192 stk s →
      loadLE s 5488 8 = byteAt b w → loadLE s 5480 8 = 0x400000000 + c →
      ownerAt b c = loadLE b p 32 → CfgPda (loadLE b p 32) (keyAt b c) →
      (m'.getReg 6).toNat = 0x400000000 + p →
      m'.getReg 7 = m.getReg 4 → m'.getReg 8 = m.getReg 8 → m'.getReg 9 = m.getReg 9 →
      Runs f invoke m' e Q) : Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := cut
  obtain ⟨lo, hi⟩ := big
  have fit := hc.fit
  have small := hc.small
  rdl 584 w hw x ex
  rss 585 5488
  rsl 586 8 y ey
  rsl 587 5472 z ez
  ralu 588
  rss 589 5480
  ralu 590
  past_stores at ey
  past_stores at ez
  rw [l8] at ey
  rw [lp] at ez
  generalize hs : storeLE (storeLE stk 5488 x.toNat 8) 5480 y.toNat 8 = s1
  have l1 : loadLE s1 5488 8 = byteAt b w := by rw [← hs]; past_stores; exact ex
  have l2 : loadLE s1 5480 8 = 0x400000000 + c := by rw [← hs]; past_stores; exact ey
  have kp : Kept 5480 16 8192 stk s1 := by
    rw [← hs]
    repeat (refine Kept.store ?_ _ _ (by omega))
    exact Kept.refl _ _ _ _
  have big1 : Big s1 := Big.kept ⟨lo, hi⟩ kp
  rcall 591 12
  refine config_spec f invoke (F := 8192) (c := c) (pid := loadLE b p 32) (M := M) (stk := s1) (b := b)
    (called_of_call (rest := [fr]) (by simp [sbpf, hfr]) (by simp [sbpf])
      (by simp [sbpf]; exact hr10) (by simp)) hro (by have := big1.lo; omega) big1.hi hc.win.rwin
      (by omega) ?_ (by simpa [sbpf] using ey) ?_
  · have := Src.data (cfg := (prog f).memCfg) (stk := s1) (F := 8192) hp (by omega)
    rw [← ez] at this
    simpa [sbpf] using this
  rintro m1 ⟨hpc, hfr1, r6, r7, r8, r9, r10, s2, hmem, hb⟩ hr
  simp [frameOf, sbpf] at hpc r6 r7 r8 r9 r10
  rw [← r10] at hr10
  have big2 := big1.below hb
  have fail : ∀ code : Nat, code = 17 ∨ code = 13 → (m1.getReg 0).toNat = code → Runs f invoke m1 e Q := by
    intro code hc h0
    have h0' := toNat_lo32 (m1.getReg 0)
    rw [h0, Nat.mod_eq_of_lt (by omega)] at h0'
    ralus 592 593 594 595
    simp only [UInt64.reduceMod]
    rjt 596 1655
    exact refused f invoke (by simp [sbpf]) (by simp [sbpf, hfr1]) back
      (by simpa [sbpf] using h0) (by omega) bad
  rcases hr with h0 | h0 | ⟨h0, own, pda⟩
  · exact fail 17 (Or.inl rfl) (by rw [h0]; rfl)
  · exact fail 13 (Or.inr rfl) (by rw [h0]; rfl)
  clear fail
  have h0' : (m1.getReg 0 <<< 32 >>> 32).toNat = 26 := by rw [h0]; decide
  ralus 592 593 594 595
  simp only [UInt64.reduceMod]
  rjf 596
  refine k _ s2 ⟨by simp [sbpf, hpc], by simp [sbpf, hfr1], by simpa [sbpf] using hr10, by simp [sbpf, hmem]⟩
    big2 (kp.trans (.of_below hb)) ((hb.2 _ _ (by decide)).trans l1) ((hb.2 _ _ (by decide)).trans l2)
    own pda ?_ ?_ ?_ ?_
  · simpa [sbpf, r6] using ez
  · simp [sbpf, r7]
  · simp [sbpf, r8]
  · simp [sbpf, r9]

/-- pc 597 to 604: the vault belongs to the program. -/
theorem check_vault_program {m : Machine} {b : ByteArray} {v p : Nat} (big : Big stk)
    (cut : Cut 597 fr M stk m) (back : fr.pc = 4016) (hv : Rec M b v)
    (hp : RWin M b p 32) (p32 : p + 32 ≤ 2 ^ 32) (h6 : (m.getReg 6).toNat = 0x400000000 + p)
    (h7 : (m.getReg 7).toNat = 0x200000000) (l16 : loadLE stk 16 8 = 0x400000000 + v)
    (bad : ∀ m' : Machine, m'.getReg 0 ≠ 0 → Q m' e)
    (k : ∀ m' s, Cut 604 fr M s m' → Big s → Kept 5496 8 8192 stk s →
      loadLE s 5496 8 = 0x200000000 → ownerAt b v = loadLE b p 32 →
      (m'.getReg 7).toNat = 0x400000000 + v → m'.getReg 8 = m.getReg 8 → m'.getReg 9 = m.getReg 9 →
      Runs f invoke m' e Q) : Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := cut
  obtain ⟨lo, hi⟩ := big
  have fit := hv.fit
  have small := hv.small
  rss 597 5496
  rsl 598 16 y ey
  past_stores at ey
  rw [l16] at ey
  generalize hs : storeLE stk 5496 (m.getReg 7).toNat 8 = s1
  have l1 : loadLE s1 5496 8 = 0x200000000 := by rw [← hs]; past_stores; exact h7
  have kp : Kept 5496 8 8192 stk s1 := by
    rw [← hs]; exact (Kept.refl _ _ _ _).store _ _ (by omega)
  have big1 : Big s1 := Big.kept ⟨lo, hi⟩ kp
  ralus 599 600 601
  rcall 602 3840
  refine eq_spec f invoke (F := 8192) (x := ownerAt b v) (y := loadLE b p 32) (M := M) (stk := s1)
    (called_of_call (rest := [fr]) (by simp [sbpf, hfr]) (by simp [sbpf])
      (by simp [sbpf]; exact hr10) (by simp)) (by have := big1.lo; omega) big1.hi ?_ ?_ ?_
  · have e1 : (y + 40).toNat = 0x400000000 + (v + 40) := by uint_omega
    have := Src.data (cfg := (prog f).memCfg) (stk := s1) (F := 8192)
      (hv.win.rwin.sub (o' := v + 40) (k' := 32) (by omega) (by omega) (by omega)) (by omega)
    rw [← e1] at this
    simpa [sbpf] using this
  · have := Src.data (cfg := (prog f).memCfg) (stk := s1) (F := 8192) hp (by omega)
    rw [← h6] at this
    simpa [sbpf] using this
  rintro m1 ⟨hpc, hfr1, r6, r7, r8, r9, r10, s2, hmem, hb⟩ hr
  simp [frameOf, sbpf] at hpc r6 r7 r8 r9 r10
  rw [← r10] at hr10
  have big2 := big1.below hb
  by_cases own : ownerAt b v = loadLE b p 32
  · have z : (m1.getReg 0).toNat = 1 := by rw [hr]; simp [flag, own]
    rjf 603
    refine k _ s2 ⟨by simp [sbpf, hpc], by simp [sbpf, hfr1], by simpa [sbpf] using hr10,
      by simp [sbpf, hmem]⟩ big2 (kp.trans (.of_below hb)) ((hb.2 _ _ (by decide)).trans l1) own ?_ ?_ ?_
    · simpa [sbpf, r7] using ey
    · simp [sbpf, r8]
    · simp [sbpf, r9]
  · have z : (m1.getReg 0).toNat = 0 := by rw [hr]; simp [flag, own]
    rjt 603 1654
    ralu 1654
    exact refused f invoke (by simp [sbpf]) (by simp [sbpf, hfr1]) back (code := 17)
      (by simp [sbpf]) (by omega) bad

/-- `"ZAPPOS01"`, the first eight bytes of a vault's data. -/
def vaultTag : Nat := 3544424506855539034

/-- pc 618 to 626: copy the stored owner. -/
theorem copy_owner {m : Machine} {b : ByteArray} {v : Nat} (big : Big stk)
    (cut : Cut 618 fr M stk m) (data : ∀ o j, 0 < j → o + j ≤ 144 → RWin M b (v + 88 + o) j)
    (small : v + 88 + 144 ≤ 2 ^ 32) (h3 : (m.getReg 3).toNat = 0x400000000 + (v + 88))
    (k : ∀ m' s, Cut 626 fr M s m' → Big s → Kept 4232 32 8192 stk s →
      loadLE s 4232 32 = loadLE b (v + 96) 32 → (∀ r : Reg, r ≠ 4 → m'.getReg r = m.getReg r) →
      Runs f invoke m' e Q) : Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := cut
  obtain ⟨lo, hi⟩ := big
  rdl 618 (v + 88 + 32) (data 32 8 (by decide) (by decide)) y0 d0
  rss 619 4256
  rdl 620 (v + 88 + 24) (data 24 8 (by decide) (by decide)) y1 d1
  rss 621 4248
  rdl 622 (v + 88 + 16) (data 16 8 (by decide) (by decide)) y2 d2
  rss 623 4240
  rdl 624 (v + 88 + 8) (data 8 8 (by decide) (by decide)) y3 d3
  rss 625 4232
  simp -failIfUnchanged only [Nat.add_assoc, Nat.reduceAdd] at d0 d1 d2 d3
  generalize hs : storeLE _ 4232 _ 8 = s1
  have o1 : loadLE s1 4232 32 = loadLE b (v + 96) 32 := by
    rw [← hs]; apply words32 <;> simp -failIfUnchanged only [Nat.add_assoc, Nat.reduceAdd] <;> past_stores <;> assumption
  have kp : Kept 4232 32 8192 stk s1 := by
    rw [← hs]
    repeat (refine Kept.store ?_ _ _ (by omega))
    exact Kept.refl _ _ _ _
  refine k _ s1 ⟨by simp [sbpf, hpc], by simp [sbpf, hfr], by simpa [sbpf] using hr10, by simp [sbpf]⟩
    (Big.kept ⟨lo, hi⟩ kp) kp o1 ?_
  intro r hr
  simp [sbpf, Machine.getReg_setReg_ne, Ne.symm hr]

/-- pc 626 to 634: copy the stored position. -/
theorem copy_position {m : Machine} {b : ByteArray} {v : Nat} (big : Big stk)
    (cut : Cut 626 fr M stk m) (data : ∀ o j, 0 < j → o + j ≤ 144 → RWin M b (v + 88 + o) j)
    (small : v + 88 + 144 ≤ 2 ^ 32) (h3 : (m.getReg 3).toNat = 0x400000000 + (v + 88))
    (k : ∀ m' s, Cut 634 fr M s m' → Big s → Kept 4192 32 8192 stk s →
      loadLE s 4192 32 = loadLE b (v + 128) 32 → (∀ r : Reg, r ≠ 4 → m'.getReg r = m.getReg r) →
      Runs f invoke m' e Q) : Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := cut
  obtain ⟨lo, hi⟩ := big
  rdl 626 (v + 88 + 64) (data 64 8 (by decide) (by decide)) y0 d0
  rss 627 4216
  rdl 628 (v + 88 + 56) (data 56 8 (by decide) (by decide)) y1 d1
  rss 629 4208
  rdl 630 (v + 88 + 48) (data 48 8 (by decide) (by decide)) y2 d2
  rss 631 4200
  rdl 632 (v + 88 + 40) (data 40 8 (by decide) (by decide)) y3 d3
  rss 633 4192
  simp -failIfUnchanged only [Nat.add_assoc, Nat.reduceAdd] at d0 d1 d2 d3
  generalize hs : storeLE _ 4192 _ 8 = s1
  have o1 : loadLE s1 4192 32 = loadLE b (v + 128) 32 := by
    rw [← hs]; apply words32 <;> simp -failIfUnchanged only [Nat.add_assoc, Nat.reduceAdd] <;> past_stores <;> assumption
  have kp : Kept 4192 32 8192 stk s1 := by
    rw [← hs]
    repeat (refine Kept.store ?_ _ _ (by omega))
    exact Kept.refl _ _ _ _
  refine k _ s1 ⟨by simp [sbpf, hpc], by simp [sbpf, hfr], by simpa [sbpf] using hr10, by simp [sbpf]⟩
    (Big.kept ⟨lo, hi⟩ kp) kp o1 ?_
  intro r hr
  simp [sbpf, Machine.getReg_setReg_ne, Ne.symm hr]

/-- pc 608 to 638 with the vault data borrowed: length, discriminator and
the stored fields, copied into locals. -/
theorem parse_vault {m : Machine} {b : ByteArray} {v n : Nat} (big : Big stk)
    (cut : Cut 608 fr M stk m) (data : ∀ j, 0 < j → j ≤ n → RWin M b (v + 88) j)
    (small : v + 88 + n ≤ 2 ^ 32)
    (g0 : loadLE stk 4360 8 = 0x400000000 + (v + 88)) (g1 : loadLE stk 4368 8 = n)
    (g2 : loadLE stk 4376 8 = 0x400000000 + v) (g3 : loadLE stk 4384 1 = 0)
    (drop : ∀ m' s, Cut 1600 fr M s m' → Big s → (m'.getReg 1).toNat = 0x400000000 + v →
      (m'.getReg 2).toNat = 0 → Runs f invoke m' e Q)
    (k : ∀ m' s, Cut 638 fr M s m' → Big s →
      (∀ i j, (i + j ≤ 4096 ∨ 5480 ≤ i ∧ i + j ≤ 5512) → loadLE s i j = loadLE stk i j) →
      144 ≤ n → u64At b (v + 88) = vaultTag →
      loadLE s 4232 32 = loadLE b (v + 96) 32 → loadLE s 4192 32 = loadLE b (v + 128) 32 →
      loadLE s 5512 8 = byteAt b (v + 226) → loadLE s 5472 8 = byteAt b (v + 227) →
      (m'.getReg 1).toNat = 0x400000000 + v → (m'.getReg 2).toNat = 0 →
      m'.getReg 7 = m.getReg 7 → m'.getReg 8 = m.getReg 8 → m'.getReg 9 = m.getReg 9 →
      Runs f invoke m' e Q) : Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := cut
  obtain ⟨lo, hi⟩ := big
  rsl 608 4360 x0 e0
  rw [g0] at e0
  rjf 609
  rsl 610 4384 x3 e3
  rw [g3] at e3
  rsl 611 4376 x2 e2
  rw [g2] at e2
  rsl 612 4368 x1 e1
  rw [g1] at e1
  by_cases len : n < 144
  · rjt 613 1600
    exact drop _ stk ⟨by simp [sbpf], by simp [sbpf, hfr], by simpa [sbpf] using hr10, by simp [sbpf, hmem]⟩
      ⟨lo, hi⟩ (by simpa [sbpf] using e2) (by simpa [sbpf] using e3)
  rjf 613
  have at' : ∀ o j, 0 < j → o + j ≤ 144 → RWin M b (v + 88 + o) j := fun o j h1 h2 =>
    (data n (by omega) (Nat.le_refl _)).sub (by omega) (by omega) h1
  rdl 614 (v + 88) (at' 0 8 (by decide) (by decide)) t et
  rlddw 615 616 3544424506855539034
  by_cases tag : ¬ u64At b (v + 88) = vaultTag
  · have tag : t.toNat ≠ 3544424506855539034 := fun h => tag (et.symm.trans h)
    rjt 617 1600
    exact drop _ stk ⟨by simp [sbpf], by simp [sbpf, hfr], by simpa [sbpf] using hr10, by simp [sbpf, hmem]⟩
      ⟨lo, hi⟩ (by simpa [sbpf] using e2) (by simpa [sbpf] using e3)
  have tag := Decidable.not_not.mp tag
  have et : t.toNat = 3544424506855539034 := et.trans tag
  rjf 617
  refine copy_owner f invoke (fr := fr) (stk := stk) (v := v) ⟨lo, hi⟩ ⟨by simp [sbpf, hpc], by simp [sbpf, hfr], by simpa [sbpf] using hr10,
    by simp [sbpf, hmem]⟩ at' (by omega) (by simpa [sbpf] using e0) ?_
  clear hpc hmem
  intro m1 s1 c1 b1 k1 w1 g1
  refine copy_position f invoke b1 c1 at' (by omega) (by rw [g1 3 (by decide)]; simpa [sbpf] using e0) ?_
  intro m2 s2 c2 b2 k2 w2 g2
  have g : ∀ r : Reg, r ≠ 4 → m2.getReg r = m1.getReg r := g2
  obtain ⟨hpc, hfr2, hr10, hmem⟩ := c2
  obtain ⟨lo, hi⟩ := b2
  have r1 : (m2.getReg 1).toNat = 0x400000000 + v := by
    rw [g2 1 (by decide), g1 1 (by decide)]; simpa [sbpf] using e2
  have r2 : (m2.getReg 2).toNat = 0 := by
    rw [g2 2 (by decide), g1 2 (by decide)]; simpa [sbpf] using e3
  have r3 : (m2.getReg 3).toNat = 0x400000000 + (v + 88) := by
    rw [g2 3 (by decide), g1 3 (by decide)]; simpa [sbpf] using e0
  have r7 : m2.getReg 7 = m.getReg 7 := by
    rw [g2 7 (by decide), g1 7 (by decide)]; simp [sbpf]
  have r8 : m2.getReg 8 = m.getReg 8 := by
    rw [g2 8 (by decide), g1 8 (by decide)]; simp [sbpf]
  have r9 : m2.getReg 9 = m.getReg 9 := by
    rw [g2 9 (by decide), g1 9 (by decide)]; simp [sbpf]
  have w1 : loadLE s2 4232 32 = loadLE b (v + 96) 32 := (k2.same _ _ (by decide) (by decide)).trans w1
  have kk := k2
  have old : ∀ i j, (i + j ≤ 4096 ∨ 5480 ≤ i ∧ i + j ≤ 5512) → loadLE s2 i j = loadLE stk i j :=
    fun i j h => (k2.same i j (by omega) (by omega)).trans (k1.same i j (by omega) (by omega))
  clear g1 g2 g k1 k2 kk c1 b1 e0 e1 e2 e3 g0
  rdl 634 (v + 88 + 138) (at' 138 1 (by decide) (by decide)) y8 d8
  rss 635 5512
  rdl 636 (v + 88 + 139) (at' 139 1 (by decide) (by decide)) y9 d9
  rss 637 5472
  simp -failIfUnchanged only [Nat.add_assoc, Nat.reduceAdd] at d8 d9
  generalize hs : storeLE _ 5472 _ 8 = s3
  have o1 : loadLE s3 4232 32 = loadLE b (v + 96) 32 := by rw [← hs]; past_stores; exact w1
  have o2 : loadLE s3 4192 32 = loadLE b (v + 128) 32 := by rw [← hs]; past_stores; exact w2
  have o3 : loadLE s3 5512 8 = byteAt b (v + 226) := by rw [← hs]; past_stores; exact d8
  have o4 : loadLE s3 5472 8 = byteAt b (v + 227) := by rw [← hs]; past_stores; exact d9
  have o5 : ∀ i j, (i + j ≤ 4096 ∨ 5480 ≤ i ∧ i + j ≤ 5512) → loadLE s3 i j = loadLE stk i j := by
    intro i j h; rw [← hs]; past_stores; exact old i j h
  have o6 : s3.size = s2.size := by rw [← hs]; simp only [storeLE_size]
  exact k _ s3 ⟨by simp [sbpf, hpc], by simp [sbpf, hfr2], by simpa [sbpf] using hr10, by simp [sbpf]⟩
    ⟨by rw [o6]; exact lo, by rw [o6]; exact hi⟩ o5 (by omega) tag o1 o2 o3 o4
    (by simpa [sbpf] using r1) (by simpa [sbpf] using r2) (by simp [sbpf, r7]) (by simp [sbpf, r8])
    (by simp [sbpf, r9])

/-- Writing the borrow byte at `r` is invisible to reads that avoid it. -/
theorem lent_load {b : ByteArray} {r o k : Nat} (h : o + k ≤ r ∨ r + 1 ≤ o) :
    loadLE (lentImg b r) o k = loadLE b o k :=
  loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega)

theorem Rec.lent {b : ByteArray} {r o k : Nat} (h : Rec M b r) (w : RWin M b o k) :
    RWin (lent M b r) (lentImg b r) o k :=
  w.put (h.win.rwin.sub (o' := r) (k' := 1) (by omega) (by omega) (by decide)) (by have := h.fit; omega) _

/-- What the vault's data says, at `d` in the image. -/
structure VaultData (b : ByteArray) (v : Nat) : Prop where
  len : 144 ≤ lenAt b v
  tag : u64At b (v + 88) = vaultTag

/-- pc 604 to 639: borrow the vault, read it, give it back. -/
theorem read_vault {m : Machine} {b : ByteArray} {v : Nat} (big : Big stk)
    (cut : Cut 604 fr M stk m) (back : fr.pc = 4016) (hv : Acct M b v)
    (h7 : (m.getReg 7).toNat = 0x400000000 + v)
    (bad : ∀ m' : Machine, m'.getReg 0 ≠ 0 → Q m' e)
    (k : ∀ m' s, Cut 639 fr M s m' → Big s →
      (∀ i j, (i + j ≤ 4096 ∨ 5480 ≤ i ∧ i + j ≤ 5512) → loadLE s i j = loadLE stk i j) →
      VaultData b v →
      loadLE s 4232 32 = loadLE b (v + 96) 32 → loadLE s 4192 32 = loadLE b (v + 128) 32 →
      loadLE s 5512 8 = byteAt b (v + 226) → loadLE s 5472 8 = byteAt b (v + 227) →
      m'.getReg 7 = m.getReg 7 → m'.getReg 8 = m.getReg 8 → m'.getReg 9 = m.getReg 9 →
      Runs f invoke m' e Q) : Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := cut
  have small := hv.hdr.small
  have fit := hv.fit
  ralus 604 605 606
  rcall 607 4137
  refine borrow_spec f invoke (F := 8192) (G := 4360) (r := v) (b := b) (M := M) (stk := stk)
    (called_of_call (rest := [fr]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem])
      (by simp [sbpf]; exact hr10) (by simp)) (by have := big.lo; omega) big.hi (by decide) hv.hdr
      (by simp -failIfUnchanged only [sbpf]; uint_omega) (by simpa [sbpf] using h7) ?_ ?_
  · rintro m1 s1 ⟨hpc, hfr1, r6, r7, r8, r9, r10, hmem⟩ kp g0 g1
    simp [frameOf, sbpf] at hpc r10
    rw [← r10] at hr10
    have big1 := big.kept kp
    obtain ⟨lo, hi⟩ := big1
    rsl 608 4360 x0 e0
    rw [g0] at e0
    rjt 609 1597
    rsl 1597 4368 x1 e1
    rw [g1] at e1
    rsl 1598 4372 x2 e2
    rja 1599 1655
    exact refused f invoke (by simp [sbpf]) (by simp [sbpf, hfr1]) back (code := 11)
      (by simpa [sbpf] using e1) (by omega) bad
  · rintro m1 s1 ⟨hpc, hfr1, r6, r7, r8, r9, r10, hmem⟩ kp lt g0 g1 g2 g3
    simp [frameOf, sbpf] at hpc r7 r8 r9 r10
    rw [← r10] at hr10
    have big1 := big.kept kp
    have q : lenAt b v = lenAt (lentImg b v) v := (lent_load (by omega)).symm
    refine parse_vault f invoke (M := lent M b v) (b := lentImg b v) (v := v) (n := lenAt b v) big1
      ⟨hpc, hfr1, hr10, hmem⟩ (fun j h1 h2 => hv.hdr.lent (hv.data j h1 h2)) (by omega) g0 g1 g2 g3 ?_ ?_
    · rintro m2 s2 ⟨hpc, hfr2, hr10, hmem⟩ big2 h1 h2
      rcall 1600 0
      refine drop_spec f invoke (F := 8192) (r := v) (b := b) (M := M) (stk := s2)
        (called_of_call (rest := [fr]) (by simp [sbpf, hfr2]) (by simp [sbpf, hmem])
          (by simp [sbpf]; exact hr10) (by simp)) hv.hdr lt (by simpa [sbpf] using h1)
          (by simp [sbpf, h2]) ?_
      rintro m3 ⟨hpc, hfr3, -, -, -, -, -, s3, hmem, -⟩
      simp [frameOf] at hpc
      ralu 1601
      rja 1602 1655
      exact refused f invoke (by simp [sbpf]) (by simp [sbpf, hfr3]) back (code := 3)
        (by simp [sbpf]) (by omega) bad
    · rintro m2 s2 ⟨hpc, hfr2, hr10, hmem⟩ big2 old len tag w1 w2 w3 w4 h1 h2 q7 q8 q9
      have tag : u64At b (v + 88) = vaultTag := (lent_load (by omega)).symm.trans tag
      have w1 := w1.trans (lent_load (by omega))
      have w2 := w2.trans (lent_load (by omega))
      have w3 : loadLE s2 5512 8 = byteAt b (v + 226) := w3.trans (lent_load (by omega))
      have w4 : loadLE s2 5472 8 = byteAt b (v + 227) := w4.trans (lent_load (by omega))
      rcall 638 0
      refine drop_spec f invoke (F := 8192) (r := v) (b := b) (M := M) (stk := s2)
        (called_of_call (rest := [fr]) (by simp [sbpf, hfr2]) (by simp [sbpf, hmem])
          (by simp [sbpf]; exact hr10) (by simp)) hv.hdr lt (by simpa [sbpf] using h1)
          (by simp [sbpf, h2]) ?_
      rintro m3 ⟨hpc, hfr3, t6, t7, t8, t9, t10, s3, hmem, hb⟩
      simp [frameOf, sbpf] at hpc t7 t8 t9 t10
      refine k m3 s3 ⟨hpc, hfr3, by rw [t10]; exact hr10, hmem⟩ (big2.below hb) ?_ ⟨len, tag⟩
        ((hb.2 _ _ (by decide)).trans w1) ((hb.2 _ _ (by decide)).trans w2)
        ((hb.2 _ _ (by decide)).trans w3) ((hb.2 _ _ (by decide)).trans w4)
        (by rw [t7, q7, r7]) (by rw [t8, q8, r8]) (by rw [t9, q9, r9])
      intro i j h
      rw [hb.2 _ _ (by omega), old i j h]
      exact kp.same _ _ (by omega) (by omega)

/-- pc 639 to 652: is the caller the stored owner? -/
theorem compare_owner {m : Machine} {b : ByteArray} {a owner : Nat} (big : Big stk)
    (cut : Cut 639 fr M stk m) (ha : Rec M b a) (h9 : (m.getReg 9).toNat = 0x400000000 + a)
    (lo' : loadLE stk 4232 32 = owner)
    (k : ∀ m' s, Cut 652 fr M s m' → Big s → Kept 4096 32 8192 stk s → loadLE s 4096 32 = owner →
      m'.getReg 0 = flag (keyAt b a = owner) → (m'.getReg 9).toNat = 0x400000000 + (a + 8) →
      m'.getReg 7 = m.getReg 7 → m'.getReg 8 = m.getReg 8 → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := cut
  obtain ⟨lo, hi⟩ := big
  have small := ha.small
  have fit := ha.fit
  rsl 639 4256 y0 d0
  rss 640 4120
  rsl 641 4248 y1 d1
  rss 642 4112
  rsl 643 4240 y2 d2
  rss 644 4104
  rsl 645 4232 y3 d3
  rss 646 4096
  past_stores at d1
  past_stores at d2
  past_stores at d3
  generalize hs : storeLE _ 4096 _ 8 = s1
  have o1 : loadLE s1 4096 32 = owner := by
    rw [← hs, ← lo']; apply words32 <;> simp -failIfUnchanged only [Nat.add_assoc, Nat.reduceAdd] <;>
      past_stores <;> assumption
  have kp : Kept 4096 32 8192 stk s1 := by
    rw [← hs]
    repeat (refine Kept.store ?_ _ _ (by omega))
    exact Kept.refl _ _ _ _
  have big1 : Big s1 := Big.kept ⟨lo, hi⟩ kp
  clear d0 d1 d2 d3 hs hmem
  ralus 647 648 649 650
  rcall 651 3840
  refine eq_spec f invoke (F := 8192) (x := keyAt b a) (y := owner) (M := M) (stk := s1)
    (called_of_call (rest := [fr]) (by simp [sbpf, hfr]) (by simp [sbpf])
      (by simp [sbpf]; exact hr10) (by simp)) (by have := big1.lo; omega) big1.hi ?_ ?_ ?_
  · have e1 : (m.getReg 9 + 8).toNat = 0x400000000 + (a + 8) := by uint_omega
    have := Src.data (cfg := (prog f).memCfg) (stk := s1) (F := 8192)
      (ha.win.rwin.sub (o' := a + 8) (k' := 32) (by omega) (by omega) (by omega)) (by omega)
    rw [← e1] at this
    simpa [sbpf] using this
  · have e1 : (m.getReg 10 + 18446744073709547656).toNat = 0x200000000 + 4232 := by uint_omega
    have := Src.stack (cfg := (prog f).memCfg) (gaps f) (M := M) (stk := s1) (F := 8192) (s := 4232)
      (k := 32) (by omega) (by have := big1.lo; omega) (by omega)
    rw [← e1, kp.same _ _ (by decide) (by decide), lo'] at this
    simpa [sbpf] using this
  rintro m1 ⟨hpc, hfr1, r6, r7, r8, r9, r10, s2, hmem, hb⟩ hr
  simp [frameOf, sbpf] at hpc r7 r8 r9 r10
  exact k m1 s2 ⟨hpc, hfr1, by rw [r10]; exact hr10, hmem⟩ (big1.below hb) (kp.trans (.of_below hb))
    ((hb.2 _ _ (by decide)).trans o1) hr (by rw [r9]; uint_omega) r7 r8

/-! ## The config -/

/-- `"ZAPCFG01"`, the first eight bytes of the config's data. -/
def configTag : Nat := 3544411273843196250

/-- Two 32-bit halves make the 64-bit value. -/
theorem join_halves {hi lo : U64} {x : ByteArray} {o : Nat} (h1 : hi.toNat = loadLE x (o + 4) 4)
    (h2 : lo.toNat = loadLE x o 4) : (hi <<< 32 ||| lo).toNat = loadLE x o 8 := by
  have b1 : hi.toNat < 2 ^ 32 := by rw [h1]; exact loadLE_lt _ _ 4
  have b2 : lo.toNat < 2 ^ 32 := by rw [h2]; exact loadLE_lt _ _ 4
  have e : loadLE x o 8 = loadLE x o 4 + 256 ^ 4 * loadLE x (o + 4) 4 := loadLE_split x o 4 4
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, e, ← h1, ← h2]
  show (hi.toNat <<< 32) % 2 ^ 64 ||| lo.toNat = _
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), ← Nat.shiftLeft_add_eq_or_of_lt b2,
    Nat.shiftLeft_eq]
  omega

/-- Who may settle: the stored owner, or a configured keeper while the
vault is not locked. -/
def Allowed (b : ByteArray) (cd caller owner lock : Nat) : Prop :=
  caller = owner ∨ (lock ≠ 1 ∧ Keeper b cd caller)

/-- pc 657 to 689 with the config borrowed: length, discriminator, caller.
It fails at pc 1531, or goes on with the config data pointer in r6. -/
theorem check_caller {m : Machine} {b : ByteArray} {c n caller owner lock : Nat} (big : Big stk)
    (hro : Constants M) (cut : Cut 657 fr M stk m)
    (data : ∀ j, 0 < j → j ≤ n → RWin M b (c + 88) j) (small : c + 88 + n ≤ 2 ^ 32)
    (g0 : loadLE stk 4360 8 = 0x400000000 + (c + 88)) (g1 : loadLE stk 4368 8 = n)
    (g2 : loadLE stk 4376 8 = 0x400000000 + c) (g3 : loadLE stk 4384 1 = 0)
    (ho : loadLE stk 4232 32 = owner) (hl : loadLE stk 5472 8 = lock)
    (h9 : ∀ s, Src (prog f).memCfg M s 8192 (m.getReg 9).toNat 32 caller)
    (fail : ∀ m' s code, Cut 1531 fr M s m' → Big s → (m'.getReg 0).toNat = code →
      (code = 3 ∨ code = 7) → (m'.getReg 1).toNat = 0x400000000 + c → (m'.getReg 2).toNat = 0 →
      Runs f invoke m' e Q)
    (k : ∀ m' s, Cut 689 fr M s m' → Big s →
      (∀ i j, (i + j ≤ 5480 ∨ 5488 ≤ i ∧ i + j ≤ 5520) → loadLE s i j = loadLE stk i j) →
      176 ≤ n → u64At b (c + 88) = configTag → Allowed b (c + 88) caller owner lock →
      (m'.getReg 6).toNat = 0x400000000 + (c + 88) →
      (m'.getReg 1).toNat = 0x400000000 + c → (m'.getReg 2).toNat = 0 →
      m'.getReg 7 = m.getReg 7 → m'.getReg 8 = m.getReg 8 → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := cut
  obtain ⟨lo, hi⟩ := big
  rsl 657 4372 x1 e1
  rsl 658 4368 x0 e0
  rsl 659 4360 x2 e2
  rw [g0] at e2
  have en : (x1 <<< 32 ||| x0).toNat = n := (join_halves e1 e0).trans g1
  rjf 660
  ralus 661 662
  simp only [UInt64.reduceMod]
  generalize hN : x1 <<< 32 ||| x0 = N at *
  ralu 663
  rsl 664 4384 x3 e3
  rw [g3] at e3
  rsl 665 4376 x4 e4
  rw [g2] at e4
  by_cases len : n < 176
  · rjt 666 1531
    exact fail _ stk 3 ⟨by simp [sbpf], by simp [sbpf, hfr], by simpa [sbpf] using hr10,
      by simp [sbpf, hmem]⟩ ⟨lo, hi⟩ (by simp [sbpf]) (by decide) (by simpa [sbpf] using e4)
      (by simpa [sbpf] using e3)
  rjf 666
  rdl 667 (c + 88) (data 8 (by decide) (by omega)) t et
  rlddw 668 669 3544411273843196250
  by_cases tag : ¬ u64At b (c + 88) = configTag
  · have tag : t.toNat ≠ 3544411273843196250 := fun h => tag (et.symm.trans h)
    rjt 670 1531
    exact fail _ stk 3 ⟨by simp [sbpf], by simp [sbpf, hfr], by simpa [sbpf] using hr10,
      by simp [sbpf, hmem]⟩ ⟨lo, hi⟩ (by simp [sbpf]) (by decide) (by simpa [sbpf] using e4)
      (by simpa [sbpf] using e3)
  have tag := Decidable.not_not.mp tag
  have et : t.toNat = 3544411273843196250 := et.trans tag
  rjf 670
  rss 671 5520
  rss 672 5480
  rsl 673 5472 x5 e5
  past_stores at e5
  rw [hl] at e5
  ralu 674
  generalize hs : storeLE _ 5480 _ 8 = s1
  have old : ∀ i j, (i + j ≤ 5480 ∨ 5488 ≤ i ∧ i + j ≤ 5520) → loadLE s1 i j = loadLE stk i j := by
    intro i j h; rw [← hs]; past_stores
  have o1 : loadLE s1 5520 8 = 0x400000000 + c := by rw [← hs]; past_stores; exact e4
  have o2 : loadLE s1 5480 8 = 0 := by rw [← hs]; past_stores; exact e3
  have big1 : Big s1 := by
    have : s1.size = stk.size := by rw [← hs]; simp only [storeLE_size]
    exact ⟨by rw [this]; exact lo, by rw [this]; exact hi⟩
  clear e0 e1 hs et e3 e4
  have ask : ∀ m1 : Machine, Cut 677 fr M s1 m1 → (m1.getReg 5).toNat = (if lock = 1 then 1 else 0) →
      m1.getReg 6 = x2 → m1.getReg 3 = N → m1.getReg 9 = m.getReg 9 → m1.getReg 7 = m.getReg 7 →
      m1.getReg 8 = m.getReg 8 → Runs f invoke m1 e Q := by
    rintro m1 ⟨hpc, hfr, hr10, hmem⟩ r5 r6 r3 r9 r7 r8
    ralus 677 678 679 680 681
    rcall 682 3560
    refine caller_spec f invoke (F := 8192) (b := b) (d := c + 88) (len := n) (key := caller)
      (owner := owner) (lock := if lock = 1 then 1 else 0) (M := M) (stk := s1)
      (called_of_call (rest := [fr]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem])
        (by simp [sbpf]; exact hr10) (by simp)) hro (by have := big1.lo; omega) big1.hi
        (data 176 (by decide) (by omega)) (by omega) (by simp [sbpf, r6, e2]) (by simp [sbpf, r3, en])
        (by omega) (by simpa [sbpf, r9] using h9 s1) ?_ (by simpa [sbpf] using r5) ?_
    · have e1 : (m1.getReg 10 + 18446744073709547656).toNat = 0x200000000 + 4232 := by uint_omega
      have := Src.stack (cfg := (prog f).memCfg) (gaps f) (M := M) (stk := s1) (F := 8192) (s := 4232)
        (k := 32) (by omega) (by have := big1.lo; omega) (by omega)
      rw [← e1, old _ _ (by decide), ho] at this
      simpa [sbpf] using this
    rintro m2 ⟨hpc, hfr2, t6, t7, t8, t9, t10, s2, hmem, hb⟩ hr
    simp [frameOf, sbpf] at hpc t6 t7 t8 t10
    rw [← t10] at hr10
    have big2 := big1.below hb
    obtain ⟨lo, hi⟩ := big2
    have p1 := (hb.2 _ _ (by decide)).trans o1
    have p2 := (hb.2 _ _ (by decide)).trans o2
    rcases hr with h0 | ⟨h0, who⟩
    · have h0 : (m2.getReg 0).toNat = 7 := by rw [h0]; rfl
      have h0' := toNat_lo32 (m2.getReg 0)
      rw [h0] at h0'
      ralus 683 684 685
      simp only [UInt64.reduceMod]
      rsl 686 5480 y2 d2
      rw [p2] at d2
      rsl 687 5520 y1 d1
      rw [p1] at d1
      rjt 688 1531
      exact fail _ s2 7 ⟨by simp [sbpf], by simp [sbpf, hfr2], by simpa [sbpf] using hr10,
        by simp [sbpf, hmem]⟩ ⟨lo, hi⟩ (by simpa [sbpf] using h0) (by decide) (by simpa [sbpf] using d1)
        (by simpa [sbpf] using d2)
    · have h0 : (m2.getReg 0).toNat = 26 := by rw [h0]; rfl
      have h0' := toNat_lo32 (m2.getReg 0)
      rw [h0] at h0'
      ralus 683 684 685
      simp only [UInt64.reduceMod]
      rsl 686 5480 y2 d2
      rw [p2] at d2
      rsl 687 5520 y1 d1
      rw [p1] at d1
      rjf 688
      refine k _ s2 ⟨by simp [sbpf, hpc], by simp [sbpf, hfr2], by simpa [sbpf] using hr10,
        by simp [sbpf, hmem]⟩ ⟨lo, hi⟩ (fun i j h => (hb.2 _ _ (by omega)).trans (old i j h))
        (by omega) tag ?_ (by simpa [sbpf, t6, r6] using e2) (by simpa [sbpf] using d1)
        (by simpa [sbpf] using d2) (by simp [sbpf, t7, r7]) (by simp [sbpf, t8, r8])
      rcases who with who | ⟨l, kp⟩
      · exact Or.inl who
      · exact Or.inr ⟨by intro h; rw [h] at l; exact absurd l (by decide), kp⟩
  by_cases locked : lock = 1
  · rjt 675 677
    exact ask _ ⟨by simp [sbpf], by simp [sbpf, hfr], by simpa [sbpf] using hr10, by simp [sbpf]⟩
      (by simp [sbpf, locked]) (by simp [sbpf]) (by simp [sbpf]) (by simp [sbpf]) (by simp [sbpf]) (by simp [sbpf])
  · rjf 675
    ralu 676
    exact ask _ ⟨by simp [sbpf, hpc], by simp [sbpf, hfr], by simpa [sbpf] using hr10, by simp [sbpf]⟩
      (by simp [sbpf, locked]) (by simp [sbpf]) (by simp [sbpf]) (by simp [sbpf]) (by simp [sbpf]) (by simp [sbpf])

/-- pc 689 to 699: copy the treasury key and read the fee. -/
theorem copy_treasury {m : Machine} {b : ByteArray} {c : Nat} (big : Big stk)
    (cut : Cut 689 fr M stk m) (data : ∀ o j, 0 < j → o + j ≤ 176 → RWin M b (c + 88 + o) j)
    (small : c + 88 + 176 ≤ 2 ^ 32) (h6 : (m.getReg 6).toNat = 0x400000000 + (c + 88))
    (k : ∀ m' s, Cut 699 fr M s m' → Big s →
      (∀ i j, (i + j ≤ 4896 ∨ 4928 ≤ i ∧ i + j ≤ 5472 ∨ 5480 ≤ i) → loadLE s i j = loadLE stk i j) →
      loadLE s 5472 8 = (m.getReg 7).toNat → loadLE s 4896 32 = loadLE b (c + 224) 32 →
      (m'.getReg 6).toNat = loadLE b (c + 256) 2 → m'.getReg 1 = m.getReg 1 →
      m'.getReg 2 = m.getReg 2 → m'.getReg 7 = m.getReg 7 → m'.getReg 8 = m.getReg 8 →
      Runs f invoke m' e Q) : Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := cut
  obtain ⟨lo, hi⟩ := big
  rss 689 5472
  rdl 690 (c + 88 + 160) (data 160 8 (by decide) (by decide)) y0 d0
  rss 691 4920
  rdl 692 (c + 88 + 152) (data 152 8 (by decide) (by decide)) y1 d1
  rss 693 4912
  rdl 694 (c + 88 + 144) (data 144 8 (by decide) (by decide)) y2 d2
  rss 695 4904
  rdl 696 (c + 88 + 136) (data 136 8 (by decide) (by decide)) y3 d3
  rss 697 4896
  rdl 698 (c + 88 + 168) (data 168 2 (by decide) (by decide)) y4 d4
  simp -failIfUnchanged only [Nat.add_assoc, Nat.reduceAdd] at d0 d1 d2 d3 d4
  generalize hs : storeLE _ 4896 _ 8 = s1
  have o1 : loadLE s1 4896 32 = loadLE b (c + 224) 32 := by
    rw [← hs]; apply words32 <;> simp -failIfUnchanged only [Nat.add_assoc, Nat.reduceAdd] <;> past_stores <;>
      assumption
  have o2 : loadLE s1 5472 8 = (m.getReg 7).toNat := by rw [← hs]; past_stores
  have old : ∀ i j, (i + j ≤ 4896 ∨ 4928 ≤ i ∧ i + j ≤ 5472 ∨ 5480 ≤ i) →
      loadLE s1 i j = loadLE stk i j := by
    intro i j h; rw [← hs]; past_stores
  have z : s1.size = stk.size := by rw [← hs]; simp only [storeLE_size]
  exact k _ s1 ⟨by simp [sbpf, hpc], by simp [sbpf, hfr], by simpa [sbpf] using hr10, by simp [sbpf]⟩
    ⟨by rw [z]; exact lo, by rw [z]; exact hi⟩ old o2 o1 (by simpa [sbpf] using d4) (by simp [sbpf])
    (by simp [sbpf]) (by simp [sbpf]) (by simp [sbpf])

theorem Constants.lent {b : ByteArray} {r : Nat} (h : Constants M) : Constants (lent M b r) := h

/-- What the config's data says. -/
structure ConfigData (b : ByteArray) (c : Nat) : Prop where
  len : 176 ≤ lenAt b c
  tag : u64At b (c + 88) = configTag

/-- pc 652 to 700: borrow the config, check the caller, copy treasury and
fee, give the config back. -/
theorem read_config {m : Machine} {b : ByteArray} {c a owner lock : Nat} (big : Big stk)
    (hro : Constants M) (cut : Cut 652 fr M stk m) (back : fr.pc = 4016) (hc : Acct M b c)
    (ha : Rec M b a) (off : c + 1 ≤ a + 8 ∨ a + 40 ≤ c)
    (lc : loadLE stk 5480 8 = 0x400000000 + c) (ho : loadLE stk 4232 32 = owner)
    (hl : loadLE stk 5472 8 = lock) (h9 : (m.getReg 9).toNat = 0x400000000 + (a + 8))
    (bad : ∀ m' : Machine, m'.getReg 0 ≠ 0 → Q m' e)
    (k : ∀ m' s, Cut 700 fr M s m' → Big s →
      (∀ i j, (i + j ≤ 4360 ∨ 5488 ≤ i ∧ i + j ≤ 5504 ∨ 5512 ≤ i ∧ i + j ≤ 5520) →
        loadLE s i j = loadLE stk i j) →
      ConfigData b c → Allowed b (c + 88) (keyAt b a) owner lock →
      loadLE s 5504 8 = (m.getReg 0).toNat → loadLE s 5472 8 = (m.getReg 7).toNat →
      loadLE s 4896 32 = loadLE b (c + 224) 32 → (m'.getReg 6).toNat = loadLE b (c + 256) 2 →
      m'.getReg 8 = m.getReg 8 → Runs f invoke m' e Q) : Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := cut
  have small := hc.hdr.small
  have fit := hc.fit
  have lo := big.lo
  have hi := big.hi
  have afit := ha.fit
  rss 652 5504
  ralus 653 654
  rsl 655 5480 x ex
  past_stores at ex
  rw [lc] at ex
  generalize hs : storeLE stk 5504 _ 8 = s0
  have kp0 : Kept 5504 8 8192 stk s0 := by rw [← hs]; exact (Kept.refl _ _ _ _).store _ _ (by omega)
  have i0 : loadLE s0 5504 8 = (m.getReg 0).toNat := by rw [← hs]; past_stores
  have big0 := big.kept kp0
  rcall 656 4137
  refine borrow_spec f invoke (F := 8192) (G := 4360) (r := c) (b := b) (M := M) (stk := s0)
    (called_of_call (rest := [fr]) (by simp [sbpf, hfr]) (by simp [sbpf])
      (by simp [sbpf]; exact hr10) (by simp)) (by have := big0.lo; omega) big0.hi (by decide) hc.hdr
      (by simp -failIfUnchanged only [sbpf]; uint_omega) (by simpa [sbpf] using ex) ?_ ?_
  · rintro m1 s1 ⟨hpc, hfr1, r6, r7, r8, r9, r10, hmem⟩ kp g0 g1
    simp [frameOf, sbpf] at hpc r10
    rw [← r10] at hr10
    obtain ⟨lo, hi⟩ := big0.kept kp
    rsl 657 4372 x1 e1
    rsl 658 4368 x0 e0
    rw [g1] at e0
    rsl 659 4360 x2 e2
    rw [g0] at e2
    rjt 660 1655
    exact refused f invoke (by simp [sbpf]) (by simp [sbpf, hfr1]) back (code := 11)
      (by simpa [sbpf] using e0) (by omega) bad
  · rintro m1 s1 ⟨hpc, hfr1, r6, r7, r8, r9, r10, hmem⟩ kp lt g0 g1 g2 g3
    simp [frameOf, sbpf] at hpc r7 r8 r9 r10
    rw [← r10] at hr10
    rw [← r9] at h9
    have keep : ∀ i j, (i + j ≤ 4360 ∨ 4392 ≤ i ∧ i + j ≤ 5504 ∨ 5512 ≤ i ∧ i + j ≤ 8192) →
        loadLE s1 i j = loadLE stk i j := fun i j h =>
      (kp.same _ _ (by omega) (by omega)).trans (kp0.same _ _ (by omega) (by omega))
    have big1 := big0.kept kp
    have data : ∀ j, 0 < j → j ≤ lenAt b c → RWin (lent M b c) (lentImg b c) (c + 88) j :=
      fun j h1 h2 => hc.hdr.lent (hc.data j h1 h2)
    refine check_caller f invoke (M := lent M b c) (b := lentImg b c) (c := c) (n := lenAt b c)
      (caller := keyAt b a) (owner := owner) (lock := lock) big1 hro.lent ⟨hpc, hfr1, hr10, hmem⟩
      data (by omega) g0 g1 g2 g3 ((keep _ _ (by decide)).trans ho) ((keep _ _ (by decide)).trans hl) ?_ ?_ ?_
    · intro s
      have e1 : keyAt b a = keyAt (lentImg b c) a := (lent_load (by omega)).symm
      rw [h9, e1]
      exact Src.data (hc.hdr.lent (ha.win.rwin.sub (o' := a + 8) (k' := 32) (by omega) (by omega)
        (by omega))) (by omega)
    · rintro m2 s2 code ⟨hpc, hfr2, hr10, hmem⟩ big2 h0 hcode h1 h2
      ralu 1531
      rcall 1532 0
      refine drop_spec f invoke (F := 8192) (r := c) (b := b) (M := M) (stk := s2)
        (called_of_call (rest := [fr]) (by simp [sbpf, hfr2]) (by simp [sbpf, hmem])
          (by simp [sbpf]; exact hr10) (by simp)) hc.hdr lt (by simpa [sbpf] using h1)
          (by simp [sbpf, h2]) ?_
      rintro m3 ⟨hpc, hfr3, t6, -, -, -, -, s3, hmem, -⟩
      simp [frameOf, sbpf] at hpc t6
      ralu 1533
      rja 1534 1655
      exact refused f invoke (by simp [sbpf]) (by simp [sbpf, hfr3]) back (code := code)
        (by simpa [sbpf, t6] using h0) (by omega) bad
    · intro m2 s2 c2 big2 old2 len tag who h6 h1 h2 q7 q8
      have tag : u64At b (c + 88) = configTag := (lent_load (by omega)).symm.trans tag
      have who : Allowed b (c + 88) (keyAt b a) owner lock := by
        unfold Allowed Keeper at who ⊢
        rwa [lent_load (by omega), lent_load (by omega), lent_load (by omega)] at who
      refine copy_treasury f invoke (b := lentImg b c) (c := c) big2 c2 (fun o j h1 h2 =>
        (data (lenAt b c) (by omega) (Nat.le_refl _)).sub (by omega) (by omega) h1) (by omega) h6 ?_
      rintro m3 s3 ⟨hpc, hfr3, hr10, hmem⟩ big3 old3 w1 w2 w3 t1 t2 t7 t8
      have w2 := w2.trans (lent_load (b := b) (r := c) (o := c + 224) (k := 32) (by omega))
      have w3 := w3.trans (lent_load (b := b) (r := c) (o := c + 256) (k := 2) (by omega))
      rcall 699 0
      refine drop_spec f invoke (F := 8192) (r := c) (b := b) (M := M) (stk := s3)
        (called_of_call (rest := [fr]) (by simp [sbpf, hfr3]) (by simp [sbpf, hmem])
          (by simp [sbpf]; exact hr10) (by simp)) hc.hdr lt (by simpa [sbpf, t1] using h1)
          (by simp [sbpf, t2, h2]) ?_
      rintro m4 ⟨hpc, hfr4, z6, z7, z8, z9, z10, s4, hmem, hb⟩
      simp [frameOf, sbpf] at hpc z6 z7 z8 z10
      refine k m4 s4 ⟨hpc, hfr4, by rw [z10]; exact hr10, hmem⟩ (big3.below hb) ?_ ⟨len, tag⟩ who ?_
        ?_ ((hb.2 _ _ (by decide)).trans w2) (by rw [z6]; exact w3) (by rw [z8, t8, q8, r8])
      · intro i j h
        rw [hb.2 _ _ (by omega), old3 i j (by omega), old2 i j (by omega), keep i j (by omega)]
      · rw [hb.2 _ _ (by decide), old3 _ _ (by decide), old2 _ _ (by decide),
          kp.same _ _ (by decide) (by decide), i0]
      · rw [hb.2 _ _ (by decide), w1, q7, r7]

/-! ## The two destinations and the rent -/

/-- From pc 3487 with index 17 in r7: refused. -/
theorem refused17 {m : Machine} (hpc : m.pc = 3487) (hfr : m.frames = [fr]) (back : fr.pc = 4016)
    (h7 : (m.getReg 7).toNat = 17) (bad : ∀ m' : Machine, m'.getReg 0 ≠ 0 → Q m' e) :
    Runs f invoke m e Q := by
  ralu 3487
  rja 3488 1655
  exact refused f invoke (by simp [sbpf]) (by simp [sbpf, hfr]) back (code := 17)
    (by simpa [sbpf] using h7) (by omega) bad

/-- pc 700 to 2310: `accounts[3]` is the stored owner. -/
theorem check_owner_dest {m : Machine} {b : ByteArray} {o owner : Nat} (big : Big stk)
    (cut : Cut 700 fr M stk m) (back : fr.pc = 4016) (hd : Rec M b o)
    (lt : loadLE stk 5496 8 = 0x200000000) (l24 : loadLE stk 24 8 = 0x400000000 + o)
    (ho : loadLE stk 4096 32 = owner) (bad : ∀ m' : Machine, m'.getReg 0 ≠ 0 → Q m' e)
    (k : ∀ m' s, Cut 2310 fr M s m' → Big s → Below 8192 stk s → keyAt b o = owner →
      (m'.getReg 9).toNat = 0x400000000 + o → (m'.getReg 7).toNat = 17 →
      m'.getReg 6 = m.getReg 6 → m'.getReg 8 = m.getReg 8 → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := cut
  have lo := big.lo
  have hi := big.hi
  have fit := hd.fit
  have small := hd.small
  rsl 700 5496 x ex
  rw [lt] at ex
  rsl 701 24 y ey
  rw [l24] at ey
  ralus 702 703 704 705
  rcall 706 3878
  refine ne_spec f invoke (F := 8192) (x := keyAt b o) (y := owner) (M := M) (stk := stk)
    (called_of_call (rest := [fr]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem])
      (by simp [sbpf]; exact hr10) (by simp)) (by omega) hi ?_ ?_ ?_
  · have e1 : (y + 8).toNat = 0x400000000 + (o + 8) := by uint_omega
    have := Src.data (cfg := (prog f).memCfg) (stk := stk) (F := 8192)
      (hd.win.rwin.sub (o' := o + 8) (k' := 32) (by omega) (by omega) (by omega)) (by omega)
    rw [← e1] at this
    simpa [sbpf] using this
  · have e1 : (m.getReg 10 + 18446744073709547520).toNat = 0x200000000 + 4096 := by uint_omega
    have := Src.stack (cfg := (prog f).memCfg) (gaps f) (M := M) (stk := stk) (F := 8192) (s := 4096)
      (k := 32) (by omega) (by omega) (by omega)
    rw [← e1, ho] at this
    simpa [sbpf] using this
  rintro m1 ⟨hpc, hfr1, r6, r7, r8, r9, r10, s2, hmem, hb⟩ hr
  simp [frameOf, sbpf] at hpc r6 r8 r9 r10
  rw [← r10] at hr10
  ralu 707
  by_cases same : keyAt b o = owner
  · have z : (m1.getReg 0).toNat = 0 := by rw [hr]; simp [flag, same]
    rjt 708 2310
    exact k _ s2 ⟨by simp [sbpf], by simp [sbpf, hfr1], by simpa [sbpf] using hr10, by simp [sbpf, hmem]⟩
      (big.below hb) hb same (by simpa [sbpf, r9] using ey) (by simp [sbpf]) (by simp [sbpf, r6])
      (by simp [sbpf, r8])
  · have z : (m1.getReg 0).toNat = 1 := by rw [hr]; simp [flag, same]
    rjf 708
    rja 709 3487
    exact refused17 f invoke (by simp [sbpf]) (by simp [sbpf, hfr1]) back (by simp [sbpf]) bad

/-- pc 2310 to 2318: `accounts[4]` is the config's treasury. -/
theorem check_treasury {m : Machine} {b : ByteArray} {t treasury : Nat} (big : Big stk)
    (cut : Cut 2310 fr M stk m) (back : fr.pc = 4016) (hd : Rec M b t)
    (lt : loadLE stk 5496 8 = 0x200000000) (l32 : loadLE stk 32 8 = 0x400000000 + t)
    (ho : loadLE stk 4896 32 = treasury) (h7 : (m.getReg 7).toNat = 17)
    (bad : ∀ m' : Machine, m'.getReg 0 ≠ 0 → Q m' e)
    (k : ∀ m' s, Cut 2318 fr M s m' → Big s → Kept 5520 8 8192 stk s → keyAt b t = treasury →
      loadLE s 5520 8 = 0x400000000 + t →
      m'.getReg 6 = m.getReg 6 → m'.getReg 8 = m.getReg 8 → m'.getReg 9 = m.getReg 9 →
      Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := cut
  obtain ⟨lo, hi⟩ := big
  have fit := hd.fit
  have small := hd.small
  rsl 2310 5496 x ex
  rw [lt] at ex
  rsl 2311 32 y ey
  rw [l32] at ey
  rss 2312 5520
  generalize hs : storeLE stk 5520 _ 8 = s1
  have kp : Kept 5520 8 8192 stk s1 := by rw [← hs]; exact (Kept.refl _ _ _ _).store _ _ (by omega)
  have o1 : loadLE s1 5520 8 = 0x400000000 + t := by rw [← hs]; past_stores; exact ey
  have big1 := Big.kept ⟨lo, hi⟩ kp
  ralus 2313 2314 2315
  rcall 2316 3878
  refine ne_spec f invoke (F := 8192) (x := keyAt b t) (y := treasury) (M := M) (stk := s1)
    (called_of_call (rest := [fr]) (by simp [sbpf, hfr]) (by simp [sbpf])
      (by simp [sbpf]; exact hr10) (by simp)) (by have := big1.lo; omega) big1.hi ?_ ?_ ?_
  · have e1 : (y + 8).toNat = 0x400000000 + (t + 8) := by uint_omega
    have := Src.data (cfg := (prog f).memCfg) (stk := s1) (F := 8192)
      (hd.win.rwin.sub (o' := t + 8) (k' := 32) (by omega) (by omega) (by omega)) (by omega)
    rw [← e1] at this
    simpa [sbpf] using this
  · have e1 : (m.getReg 10 + 18446744073709548320).toNat = 0x200000000 + 4896 := by uint_omega
    have := Src.stack (cfg := (prog f).memCfg) (gaps f) (M := M) (stk := s1) (F := 8192) (s := 4896)
      (k := 32) (by omega) (by have := big1.lo; omega) (by omega)
    rw [← e1, kp.same _ _ (by decide) (by decide), ho] at this
    simpa [sbpf] using this
  rintro m1 ⟨hpc, hfr1, r6, r7, r8, r9, r10, s2, hmem, hb⟩ hr
  simp [frameOf, sbpf] at hpc r6 r7 r8 r9 r10
  rw [← r10] at hr10
  by_cases same : keyAt b t = treasury
  · have z : (m1.getReg 0).toNat = 0 := by rw [hr]; simp [flag, same]
    rjf 2317
    exact k _ s2 ⟨by simp [sbpf, hpc], by simp [sbpf, hfr1], by simpa [sbpf] using hr10,
      by simp [sbpf, hmem]⟩ (big1.below hb) (kp.trans (.of_below hb)) same
      ((hb.2 _ _ (by decide)).trans o1) (by simp [sbpf, r6]) (by simp [sbpf, r8]) (by simp [sbpf, r9])
  · have z : (m1.getReg 0).toNat = 1 := by rw [hr]; simp [flag, same]
    rjt 2317 3487
    exact refused17 f invoke (by simp [sbpf]) (by simp [sbpf, hfr1]) back (by simpa [sbpf, r7] using h7) bad

/-- pc 2318 to 2439: the vault's lamports and the rent sysvar. -/
theorem read_rent {m : Machine} {b : ByteArray} {v : Nat} (big : Big stk)
    (cut : Cut 2318 fr M stk m) (hv : Rec M b v) (lv : loadLE stk 5472 8 = 0x400000000 + v)
    (k : ∀ m' s r, Cut 2439 fr M s m' → Big s → e.sysvars.rent = some r →
      (∀ i j, (i + j ≤ 4360 ∨ 4392 ≤ i ∧ i + j ≤ 5480 ∨ 5488 ≤ i ∧ i + j ≤ 8192) →
        loadLE s i j = loadLE stk i j) →
      loadLE s 5480 8 = u64At b (v + 72) →
      (m'.getReg 1).toNat = loadLE (rentBytes r) 0 8 → (m'.getReg 2).toNat = loadLE (rentBytes r) 8 8 →
      (m'.getReg 3).toNat = 144 →
      m'.getReg 6 = m.getReg 6 → m'.getReg 8 = m.getReg 8 → m'.getReg 9 = m.getReg 9 →
      Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := cut
  have fit := hv.fit
  have small := hv.small
  have lo := big.lo
  have hi := big.hi
  rsl 2318 5472 x ex
  rw [lv] at ex
  rdl 2319 (v + 72) (hv.win.rwin.sub (o' := v + 72) (k' := 8) (by omega) (by omega) (by decide)) y ey
  rss 2320 5480
  generalize hs : storeLE stk 5480 _ 8 = s1
  have kp : Kept 5480 8 8192 stk s1 := by rw [← hs]; exact (Kept.refl _ _ _ _).store _ _ (by omega)
  have o1 : loadLE s1 5480 8 = u64At b (v + 72) := by rw [← hs]; past_stores; exact ey
  have big1 := big.kept kp
  ralus 2321 2322
  rcall 2323 4197
  refine rent_spec f invoke (F := 8192) (G := 4360) (M := M) (stk := s1)
    (called_of_call (rest := [fr]) (by simp [sbpf, hfr]) (by simp [sbpf])
      (by simp [sbpf]; exact hr10) (by simp)) (by have := big1.lo; omega) big1.hi (by decide)
    (by simp -failIfUnchanged only [sbpf]; uint_omega) ?_
  rintro m1 r s2 hr ⟨hpc, hfr1, r6, r7, r8, r9, r10, hmem⟩ kp2 g0 g1 g2
  simp [frameOf, sbpf] at hpc r6 r8 r9 r10
  rw [← r10] at hr10
  have big2 := big1.kept kp2
  have lo := big2.lo
  have hi := big2.hi
  rsl 2324 4360 w0 d0
  rw [g0] at d0
  rjt 2325 2436
  rsl 2436 4376 w2 d2
  rw [g2] at d2
  rsl 2437 4368 w1 d1
  rw [g1] at d1
  ralu 2438
  refine k _ s2 r ⟨by simp [sbpf], by simp [sbpf, hfr1], by simpa [sbpf] using hr10,
    by simp [sbpf, hmem]⟩ big2 hr ?_ ?_ (by simpa [sbpf] using d1) (by simpa [sbpf] using d2)
    (by simp [sbpf]) (by simp [sbpf, r6]) (by simp [sbpf, r8]) (by simp [sbpf, r9])
  · intro i j h
    exact (kp2.same _ _ (by omega) (by omega)).trans (kp.same _ _ (by omega) (by omega))
  · exact (kp2.same _ _ (by decide) (by decide)).trans o1

end

end BytecodeProofs.Zappos01
