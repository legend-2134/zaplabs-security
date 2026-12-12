-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Zappos01.SettleEnter
import BytecodeProofs.Zappos01.SettleExit

/-!
# ZAPPOS01 `SettleSolToOwner`, closing the vault (pc 2711 to 2726)

After the last payout the handler sets every byte of the vault's data to
zero with `sol_memset_` and returns Ok.
-/

namespace BytecodeProofs
open Svm

/-- Writing back the byte that is there changes nothing. -/
theorem put_same {M : Memory} {b : ByteArray} {o : Nat} (h : RWin M b o 1) :
    put M o (loadLE b o 1) 1 = M := by
  obtain ⟨reg, slot, va, fit, bytes⟩ := h
  have hb := (bytes o (Nat.le_refl _) (by omega)).2
  have e1 : put M o (loadLE b o 1) 1 = M.setBytes (.input (M.inputIdx o))
      (storeLE reg.data (o - reg.vaddrOffset) (loadLE b o 1) 1) := by
    simp only [put, locOf, Memory.bytes, slot, Option.map_some, Option.getD_some]
  have e3 : storeLE reg.data (o - reg.vaddrOffset) (loadLE b o 1) 1 = reg.data := by
    have hi : o - reg.vaddrOffset < reg.data.size := by omega
    simp only [loadLE, storeLE]
    rw [← hb]
    generalize o - reg.vaddrOffset = i at hi ⊢
    cases hd : reg.data with
    | mk a =>
      rw [hd] at hi
      have hi : i < a.size := hi
      simp [ByteArray.set!, ByteArray.get!, Array.set!_eq_setIfInBounds, hi]
      apply Array.ext_getElem?
      intro j
      rw [Array.getElem?_setIfInBounds]
      split
      · next h => subst h; simp [hi]
      · rfl
  rw [e1, e3]
  simp only [Memory.setBytes]
  have : M.input.modify (M.inputIdx o) (fun r => { r with data := reg.data }) = M.input := by
    apply Array.ext_getElem?
    intro j
    rw [Array.getElem?_modify]
    split
    · next h => subst h; rw [slot]; rfl
    · rfl
  rw [this]

theorem wipeImg_size {b : ByteArray} {o k : Nat} (h : o + k ≤ b.size) :
    (wipeImg b o k).size = b.size := by
  have z : (Bytes.zeros k).size = k := Array.size_replicate
  unfold wipeImg
  generalize Bytes.zeros k = Z at z ⊢
  subst z
  exact copy_size _ _ _ h

/-- Outside the wiped bytes the image is as before. -/
theorem wipeImg_out {b : ByteArray} {o k s j : Nat} (h : o + k ≤ b.size) (out : s + j ≤ o ∨ o + k ≤ s) :
    loadLE (wipeImg b o k) s j = loadLE b s j := by
  have z : (Bytes.zeros k).size = k := Array.size_replicate
  unfold wipeImg
  generalize Bytes.zeros k = Z at z ⊢
  subst z
  apply loadLE_congr
  intro i hi
  rw [copy_get! Z b o _ h, ite_eq_right (by omega)]

/-- Inside it is zero. -/
theorem wipeImg_in {b : ByteArray} {o k i : Nat} (h : o + k ≤ b.size) (hi : i < k) :
    (wipeImg b o k).get! (o + i) = 0 := by
  have z : (Bytes.zeros k).size = k := Array.size_replicate
  unfold wipeImg
  have g := copy_get! (Bytes.zeros k) b o (o + i) (by rw [z]; exact h)
  rw [z] at g
  rw [g, ite_eq_left (by omega)]
  simp [Bytes.zeros, ByteArray.get!, Nat.add_sub_cancel_left, hi]

namespace Zappos01
open Svm Svm.Sys

section
variable (f : FeatureSet) (invoke : Invoker) {n v o t isOwner total : Nat} {fr : Frame} {M : Memory}
  {b : ByteArray} {e : InvokeCtx} {Q : Machine → InvokeCtx → Prop}

/-- pc 1655 with Ok: the program exits with 0. -/
theorem run_ok {m : Machine} {s : ByteArray} (hpc : m.pc = 1655) (hfr : m.frames = [fr])
    (back : fr.pc = 4016) (h5 : (m.getReg 5).toNat = 26) (hmem : m.mem = onStack M s)
    (k : ∀ m', m'.getReg 0 = 0 → m'.mem = onStack M s → Q m' e) : Runs f invoke m e Q := by
  obtain ⟨j, m', -, hx, h0, hm⟩ := ok_exits f hpc hfr back h5
  exact Always.of_exitsIn hx (k m' h0 (hm.trans hmem))

/-- **pc 2711 to the exit, closing.** The vault's data, all of it, is
zeroed; nothing else changes. -/
theorem close_wipes {m : Machine} (room : Room 8192 n) (back : fr.pc = 4016)
    (st : At 8192 n v o t total isOwner 1 [fr] M 2711 m) (hv : Acct M b v)
    (free : byteAt b v = 0) (len : 0 < lenAt b v)
    (k : ∀ m' s, m'.getReg 0 = 0 → m'.mem = onStack (wipe M (v + 88) (lenAt b v)) s → Q m' e) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hr9, s, hmem, hsz, hs, hcl⟩ := st
  obtain ⟨lo, hi, hz⟩ := room
  have fit := hv.fit
  have small := hv.hdr.small
  have e1 : loadLE s 5488 8 = 1 := by rw [← hcl, slot_toNat]
  have e2 : loadLE s 5472 8 = 0x400000000 + v := by rw [← hs.vault, slot_toNat]
  rsl 2711 5488 x0 d0
  rw [e1] at d0
  rjf 2712
  ralu 2713
  rsl 2714 5472 x1 d1
  rw [e2] at d1
  rdl 2715 v (hv.hdr.win.rwin.sub (o' := v) (k' := 1) (by omega) (by omega) (by decide)) x2 d2
  have d2' : x2.toNat = 0 := d2.trans free
  have z2 : x2 = 0 := UInt64.toNat_inj.mp d2'
  subst z2
  ralus 2716 2717
  rjf 2718
  rsl 2719 5472 x3 d3
  rw [e2] at d3
  rdl 2720 (v + 80) (hv.hdr.win.rwin.sub (o' := v + 80) (k' := 8) (by omega) (by omega) (by decide)) x4 d4
  ralus 2721 2722 2723
  rcall 2724 4246
  ralus 4246 4247
  refine run_memset f invoke (M := M) (stk := s) (b := b) (o := v + 88) (n := lenAt b v)
    (by simp [sbpf]) (by simp [sbpf, hmem]) (by simp [sbpf]; uint_omega) (by simp [sbpf]) (by simp [sbpf]; exact d4)
    (by omega) (hv.data _ len (Nat.le_refl _)) (by omega) ?_
  rintro m1 - ⟨hpc1, hfr1, -, hregs, hmem1⟩
  have g6 := hregs 6 (by decide)
  simp [sbpf] at hfr1 g6
  obtain ⟨fr2, hf2, q1, q2, q3⟩ : ∃ fr2, m1.frames = fr2 :: [fr] ∧ fr2.pc = 2724 ∧ fr2.r6 = 0 ∧
      fr2.r7 = x3 := ⟨_, by rw [hfr1, hfr], by simp [frameOf], by simp [frameOf, sbpf],
        by simp [frameOf, sbpf]⟩
  clear hpc hmem hregs hfr1
  have hpc := hpc1
  have dat := hv.data _ len (Nat.le_refl _)
  have imgz : (wipeImg b (v + 88) (lenAt b v)).size = b.size := wipeImg_size fit
  have rw1 : RWin (wipe M (v + 88) (lenAt b v)) (wipeImg b (v + 88) (lenAt b v)) v 1 :=
    (hv.hdr.win.rwin.sub (o' := v) (k' := 1) (by omega) (by omega) (by decide)).wipe dat fit
  have wr1 : WritableAt (wipe M (v + 88) (lenAt b v)) v :=
    setBytes_writable.mpr (hv.hdr.win.sub (o' := v) (k' := 1) (by omega) (by omega) (by decide)).writable
  have back1 := put_same rw1
  rw [show loadLE (wipeImg b (v + 88) (lenAt b v)) v 1 = 0 from
    (wipeImg_out fit (Or.inl (by omega))).trans free] at back1
  generalize wipe M (v + 88) (lenAt b v) = W at *
  ralu 4249
  refine Always.ret (pc := 4250) (by simp [sbpf, hpc]) (i4250 f) (fr := fr2) (rest := [fr])
    (by simp [sbpf, hf2]) ?_
  refine Always.win_store (M := W) (b := wipeImg b (v + 88) (lenAt b v)) (stk := s) (o := v) (pc := 2725)
    (by simp [sbpf, q1]) (i2725 f) (by simp [sbpf, hmem1]) (rw1.win wr1) (by omega) ?_ ?_
  · simp only [sbpf, q3]; uint_omega
  simp only [sbpf, Operand.sx, q2, MemSz.bytes]
  refine Always.next_at (pc := 2726) (by simp [sbpf, q1]) (i2726 f)
    (exec_ja_to (pc := 2726) (t := 1539) (by simp [sbpf, q1]) (by decide +kernel)) ?_
  refine Always.reg (pc := 1539) (v := 26) (by simp [sbpf]) (i1539 f) (by alu_effect) (by simp [sbpf, Operand.sx]; try rfl) ?_
  refine Always.next_at (pc := 1540) (by simp [sbpf]) (i1540 f)
    (exec_ja_to (pc := 1540) (t := 1655) (by simp [sbpf]) (by decide +kernel)) ?_
  exact run_ok f invoke (s := s) (by simp [sbpf]) (by simp [sbpf]) back (by simp [sbpf]) (by simp [sbpf, back1])
    (fun m' h1 h2 => k m' s h1 h2)

/-! ## From pc 2460 to the exit, both ways -/

/-- What a successful settlement leaves in account memory. -/
inductive Settled (M : Memory) (b : ByteArray) (v o t want status absent isOwner bps rent : Nat) :
    Memory → Prop where
  /-- Nothing above the rent minimum: memory untouched. -/
  | nothing : payout (Closes want status absent) (lam b v) rent = 0 →
      Settled M b v o t want status absent isOwner bps rent M
  /-- Vault kept: everything above the rent minimum is paid out. -/
  | kept : ¬ Closes want status absent → lam b v - rent ≠ 0 →
      Payable b v o t (lam b v - rent) (feeOf isOwner bps (lam b v - rent)) →
      Settled M b v o t want status absent isOwner bps rent
        (settledMem M b v o t (lam b v - rent) (feeOf isOwner bps (lam b v - rent)))
  /-- Vault closed: the whole balance is paid out, the fee is still on the
  part above the rent minimum, and the vault's data is zeroed. -/
  | closed : Closes want status absent → lam b v ≠ 0 →
      Payable b v o t (lam b v) (feeOf isOwner bps (lam b v - rent)) →
      Settled M b v o t want status absent isOwner bps rent
        (wipe (settledMem M b v o t (lam b v) (feeOf isOwner bps (lam b v - rent)))
          (v + 88) (lenAt b v))

/-- The data of an account after the three lamport writes. -/
theorem settled_acct {M : Memory} {b : ByteArray} {v o t : Nat} (hv : Acct M b v) (ro : Rec M b o)
    (rt : Rec M b t) (hvo : v = o ∨ Apart v o) (hvt : v = t ∨ Apart v t) (pay fee : Nat) :
    Acct (settledMem M b v o t pay fee) (settledImg b v o t pay fee) v ∧
      lenAt (settledImg b v o t pay fee) v = lenAt b v ∧
      byteAt (settledImg b v o t pay fee) v = byteAt b v := by
  have step : ∀ (N : Memory) (c : ByteArray) (r x : Nat), Rec N c r → (v = r ∨ Apart v r) →
      lenAt c v = lenAt b v → c.size = b.size → (∀ j, 0 < j → j ≤ lenAt b v → RWin N c (v + 88) j) →
      lenAt (storeLE c (r + 72) x 8) v = lenAt b v ∧ (storeLE c (r + 72) x 8).size = b.size ∧
        (∀ j, 0 < j → j ≤ lenAt b v →
          RWin (put N (r + 72) x 8) (storeLE c (r + 72) x 8) (v + 88) j) ∧
        byteAt (storeLE c (r + 72) x 8) v = byteAt c v := by
    intro N c r x hr ap l z w
    have fit := hr.fit
    have fv := hv.fit
    refine ⟨?_, by simp [z], fun j h1 h2 => ?_, byte_store c (ap.imp Eq.symm Or.symm) x⟩
    · rw [← l]
      exact loadLE_storeLE_disjoint _ _ _ _ _ _ (by rcases ap with h | h | h <;> omega)
    · exact (w j h1 h2).put (hr.win.rwin.sub (by omega) (by omega) (by decide)) (by omega) x
  obtain ⟨l1, z1, w1, y1⟩ := step M b v (lam b v - pay) hv.hdr (Or.inl rfl) rfl rfl hv.data
  have ro1 := ro.put hv.hdr (lam b v - pay)
  obtain ⟨l2, z2, w2, y2⟩ := step _ _ o (lam (storeLE b (v + 72) (lam b v - pay) 8) o + (pay - fee))
    ro1 hvo l1 z1 w1
  have rt2 := (rt.put hv.hdr (lam b v - pay)).put ro1
    (lam (storeLE b (v + 72) (lam b v - pay) 8) o + (pay - fee))
  have fit := hv.fit
  have hdr := settled_rec hv.hdr ro rt hv.hdr pay fee
  by_cases z : fee = 0
  · simp only [settledMem, settledImg, ite_eq_left z] at hdr ⊢
    exact ⟨⟨hdr, by rw [l2, z2]; exact fit, by rw [l2]; exact w2⟩, l2, y2.trans y1⟩
  · obtain ⟨l3, z3, w3, y3⟩ := step _ _ t _ rt2 hvt l2 z2 w2
    simp only [settledMem, settledImg, ite_eq_right z] at hdr ⊢
    exact ⟨⟨hdr, by rw [l3, z3]; exact fit, by rw [l3]; exact w3⟩, l3, y3.trans (y2.trans y1)⟩

theorem settle_runs {n want status absent rent bps : Nat} {m : Machine}
    (st : SettleStart 8192 n v o t isOwner want status absent rent bps [fr] M b m)
    (back : fr.pc = 4016) (hv : Acct M b v) (free : byteAt b v = 0) (len : 0 < lenAt b v)
    (hvo : v = o ∨ Apart v o) (hvt : v = t ∨ Apart v t)
    (bad : ∀ m' : Machine, m'.getReg 0 ≠ 0 → Q m' e)
    (k : ∀ m' s M', m'.getReg 0 = 0 → m'.mem = onStack M' s →
      Settled M b v o t want status absent isOwner bps rent M' → Q m' e) :
    Runs f invoke m e Q := by
  refine Always.of_reaches (settle_block f st) ?_
  rintro m1 (⟨z, c, s1⟩ | ⟨z, ok, s1⟩ | ⟨z, no, code, hc, er⟩)
  · obtain ⟨s, hm, _⟩ := s1.mem
    refine Always.of_reaches (nothing_due f s1) ?_
    rintro m2 ⟨er, hm2⟩
    obtain ⟨j, m', -, hx, e0, em⟩ := code_exits f (Or.inr (Or.inr rfl)) er back
    exact Always.of_exitsIn hx (k m' s M e0 (em.trans (hm2.trans hm)) (.nothing z))
  · by_cases c : Closes want status absent
    · simp only [payout, ite_eq_left c] at z ok s1
      obtain ⟨a1, a2, a3⟩ := settled_acct hv st.ownerDest st.treasury hvo hvt (lam b v)
        (feeOf isOwner bps (lam b v - rent))
      refine close_wipes f invoke st.room back s1 a1 (a3.trans free) (by rw [a2]; exact len) ?_
      intro m' s h0 hm
      rw [a2] at hm
      exact k m' s _ h0 hm (.closed c z ok)
    · simp only [payout, ite_eq_right c] at z ok s1
      obtain ⟨s, hm, _⟩ := s1.mem
      refine Always.of_reaches (kept_open f st.room s1) ?_
      rintro m2 ⟨p, q, h5, hm2⟩
      exact run_ok f invoke p q back h5 (hm2.trans hm) fun m' h0 hm' => k m' s _ h0 hm' (.kept c z ok)
  · obtain ⟨j, m', -, hx, e0, em⟩ := code_exits f (by omega) er back
    refine Always.of_exitsIn hx (bad m' ?_)
    rw [e0]; rcases hc with rfl | rfl <;> decide

end

end Zappos01

end BytecodeProofs
