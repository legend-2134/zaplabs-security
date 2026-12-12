-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Store

/-!
# Windows that may be read-only

Account data can sit in a region of its own that is writable only if the
account is. `RWin` is `Win` without the claim that the region is writable.
-/

namespace BytecodeProofs
open Svm

/-- Bytes `[o, o+k)` of the image lie in one region of `M`. -/
def RWin (M : Memory) (b : ByteArray) (o k : Nat) : Prop :=
  ∃ reg, M.input[M.inputIdx o]? = some reg ∧ reg.vaddrOffset ≤ o ∧
    o + k ≤ reg.vaddrOffset + reg.data.size ∧
    ∀ j, o ≤ j → j < o + k → M.inputIdx j = M.inputIdx o ∧
      reg.data.get! (j - reg.vaddrOffset) = b.get! j

/-- The region behind image offset `o` is writable. -/
def WritableAt (M : Memory) (o : Nat) : Prop :=
  ∃ reg, M.input[M.inputIdx o]? = some reg ∧ reg.writable = true

theorem Win.rwin {M : Memory} {b : ByteArray} {o k : Nat} (h : Win M b o k) : RWin M b o k := by
  obtain ⟨reg, a, _, c, d, e⟩ := h
  exact ⟨reg, a, c, d, e⟩

theorem Win.writable {M : Memory} {b : ByteArray} {o k : Nat} (h : Win M b o k) : WritableAt M o := by
  obtain ⟨reg, a, w, _⟩ := h
  exact ⟨reg, a, w⟩

theorem RWin.win {M : Memory} {b : ByteArray} {o k : Nat} (h : RWin M b o k) (w : WritableAt M o) :
    Win M b o k := by
  obtain ⟨reg, a, c, d, e⟩ := h
  obtain ⟨reg', a', w⟩ := w
  rw [a] at a'; cases a'
  exact ⟨reg, a, w, c, d, e⟩

theorem RWin.sub {M : Memory} {b : ByteArray} {o k o' k' : Nat} (h : RWin M b o k) (lo : o ≤ o')
    (hi : o' + k' ≤ o + k) (pos : 0 < k') : RWin M b o' k' := by
  obtain ⟨reg, slot, v, fit, bytes⟩ := h
  have e := (bytes o' lo (by omega)).1
  exact ⟨reg, by rw [e]; exact slot, by omega, by omega, fun j h1 h2 =>
    ⟨by rw [e]; exact (bytes j (by omega) (by omega)).1, (bytes j (by omega) (by omega)).2⟩⟩

theorem setBytes_inputIdx (M : Memory) (i j : Nat) (d : ByteArray) :
    (M.setBytes (.input i) d).inputIdx j = M.inputIdx j := by
  simp only [Memory.setBytes, Memory.inputIdx]
  rw [findIdx?_modify]
  · simp
  · intro x; rfl

/-- Windows survive a change of the bytes `[p, p+w)`, made to the region and
to the image alike. -/
theorem RWin.patch {M : Memory} {b b' D : ByteArray} {o k p w : Nat} {rp : InputRegion}
    (h : RWin M b o k) (hp : RWin M b p w) (sp : M.input[M.inputIdx p]? = some rp)
    (size : D.size = rp.data.size)
    (inside : ∀ j, p ≤ j → j < p + w → D.get! (j - rp.vaddrOffset) = b'.get! j)
    (region : ∀ i, (i < p - rp.vaddrOffset ∨ p - rp.vaddrOffset + w ≤ i) → D.get! i = rp.data.get! i)
    (image : ∀ j, (j < p ∨ p + w ≤ j) → b'.get! j = b.get! j) :
    RWin (M.setBytes (locOf M p).region D) b' o k := by
  obtain ⟨reg, slot, va, fit, bytes⟩ := h
  obtain ⟨rp', sp', vp, fp, bp⟩ := hp
  rw [sp] at sp'; cases sp'
  have hin : (M.setBytes (locOf M p).region D).input =
      M.input.modify (M.inputIdx p) (fun x => { x with data := D }) := rfl
  have idx : ∀ j, (M.setBytes (locOf M p).region D).inputIdx j = M.inputIdx j :=
    fun j => setBytes_inputIdx M _ j D
  by_cases same : M.inputIdx p = M.inputIdx o
  · have : rp = reg := by rw [same, slot] at sp; exact (Option.some.inj sp).symm
    subst this
    refine ⟨{ rp with data := D }, ?_, va, ?_, ?_⟩
    · rw [idx, hin, Array.getElem?_modify, same, ite_eq_left rfl, slot]; rfl
    · simp only [size]; exact fit
    · intro j h1 h2
      refine ⟨by simp only [idx]; exact (bytes j h1 h2).1, ?_⟩
      show D.get! (j - rp.vaddrOffset) = _
      by_cases hj : p ≤ j ∧ j < p + w
      · exact inside j hj.1 hj.2
      · rw [region _ (by omega), image _ (by omega)]; exact (bytes j h1 h2).2
  · refine ⟨reg, ?_, va, fit, ?_⟩
    · rw [idx, hin, Array.getElem?_modify, ite_eq_right same]; exact slot
    · intro j h1 h2
      refine ⟨by simp only [idx]; exact (bytes j h1 h2).1, ?_⟩
      have hj : ¬ (p ≤ j ∧ j < p + w) := fun ⟨a, c⟩ =>
        same ((bp j a c).1.symm.trans (bytes j h1 h2).1)
      rw [image _ (by omega)]; exact (bytes j h1 h2).2

theorem setBytes_writable {M : Memory} {i o : Nat} {d : ByteArray} :
    WritableAt (M.setBytes (.input i) d) o ↔ WritableAt M o := by
  unfold WritableAt
  rw [setBytes_inputIdx]
  simp only [Memory.setBytes, Array.getElem?_modify]
  by_cases h : i = M.inputIdx o
  · rw [ite_eq_left h]
    cases M.input[M.inputIdx o]? <;> simp
  · rw [ite_eq_right h]

theorem RWin.put {M : Memory} {b : ByteArray} {o k p w : Nat} (h : RWin M b o k)
    (hp : RWin M b p w) (hb : p + w ≤ b.size) (v : Nat) :
    RWin (BytecodeProofs.put M p v w) (storeLE b p v w) o k := by
  obtain ⟨rp, sp, vp, fp, bp⟩ := id hp
  have e : M.bytes (locOf M p).region = rp.data := by
    simp only [locOf, Memory.bytes, sp, Option.map_some, Option.getD_some]
  have eo : (locOf M p).off = p - rp.vaddrOffset := by
    simp only [locOf, sp, Option.map_some, Option.getD_some]
  unfold BytecodeProofs.put
  rw [e, eo]
  refine h.patch hp sp (by simp) ?_ ?_ ?_
  · intro j h1 h2
    exact get!_storeLE _ _ _ _ (by omega) hb (by omega) (by omega) (by omega) h1
  · intro i hi; exact getByte_storeLE_outside _ _ _ _ _ (by omega)
  · intro i hi; exact getByte_storeLE_outside _ _ _ _ _ (by omega)

theorem rwin_translate (cfg : MemCfg) {M : Memory} {b : ByteArray} (stk : ByteArray) {o k : Nat}
    (h : RWin M b o k) (ho : o < 2 ^ 32) {addr : U64} (ha : addr.toNat = 0x400000000 + o) :
    (onStack M stk).translate cfg addr k false = some (locOf M o) := by
  obtain ⟨reg, slot, v, fit, _⟩ := h
  obtain ⟨hseg, hoff⟩ := addr_parts addr 4 o (by omega) ho
  have hidx : (onStack M stk).inputIdx o = M.inputIdx o := rfl
  have hin : (onStack M stk).input[M.inputIdx o]? = some reg := slot
  have fits : ¬ reg.data.size - (o - reg.vaddrOffset) < k := by omega
  simp only [Memory.translate, hseg, hoff, hidx, hin]
  simp [fits, locOf, slot]

/-- A write that translates lands where a read would, in a writable region. -/
theorem rwin_translate_write (cfg : MemCfg) {M : Memory} {b : ByteArray} (stk : ByteArray)
    {o k : Nat} (h : RWin M b o k) (ho : o < 2 ^ 32) {addr : U64} {l : Loc}
    (ha : addr.toNat = 0x400000000 + o) (hl : (onStack M stk).translate cfg addr k true = some l) :
    l = locOf M o ∧ WritableAt M o := by
  obtain ⟨reg, slot, v, fit, _⟩ := h
  obtain ⟨hseg, hoff⟩ := addr_parts addr 4 o (by omega) ho
  have hidx : (onStack M stk).inputIdx o = M.inputIdx o := rfl
  have hin : (onStack M stk).input[M.inputIdx o]? = some reg := slot
  have fits : ¬ reg.data.size - (o - reg.vaddrOffset) < k := by omega
  simp only [Memory.translate, hseg, hoff, hidx, hin] at hl
  by_cases w : reg.writable = true
  · simp [fits, w] at hl
    exact ⟨by rw [← hl]; simp [locOf, slot], reg, slot, w⟩
  · simp [w] at hl

theorem locOf_bytes {M : Memory} {b : ByteArray} {o k : Nat} (h : RWin M b o k) (stk : ByteArray) :
    (locOf M o).off + k ≤ ((onStack M stk).bytes (locOf M o).region).size ∧
      loadLE ((onStack M stk).bytes (locOf M o).region) (locOf M o).off k = loadLE b o k := by
  obtain ⟨reg, slot, le, fit, bytes⟩ := h
  have e : (onStack M stk).bytes (.input (M.inputIdx o)) = reg.data := by
    show ((M.input[M.inputIdx o]?).map (·.data)).getD _ = _
    rw [slot]; rfl
  simp only [locOf, e, slot, Option.map_some, Option.getD_some]
  refine ⟨by omega, ?_⟩
  apply loadLE_congr
  intro j hj
  have := (bytes (o + j) (by omega) (by omega)).2
  rwa [show o + j - reg.vaddrOffset = o - reg.vaddrOffset + j by omega] at this

theorem rwin_read (cfg : MemCfg) {M : Memory} {b : ByteArray} (stk : ByteArray) {o k : Nat}
    (h : RWin M b o k) (ho : o < 2 ^ 32) {addr v : U64} (ha : addr.toNat = 0x400000000 + o)
    (hv : v = UInt64.ofNat (loadLE b o k)) :
    (onStack M stk).read? cfg addr k = some v := by
  rw [Memory.read?, rwin_translate cfg stk h ho ha, hv]
  simp only [Option.map_some, Memory.load, loadLE64]
  rw [(locOf_bytes h stk).2]

/-- Writing a byte and then the old byte again leaves the memory as it was. -/
theorem put_back {M : Memory} {b : ByteArray} {o : Nat} (h : RWin M b o 1) (x : Nat) :
    put (put M o x 1) o (loadLE b o 1) 1 = M := by
  obtain ⟨reg, slot, va, fit, bytes⟩ := h
  have hb := (bytes o (Nat.le_refl _) (by omega)).2
  have e1 : put M o x 1 = M.setBytes (.input (M.inputIdx o))
      (storeLE reg.data (o - reg.vaddrOffset) x 1) := by
    simp only [put, locOf, Memory.bytes, slot, Option.map_some, Option.getD_some]
  have s1 : (put M o x 1).input[M.inputIdx o]? =
      some { reg with data := storeLE reg.data (o - reg.vaddrOffset) x 1 } := by
    rw [e1]; simp only [Memory.setBytes, Array.getElem?_modify, ite_true, slot, Option.map_some]
  have e2 : put (put M o x 1) o (loadLE b o 1) 1 = (put M o x 1).setBytes (.input (M.inputIdx o))
      (storeLE (storeLE reg.data (o - reg.vaddrOffset) x 1) (o - reg.vaddrOffset) (loadLE b o 1) 1) := by
    have ix : (put M o x 1).inputIdx o = M.inputIdx o := put_inputIdx _ _ _ _ _
    generalize put M o x 1 = N at s1 ix ⊢
    simp only [put, locOf, ix, Memory.bytes, s1, Option.map_some, Option.getD_some]
  have e3 : storeLE (storeLE reg.data (o - reg.vaddrOffset) x 1) (o - reg.vaddrOffset) (loadLE b o 1) 1
      = reg.data := by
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
  rw [e2, e3, e1]
  simp only [Memory.setBytes]
  congr 1
  apply Array.ext_getElem?
  intro j
  simp only [Array.getElem?_modify]
  by_cases h : M.inputIdx o = j
  · subst h; simp [slot]
  · simp [h]

end BytecodeProofs
