-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.FullInput
import Svm.Proof.AlignedInput
import Svm.Proof.Lib.Post

/-!
# The runtime's serializer produces well-formed input

`Input M b` (Input.lean) is what the entrypoint proofs assume about
memory. Here it is *derived* from lean-svm's `serializeParameters`, the
function the runtime model itself uses to build the input region, for
every instruction, every account list (up to the runtime's 255), every
duplicate pattern and all layouts: one flat buffer, SIMD-0460 regions
(`vasAdjust`), and directly mapped account data (`directMapping`), with or
without the trailing account pointers (`directAccountPointers`).

The proof follows the serializer's loop with the *image* `b`: the bytes a
program would see at offsets `0, 1, …` if the growth gaps read as the
account data followed by zeros.
-/

namespace BytecodeProofs
open Svm Serialize

/-! ## Bytes -/

theorem get!_append_left (a b : ByteArray) {j : Nat} (h : j < a.size) :
    (a ++ b).get! j = a.get! j := by
  have h' : j < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getByte_eq, getByte_eq, getElem!_pos (a ++ b) j h', getElem!_pos a j h]
  exact ByteArray.getElem_append_left h

theorem get!_append_right (a b : ByteArray) (j : Nat) (h : j < b.size) :
    (a ++ b).get! (a.size + j) = b.get! j := by
  have h' : a.size + j < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getByte_eq, getByte_eq, getElem!_pos (a ++ b) (a.size + j) h', getElem!_pos b j h,
    ByteArray.getElem_append_right (by omega)]
  congr 1; omega

theorem loadLE_append (a b : ByteArray) {o k : Nat} (h : o + k ≤ a.size) :
    loadLE (a ++ b) o k = loadLE a o k :=
  Svm.loadLE_congr _ _ fun i _ hi => get!_append_left a b (by omega)

theorem size_zeros (n : Nat) : (zeros n).size = n := by simp [zeros, Bytes.size_mk]
theorem size_u64le (n : Nat) : (u64le n).size = 8 := by
  simp [Bytes.u64le, Bytes.le, Bytes.zeros, Bytes.size_mk]

theorem get!_zeros (n j : Nat) : (zeros n).get! j = 0 := by
  show (Array.replicate n (0 : UInt8))[j]! = 0
  by_cases h : j < n
  · rw [getElem!_pos (Array.replicate n (0 : UInt8)) j (by simpa using h)]; simp
  · rw [getElem!_neg (Array.replicate n (0 : UInt8)) j (by simpa using h)]; rfl

/-! ## The image of a serialization in progress -/

/-- The region being filled holds the tail of the image `b`, and all
closed regions end before it. -/
structure Img (s : St) (b : ByteArray) : Prop where
  start : s.regionStart ≤ s.buf.size
  size : s.regionsEnd + (s.buf.size - s.regionStart) = b.size
  bytes : ∀ j, j < s.buf.size - s.regionStart →
    b.get! (s.regionsEnd + j) = s.buf.get! (s.regionStart + j)
  mono : ∀ (i : Nat) (d : RegionDesc), s.regions[i]? = some d → d.vaddrOffset + d.addressSpaceReserved ≤ s.regionsEnd

/-- `[o, o+k)` of the image lies in the region being filled, or in one
closed writable metadata region. -/
def Cover (s : St) (b : ByteArray) (o k : Nat) : Prop :=
  o + k ≤ b.size ∧ (s.regionsEnd ≤ o ∨ ∃ (i : Nat) (d : RegionDesc), s.regions[i]? = some d ∧ d.account = none ∧
    d.direct = false ∧ d.writable = true ∧ d.vaddrOffset ≤ o ∧ o + k ≤ d.vaddrOffset + d.regionSz ∧
    d.regionSz ≤ d.addressSpaceReserved ∧ d.bufOff + d.regionSz ≤ s.buf.size ∧
    d.vaddrOffset + d.regionSz ≤ b.size ∧
    (∀ j, j < d.regionSz → b.get! (d.vaddrOffset + j) = s.buf.get! (d.bufOff + j)) ∧
    (∀ (i' : Nat) (d' : RegionDesc), i' < i → s.regions[i']? = some d' →
      d'.vaddrOffset + d'.addressSpaceReserved ≤ d.vaddrOffset))

theorem Img.push {s : St} {b : ByteArray} (h : Img s b) (x : ByteArray) :
    Img (s.push x) (b ++ x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, h4⟩
  · simp only [St.push, ByteArray.size_append]; omega
  · show s.regionsEnd + ((s.buf ++ x).size - s.regionStart) = _
    simp only [ByteArray.size_append]; omega
  · intro j hj
    show (b ++ x).get! (s.regionsEnd + j) = (s.buf ++ x).get! (s.regionStart + j)
    simp only [St.push, ByteArray.size_append] at hj
    by_cases hlt : j < s.buf.size - s.regionStart
    · rw [get!_append_left _ _ (by omega), get!_append_left _ _ (by omega), h3 j hlt]
    · obtain ⟨k, rfl⟩ : ∃ k, j = s.buf.size - s.regionStart + k := ⟨j - (s.buf.size - s.regionStart), by omega⟩
      rw [show s.regionsEnd + (s.buf.size - s.regionStart + k) = b.size + k by omega,
        show s.regionStart + (s.buf.size - s.regionStart + k) = s.buf.size + k by omega,
        get!_append_right _ _ _ (by omega), get!_append_right _ _ _ (by omega)]

theorem Cover.push {s : St} {b : ByteArray} {o k : Nat} (h : Cover s b o k) (x : ByteArray) :
    Cover (s.push x) (b ++ x) o k := by
  obtain ⟨h0, h⟩ := h
  refine ⟨by rw [ByteArray.size_append]; omega, ?_⟩
  rcases h with h | ⟨i, d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  · exact Or.inl h
  · refine Or.inr ⟨i, d, h1, h2, h3, h4, h5, h6, h7, ?_, ?_, ?_, h11⟩
    · simp only [St.push, ByteArray.size_append]; omega
    · rw [ByteArray.size_append]; omega
    · intro j hj
      show _ = (s.buf ++ x).get! _
      rw [get!_append_left _ _ (by omega), get!_append_left _ _ (by omega), h10 j hj]

theorem Cover.sub {s : St} {b : ByteArray} {o k o' k' : Nat} (h : Cover s b o k) (lo : o ≤ o')
    (hi : o' + k' ≤ o + k) : Cover s b o' k' := by
  obtain ⟨h0, h⟩ := h
  refine ⟨by omega, ?_⟩
  rcases h with h | ⟨i, d, h1, h2, h3, h4, h5, h6, h7⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨i, d, h1, h2, h3, h4, by omega, by omega, h7⟩

/-- The metadata region that closing `s` creates. -/
def metaRegion (s : St) : RegionDesc :=
  { bufOff := s.regionStart, regionSz := s.buf.size - s.regionStart,
    addressSpaceReserved := s.buf.size - s.regionStart, writable := true,
    vaddrOffset := s.regionsEnd, account := none, direct := false }

/-- A window covered before the open region is closed is covered by a
closed region afterwards, whatever is appended. -/
theorem Cover.closed {s : St} {b : ByteArray} (hi : Img s b) {o k : Nat} (h : Cover s b o k)
    {s' : St} {y x : ByteArray} {rest : Array RegionDesc}
    (hb : s'.buf = s.buf ++ y) (hr : s'.regions = s.regions.push (metaRegion s) ++ rest) :
    Cover s' (b ++ x) o k := by
  obtain ⟨a1, a2, a3, a4⟩ := hi
  obtain ⟨h0, h⟩ := h
  have old : ∀ (i : Nat) (d : RegionDesc), s.regions[i]? = some d → s'.regions[i]? = some d := by
    intro i d hd
    have hlt := (Array.getElem?_eq_some_iff.mp hd).1
    rw [hr, Array.getElem?_append_left (by simp; omega), Array.getElem?_push_lt hlt,
      ← Array.getElem?_eq_getElem hlt]
    exact hd
  have new : s'.regions[s.regions.size]? = some (metaRegion s) := by
    rw [hr, Array.getElem?_append_left (by simp)]; simp
  have back : ∀ (i : Nat) (d : RegionDesc), i < s.regions.size → s'.regions[i]? = some d →
      s.regions[i]? = some d := by
    intro i d hlt hd
    rw [hr, Array.getElem?_append_left (by simp; omega), Array.getElem?_push_lt hlt] at hd
    rw [Array.getElem?_eq_getElem hlt]; exact hd
  refine ⟨by rw [ByteArray.size_append]; omega, Or.inr ?_⟩
  rcases h with h | ⟨i, d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  · refine ⟨s.regions.size, metaRegion s, new, rfl, rfl, rfl, h, ?_, Nat.le_refl _, ?_, ?_, ?_, ?_⟩
    · simp only [metaRegion]; omega
    · simp only [metaRegion, hb, ByteArray.size_append]; omega
    · simp only [metaRegion, ByteArray.size_append]; omega
    · intro j hj
      simp only [metaRegion] at hj ⊢
      rw [get!_append_left _ _ (by omega), hb, get!_append_left _ _ (by omega), a3 j hj]
    · intro i' d' hlt hd'
      exact a4 i' d' (back i' d' hlt hd')
  · have hlt := (Array.getElem?_eq_some_iff.mp h1).1
    refine ⟨i, d, old i d h1, h2, h3, h4, h5, h6, h7, ?_, ?_, ?_, ?_⟩
    · rw [hb, ByteArray.size_append]; omega
    · rw [ByteArray.size_append]; omega
    · intro j hj
      rw [get!_append_left _ _ (by omega), hb, get!_append_left _ _ (by omega), h10 j hj]
    · intro i' d' hi' hd'
      exact h11 i' d' hi' (back i' d' (by omega) hd')

/-- `[o, o+k)` of the image lies in one closed region of any kind: copied
into the buffer, or (`direct`) the account's own data. -/
def DCover (t : TxnCtx) (instr : InstrInfo) (s : St) (b : ByteArray) (o k : Nat) : Prop :=
  ∃ (i : Nat) (d : RegionDesc), s.regions[i]? = some d ∧
    d.vaddrOffset ≤ o ∧ o + k ≤ d.vaddrOffset + d.regionSz ∧ d.regionSz ≤ d.addressSpaceReserved ∧
    d.vaddrOffset + d.regionSz ≤ b.size ∧
    (d.direct = false → d.bufOff + d.regionSz ≤ s.buf.size ∧
      ∀ j, j < d.regionSz → b.get! (d.vaddrOffset + j) = s.buf.get! (d.bufOff + j)) ∧
    (d.direct = true → ∃ a, d.account.bind (t.instrAccount? instr) = some a ∧
      a.data.size = d.regionSz ∧
      ∀ j, j < d.regionSz → b.get! (d.vaddrOffset + j) = a.data.get! j) ∧
    (∀ (i' : Nat) (d' : RegionDesc), i' < i → s.regions[i']? = some d' →
      d'.vaddrOffset + d'.addressSpaceReserved ≤ d.vaddrOffset)

theorem DCover.extend {t : TxnCtx} {instr : InstrInfo} {s s' : St} {b : ByteArray} {o k : Nat}
    (h : DCover t instr s b o k) {y : ByteArray} (hb : s'.buf = s.buf ++ y)
    (hr : ∀ i, i < s.regions.size → s'.regions[i]? = s.regions[i]?) (x : ByteArray) :
    DCover t instr s' (b ++ x) o k := by
  obtain ⟨i, d, h1, h5, h6, h7, h9, hc, hd, h11⟩ := h
  have hlt := (Array.getElem?_eq_some_iff.mp h1).1
  refine ⟨i, d, (hr i hlt).trans h1, h5, h6, h7, by rw [ByteArray.size_append]; omega, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨c1, c2⟩ := hc z
    refine ⟨by rw [hb, ByteArray.size_append]; omega, fun j hj => ?_⟩
    rw [get!_append_left _ _ (by omega), hb, get!_append_left _ _ (by omega), c2 j hj]
  · intro z
    obtain ⟨a, c1, c2, c3⟩ := hd z
    exact ⟨a, c1, c2, fun j hj => by rw [get!_append_left _ _ (by omega), c3 j hj]⟩
  · intro i' d' hi' hd'
    exact h11 i' d' hi' (by rw [← hr i' (by omega)]; exact hd')

theorem DCover.push {t : TxnCtx} {instr : InstrInfo} {s : St} {b : ByteArray} {o k : Nat}
    (h : DCover t instr s b o k) (x : ByteArray) : DCover t instr (s.push x) (b ++ x) o k :=
  h.extend (s' := s.push x) (y := x) rfl (fun _ _ => rfl) x

theorem DCover.closed {t : TxnCtx} {instr : InstrInfo} {s s' : St} {b : ByteArray} {o k : Nat}
    {y x : ByteArray} {rest : Array RegionDesc} {m : RegionDesc} (h : DCover t instr s b o k)
    (hb : s'.buf = s.buf ++ y) (hr : s'.regions = s.regions.push m ++ rest) :
    DCover t instr s' (b ++ x) o k :=
  h.extend hb (fun i hi => by
    rw [hr, Array.getElem?_append_left (by simp; omega), Array.getElem?_push_lt hi,
      ← Array.getElem?_eq_getElem hi]) x

/-- Readable: in a metadata region or in an account's data. -/
def RCover (t : TxnCtx) (instr : InstrInfo) (s : St) (b : ByteArray) (o k : Nat) : Prop :=
  Cover s b o k ∨ DCover t instr s b o k

theorem RCover.push {t : TxnCtx} {instr : InstrInfo} {s : St} {b : ByteArray} {o k : Nat}
    (h : RCover t instr s b o k) (x : ByteArray) : RCover t instr (s.push x) (b ++ x) o k :=
  h.imp (·.push x) (·.push x)

/-- Closing the open region and mapping an account behind it. `gap` is the
image of the account's region, `x` the bytes of the region opened next. -/
theorem Img.jump {s : St} {b : ByteArray} (hi : Img s b) {s' : St} {y gap x : ByteArray}
    {d : RegionDesc} (hb : s'.buf = s.buf ++ y)
    (hr : s'.regions = s.regions.push (metaRegion s) ++ #[d])
    (hd : d.vaddrOffset = b.size) (hres : d.addressSpaceReserved = gap.size)
    (hst : s'.regionStart + x.size = s'.buf.size)
    (hx : ∀ j, j < x.size → x.get! j = s'.buf.get! (s'.regionStart + j)) :
    Img s' (b ++ gap ++ x) := by
  obtain ⟨a1, a2, a3, a4⟩ := hi
  have hend : s'.regionsEnd = b.size + gap.size := by
    have : s'.regions.back? = some d := by rw [hr]; simp
    simp only [St.regionsEnd, this]; omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [hend]; simp only [ByteArray.size_append]; omega
  · intro j hj
    rw [hend, show b.size + gap.size = (b ++ gap).size by rw [ByteArray.size_append],
      get!_append_right _ _ _ (by omega)]
    exact hx j (by omega)
  · intro i e he
    rw [hend]
    rw [hr] at he
    by_cases h1 : i < s.regions.size
    · rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_push_lt h1,
        ← Array.getElem?_eq_getElem h1] at he
      have := a4 i e he; omega
    · by_cases h2 : i = s.regions.size
      · subst h2
        rw [Array.getElem?_append_left (by simp)] at he
        simp at he; subst he
        simp only [metaRegion]; omega
      · have hlt := (Array.getElem?_eq_some_iff.mp he).1
        have h3 : i = s.regions.size + 1 := by simp at hlt; omega
        subst h3
        rw [Array.getElem?_append_right (by simp)] at he
        simp at he; subst he; omega

/-! ## One account -/

/-- Image of an account's data region: the data and its growth room. -/
def growth (data : ByteArray) : ByteArray := data ++ zeros maxPermittedDataIncrease

theorem growth_size (data : ByteArray) : (growth data).size = data.size + 10240 := by
  simp [growth, ByteArray.size_append, size_zeros, maxPermittedDataIncrease]

theorem append_assoc' (a b c : ByteArray) : a ++ b ++ c = a ++ (b ++ c) := ByteArray.append_assoc

/-- `writeAccount` (aligned ABI) in every layout: the image grows by the
data, the growth room and the padding, and all windows survive. -/
theorem writeAccount_img (cfg : SerializeCfg) {t : TxnCtx} {instr : InstrInfo} {s : St} {b : ByteArray}
    (hi : Img s b) (i : Nat) (data : ByteArray) (c : Bool)
    (ha : ∃ a, t.instrAccount? instr i = some a ∧ a.data = data) :
    Img (writeAccount cfg s i data false c).1
        (b ++ growth data ++ zeros (alignUp data.size 8 - data.size)) ∧
      (∀ o k, Cover s b o k → Cover (writeAccount cfg s i data false c).1
        (b ++ growth data ++ zeros (alignUp data.size 8 - data.size)) o k) ∧
      (∀ o k, DCover t instr s b o k → DCover t instr (writeAccount cfg s i data false c).1
        (b ++ growth data ++ zeros (alignUp data.size 8 - data.size)) o k) ∧
      ∀ n, n ≤ data.size → RCover t instr (writeAccount cfg s i data false c).1
        (b ++ growth data ++ zeros (alignUp data.size 8 - data.size)) b.size n := by
  have hpad : alignUp data.size 8 - data.size ≤ 8 := by simp only [Bytes.alignUp]; omega
  have hz : zeros (maxPermittedDataIncrease + (alignUp data.size 8 - data.size)) =
      zeros maxPermittedDataIncrease ++ zeros (alignUp data.size 8 - data.size) := by
    apply ByteArray.ext; simp [zeros, Array.replicate_append_replicate]
  cases hv : cfg.vasAdjust
  · -- flat
    have e : (writeAccount cfg s i data false c).1 =
        (s.push (growth data)).push (zeros (alignUp data.size 8 - data.size)) := by
      simp only [writeAccount, hv, bpfAlignOfU128]
      simp [St.push, growth, hz, append_assoc']
    rw [e]
    refine ⟨(hi.push _).push _, fun o k h => (h.push _).push _, fun o k h => (h.push _).push _,
      fun n hn => Or.inl (Cover.push ⟨?_, Or.inl ?_⟩ _)⟩
    · rw [ByteArray.size_append, growth_size]; omega
    · have := hi.size
      show s.regionsEnd ≤ _
      omega
  · cases hd : cfg.directMapping
    · have e1 : (writeAccount cfg s i data false c).1.buf =
          s.buf ++ (growth data ++ zeros (alignUp data.size 8 - data.size)) := by
        simp [writeAccount, hv, hd, bpfAlignOfU128, St.push, St.pushRegion, growth, append_assoc',
          maxPermittedDataIncrease]
      have e2 : (writeAccount cfg s i data false c).1.regionStart = (s.buf ++ growth data).size := by
        simp [writeAccount, hv, hd, bpfAlignOfU128, St.push, St.pushRegion, growth, append_assoc',
          maxPermittedDataIncrease]
      obtain ⟨d, e3, d1, d2, d3, d4, d5⟩ : ∃ d, (writeAccount cfg s i data false c).1.regions =
          s.regions.push (metaRegion s) ++ #[d] ∧ d.vaddrOffset = b.size ∧
            d.addressSpaceReserved = (growth data).size ∧ d.regionSz = data.size ∧
            d.direct = false ∧ d.bufOff = s.buf.size := by
        refine ⟨_, by
          simp [writeAccount, hv, hd, bpfAlignOfU128, St.push, St.pushRegion, metaRegion,
            maxPermittedDataIncrease]; rfl, ?_, ?_, rfl, rfl, ?_⟩
        · simp [St.regionsEnd]; have := hi.size; simp only [St.regionsEnd] at this; exact this
        · simp [growth_size]
        · simp [size_zeros]
      have last : (writeAccount cfg s i data false c).1.regions[s.regions.size + 1]? = some d := by
        rw [e3, Array.getElem?_append_right (by simp)]; simp
      have before : ∀ (i' : Nat) (d' : RegionDesc), i' < s.regions.size + 1 →
          (writeAccount cfg s i data false c).1.regions[i']? = some d' →
          d'.vaddrOffset + d'.addressSpaceReserved ≤ d.vaddrOffset := by
        intro i' d' h1 h2
        rw [e3, Array.getElem?_append_left (by simpa using h1)] at h2
        have hz := hi.size
        by_cases h3 : i' < s.regions.size
        · rw [Array.getElem?_push_lt h3, ← Array.getElem?_eq_getElem h3] at h2
          have := hi.mono i' d' h2
          omega
        · obtain rfl : i' = s.regions.size := by omega
          simp at h2; subst h2
          simp only [metaRegion]; omega
      refine ⟨hi.jump e1 e3 d1 d2 ?_ ?_, fun o k h => by
        rw [append_assoc']; exact h.closed hi e1 e3, fun o k h => by
        rw [append_assoc']; exact h.closed e1 e3, fun n hn => Or.inr ⟨_, d, last, by omega, by omega,
          by rw [d2, growth_size]; omega,
          by simp only [ByteArray.size_append, growth_size]; omega, fun _ => ⟨?_, ?_⟩,
          fun z => (by rw [d4] at z; cases z), before⟩⟩
      · rw [e1, e2]; simp only [ByteArray.size_append]; omega
      · intro j hj
        rw [e1, e2, ← append_assoc', get!_append_right _ _ _ hj]
      · rw [e1, d5, d3]; simp only [ByteArray.size_append, growth_size]; omega
      · intro j hj
        rw [d3] at hj
        rw [e1, d1, d5, append_assoc', get!_append_right _ _ _ (by
          simp only [ByteArray.size_append, growth_size]; omega), get!_append_right _ _ _ (by
          simp only [ByteArray.size_append, growth_size]; omega)]
    · have e1 : (writeAccount cfg s i data false c).1.buf = s.buf ++ zeros 8 := by
        simp [writeAccount, hv, hd, bpfAlignOfU128, St.push, St.pushRegion, maxPermittedDataIncrease]
      have e2 : (writeAccount cfg s i data false c).1.regionStart =
          s.buf.size + (8 - (alignUp data.size 8 - data.size)) := by
        simp [writeAccount, hv, hd, bpfAlignOfU128, St.push, St.pushRegion, maxPermittedDataIncrease]
      obtain ⟨d, e3, d1, d2, d3, d4, d5⟩ : ∃ d, (writeAccount cfg s i data false c).1.regions =
          s.regions.push (metaRegion s) ++ #[d] ∧ d.vaddrOffset = b.size ∧
            d.addressSpaceReserved = (growth data).size ∧ d.regionSz = data.size ∧
            d.direct = true ∧ d.account = some i := by
        refine ⟨_, by
          simp [writeAccount, hv, hd, bpfAlignOfU128, St.push, St.pushRegion, metaRegion,
            maxPermittedDataIncrease]; rfl, ?_, ?_, rfl, rfl, ?_⟩
        · simp [St.regionsEnd]; have := hi.size; simp only [St.regionsEnd] at this; exact this
        · simp [growth_size]
        · rfl
      have last : (writeAccount cfg s i data false c).1.regions[s.regions.size + 1]? = some d := by
        rw [e3, Array.getElem?_append_right (by simp)]; simp
      have before : ∀ (i' : Nat) (d' : RegionDesc), i' < s.regions.size + 1 →
          (writeAccount cfg s i data false c).1.regions[i']? = some d' →
          d'.vaddrOffset + d'.addressSpaceReserved ≤ d.vaddrOffset := by
        intro i' d' h1 h2
        rw [e3, Array.getElem?_append_left (by simpa using h1)] at h2
        have hz := hi.size
        by_cases h3 : i' < s.regions.size
        · rw [Array.getElem?_push_lt h3, ← Array.getElem?_eq_getElem h3] at h2
          have := hi.mono i' d' h2
          omega
        · obtain rfl : i' = s.regions.size := by omega
          simp at h2; subst h2
          simp only [metaRegion]; omega
      refine ⟨hi.jump e1 e3 d1 d2 ?_ ?_, fun o k h => by
        rw [append_assoc']; exact h.closed hi e1 e3, fun o k h => by
        rw [append_assoc']; exact h.closed e1 e3, fun n hn => Or.inr ⟨_, d, last, by omega, by omega,
          by rw [d2, growth_size]; omega,
          by simp only [ByteArray.size_append, growth_size]; omega, fun z => (by rw [d4] at z; cases z),
          fun _ => ?_, before⟩⟩
      · rw [e1, e2]; simp only [ByteArray.size_append, size_zeros]; omega
      · intro j hj
        rw [size_zeros] at hj
        rw [e1, e2, Nat.add_assoc, get!_append_right _ _ _ (by rw [size_zeros]; omega)]
        rw [get!_zeros, get!_zeros]
      · obtain ⟨a, ha, rfl⟩ := ha
        refine ⟨a, by rw [d5]; exact ha, d3.symm, fun j hj => ?_⟩
        rw [d3] at hj
        rw [d1, append_assoc', get!_append_right _ _ _ (by
          simp only [ByteArray.size_append, growth_size]; omega),
          get!_append_left _ _ (by rw [growth_size]; omega)]
        exact get!_append_left _ _ hj

/-! ## The account loop -/

theorem recEnd_append (b x : ByteArray) {o : Nat} (h : recEnd b o ≤ b.size) :
    byteAt (b ++ x) o = byteAt b o ∧ recEnd (b ++ x) o = recEnd b o := by
  have h8 := recEnd_ge b o
  have e : byteAt (b ++ x) o = byteAt b o := loadLE_append b x (by omega)
  refine ⟨e, ?_⟩
  by_cases hf : byteAt b o = 255
  · have := recEnd_fresh_ge b o hf
    have e2 : u64At (b ++ x) (o + 80) = u64At b (o + 80) := loadLE_append b x (by omega)
    rw [recEnd_fresh _ _ hf, recEnd_fresh _ _ (e.trans hf), e2]
  · rw [recEnd_dup _ _ hf, recEnd_dup _ _ (by rw [e]; exact hf)]

theorem recOff_append (b x : ByteArray) (i : Nat) (h : recOff b i ≤ b.size) :
    recOff (b ++ x) i = recOff b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have := recOff_succ_ge b i
    simp only [recOff]
    rw [ih (by omega)]
    exact (recEnd_append b x h).2

/-- Largest record: 88 + 10 MiB + 10 KiB + 7 + 8 bytes, rounded. -/
def maxRecord : Nat := 10496112

/-- The record at `r` holds the runtime's account for position `j`: its
flags, address, owner, lamports, data length and data. -/
def HasAccount (t : TxnCtx) (instr : InstrInfo) (b : ByteArray) (j r : Nat) : Prop :=
  ∃ ia k a, instr.accounts[j]? = some ia ∧ t.keys[ia.indexInTxn]? = some k ∧
    t.accounts[ia.indexInTxn]? = some a ∧
    BytesAt b r (AlignedRecord.header ia.isSigner ia.isWritable a.executable k a.owner
      a.lamports a.data.size ++ a.data)

/-- What position `j` says: a full record, or the number of an earlier
position with the same account index. -/
structure Says (t : TxnCtx) (instr : InstrInfo) (b : ByteArray) (j r : Nat) : Prop where
  full : byteAt b r = 255 → HasAccount t instr b j r
  dup : byteAt b r ≠ 255 → byteAt b r < j ∧ ∃ ia ia', instr.accounts[j]? = some ia ∧
    instr.accounts[byteAt b r]? = some ia' ∧ indexByte ia' = indexByte ia

theorem Says.append {t : TxnCtx} {instr : InstrInfo} {b : ByteArray} {j r : Nat}
    (h : Says t instr b j r) (hr : r + 1 ≤ b.size) (x : ByteArray) : Says t instr (b ++ x) j r := by
  have e : byteAt (b ++ x) r = byteAt b r := loadLE_append b x hr
  refine ⟨fun f => ?_, by rw [e]; exact h.dup⟩
  obtain ⟨ia, k, a, h1, h2, h3, h4⟩ := h.full (e ▸ f)
  exact ⟨ia, k, a, h1, h2, h3, h4.append x⟩

/-- After `i` positions of the loop: the image parses as `i` records. -/
structure Rec (t : TxnCtx) (instr : InstrInfo) (i : Nat) (s : St) (b : ByteArray) : Prop where
  img : Img s b
  cnt : count b = instr.accounts.size
  cov0 : Cover s b 0 8
  off : recOff b i = b.size
  mark : ∀ j, j < i → Cover s b (recOff b j) 1
  hdr : ∀ j, j < i → byteAt b (recOff b j) = 255 → Cover s b (recOff b j) 88
  first : 0 < i → byteAt b 8 = 255 ∧
    byteAt b 9 = if (instr.accounts.getD 0 default).isSigner then 1 else 0
  bound : b.size ≤ 8 + i * maxRecord
  says : ∀ j, j < i → Says t instr b j (recOff b j)
  dat : ∀ j, j < i → byteAt b (recOff b j) = 255 → ∀ n, n ≤ u64At b (recOff b j + 80) →
    RCover t instr s b (recOff b j + 88) n

theorem Rec.next {t : TxnCtx} {instr : InstrInfo} {i : Nat} {s s' : St} {b r : ByteArray}
    (h : Rec t instr i s b)
    (img : Img s' (b ++ r)) (keep : ∀ o k, Cover s b o k → Cover s' (b ++ r) o k)
    (keep' : ∀ o k, DCover t instr s b o k → DCover t instr s' (b ++ r) o k)
    (says : Says t instr (b ++ r) i b.size)
    (dat : byteAt (b ++ r) b.size = 255 → ∀ n, n ≤ u64At (b ++ r) (b.size + 80) →
      RCover t instr s' (b ++ r) (b.size + 88) n)
    (hend : recEnd (b ++ r) b.size = (b ++ r).size) (hsz : r.size ≤ maxRecord) (h8 : 8 ≤ r.size)
    (mark : Cover s' (b ++ r) b.size 1)
    (hdr : byteAt (b ++ r) b.size = 255 → Cover s' (b ++ r) b.size 88)
    (first : i = 0 → byteAt (b ++ r) b.size = 255 ∧ byteAt (b ++ r) (b.size + 1) =
      if (instr.accounts.getD 0 default).isSigner then 1 else 0) :
    Rec t instr (i + 1) s' (b ++ r) := by
  obtain ⟨_, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  have hi : recOff (b ++ r) i = b.size := by rw [recOff_append b r i (by omega), a4]
  have old : ∀ j, j < i → recOff (b ++ r) j = recOff b j ∧
      byteAt (b ++ r) (recOff b j) = byteAt b (recOff b j) := by
    intro j hj
    have h1 := recOff_mono b (show j + 1 ≤ i from hj)
    have h2 := recOff_succ_ge b j
    exact ⟨recOff_append b r j (by omega), loadLE_append b r (by omega)⟩
  have h0 := recOff_ge b i
  refine ⟨img, ?_, keep _ _ a3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← a2]; exact loadLE_append b r (by omega)
  · simp only [recOff, hi]; exact hend
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · rw [(old j h).1]; exact keep _ _ (a5 j h)
    · subst h; rw [hi]; exact mark
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · rw [(old j h).1, (old j h).2]; exact fun hf => keep _ _ (a6 j h hf)
    · subst h; rw [hi]; exact hdr
  · intro _
    by_cases hz : i = 0
    · subst hz
      have hb : b.size = 8 := a4.symm
      have := first rfl
      rwa [hb] at this
    · have := a7 (by omega)
      rw [show byteAt (b ++ r) 8 = byteAt b 8 from loadLE_append b r (by omega),
        show byteAt (b ++ r) 9 = byteAt b 9 from loadLE_append b r (by omega)]
      exact this
  · rw [ByteArray.size_append, Nat.add_mul]; omega
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · have h1 := recOff_mono b (show j + 1 ≤ i from h)
      have h2 := recOff_succ_ge b j
      rw [(old j h).1]; exact (a9 j h).append (by omega) r
    · subst h; rw [hi]; exact says
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · rw [(old j h).1, (old j h).2]
      intro hf n hn
      have h1 := recOff_mono b (show j + 1 ≤ i from h)
      have h2 := recEnd_fresh_ge b _ hf
      have h3 : recOff b (j + 1) = recEnd b (recOff b j) := rfl
      have e : u64At (b ++ r) (recOff b j + 80) = u64At b (recOff b j + 80) :=
        loadLE_append b r (by omega)
      exact (a10 j h hf n (e ▸ hn)).imp (keep _ _) (keep' _ _)
    · subst h; rw [hi]; exact dat

/-- A repeated account: its first position, padded to 8 bytes. -/
theorem Rec.duplicate {t : TxnCtx} {instr : InstrInfo} {i first : Nat} {s : St} {b : ByteArray}
    (h : Rec t instr i s b) (hi : 0 < i) (hf : first < 255) (hlt : first < i)
    (same : ∃ ia ia', instr.accounts[i]? = some ia ∧ instr.accounts[first]? = some ia' ∧
      indexByte ia' = indexByte ia) :
    ∃ b', Rec t instr (i + 1) (s.push (ByteArray.mk #[UInt8.ofNat first] ++ zeros 7)) b' := by
  refine ⟨b ++ (ByteArray.mk #[UInt8.ofNat first] ++ zeros 7), ?_⟩
  have hs : (ByteArray.mk #[UInt8.ofNat first] ++ zeros 7).size = 8 := by
    simp [ByteArray.size_append, size_zeros, Bytes.size_mk]
  have hb : byteAt (b ++ (ByteArray.mk #[UInt8.ofNat first] ++ zeros 7)) b.size = first := by
    have e := get!_append_right b (ByteArray.mk #[UInt8.ofNat first] ++ zeros 7) 0 (by omega)
    have e2 := get!_append_left (ByteArray.mk #[UInt8.ofNat first]) (zeros 7) (j := 0) (by simp [Bytes.size_mk])
    simp only [byteAt, loadLE, Nat.mul_zero, Nat.add_zero] at e ⊢
    rw [e, e2]
    show (UInt8.ofNat first).toNat = first
    rw [UInt8.toNat_ofNat']; omega
  have hsz := h.img.size
  have hb' := hb
  have hb : byteAt (b ++ (ByteArray.mk #[UInt8.ofNat first] ++ zeros 7)) b.size ≠ 255 := by omega
  refine h.next (h.img.push _) (fun o k c => c.push _) (fun o k c => c.push _)
    ⟨fun h => absurd h hb, fun _ => by rw [hb']; exact ⟨hlt, same⟩⟩ (fun h => absurd h hb) ?_
    (by rw [hs]; decide) (by omega) ?_ (fun h => absurd h hb) (by omega)
  · rw [recEnd_dup _ _ hb, ByteArray.size_append, hs]
  · refine ⟨by rw [ByteArray.size_append]; omega, Or.inl ?_⟩
    show s.regionsEnd ≤ _
    omega

theorem header_bytes (sg w e : Bool) (k o : Pubkey) (l d : Nat) (hd : d < 2 ^ 64) :
    byteAt (AlignedRecord.header sg w e k o l d) 0 = 255 ∧
    byteAt (AlignedRecord.header sg w e k o l d) 1 = (if sg then 1 else 0) ∧
    u64At (AlignedRecord.header sg w e k o l d) 80 = d := by
  have hs := AlignedRecord.header_size sg w e k o l d
  refine ⟨?_, ?_, ?_⟩
  · simp only [AlignedRecord.header, append_assoc', byteAt]
    rw [loadLE_append _ _ (by decide)]; rfl
  · simp only [AlignedRecord.header, append_assoc', byteAt]
    rw [← append_assoc', loadLE_append _ _ (by cases sg <;> decide)]
    cases sg <;> rfl
  · have h := BytesAt.right (ByteArray.mk #[0xff] ++ Serialize.flag sg ++ Serialize.flag w ++ Serialize.flag e ++ zeros 4 ++
      k.bytes ++ o.bytes ++ u64le l) (u64le d)
    have e80 : (ByteArray.mk #[0xff] ++ Serialize.flag sg ++ Serialize.flag w ++ Serialize.flag e ++ zeros 4 ++
        k.bytes ++ o.bytes ++ u64le l).size = 80 := by
      simp [Serialize.flag, u64le, Bytes.le, zeros, Bytes.size_mk, Pubkey.size_eq]
    rw [e80] at h
    exact AlignedInput.read_word h hd

/-- A first reference: header, data, growth room, padding, rent epoch. -/
theorem Rec.fresh {t : TxnCtx} {instr : InstrInfo} {i : Nat} {s : St} {b : ByteArray}
    (h : Rec t instr i s b)
    (cfg : SerializeCfg) (sg w e c : Bool) (k o : Pubkey) (l rent : Nat) (data : ByteArray)
    (hdata : data.size ≤ maxPermittedDataLength)
    (h0 : i = 0 → sg = (instr.accounts.getD 0 default).isSigner)
    (what : ∃ ia, instr.accounts[i]? = some ia ∧ t.keys[ia.indexInTxn]? = some k ∧
      t.accounts[ia.indexInTxn]? = some ⟨l, data, o, e⟩ ∧ ia.isSigner = sg ∧ ia.isWritable = w) :
    ∃ b', Rec t instr (i + 1)
      ((writeAccount cfg (s.push (AlignedRecord.header sg w e k o l data.size)) i data false c).1.push
        (u64le rent)) b' := by
  simp only [maxPermittedDataLength] at hdata
  have hH := AlignedRecord.header_size sg w e k o l data.size
  have hH : (AlignedRecord.header sg w e k o l data.size).size = 88 := hH
  obtain ⟨b1, b2, b3⟩ := header_bytes sg w e k o l data.size (by omega)
  obtain ⟨i2, k2, k3, k4⟩ := writeAccount_img cfg (t := t) (instr := instr)
    (h.img.push (AlignedRecord.header sg w e k o l data.size)) i data c (by
      obtain ⟨ia, w1, _, w3, _⟩ := what
      exact ⟨_, by simp only [TxnCtx.instrAccount?, w1, Option.bind_some]; exact w3, rfl⟩)
  have what : ∃ ia k' a, instr.accounts[i]? = some ia ∧ t.keys[ia.indexInTxn]? = some k' ∧
      t.accounts[ia.indexInTxn]? = some a ∧ a.data = data ∧
      AlignedRecord.header ia.isSigner ia.isWritable a.executable k' a.owner a.lamports a.data.size =
        AlignedRecord.header sg w e k o l data.size := by
    obtain ⟨ia, w1, w2, w3, rfl, rfl⟩ := what
    exact ⟨ia, k, _, w1, w2, w3, rfl, rfl⟩
  generalize AlignedRecord.header sg w e k o l data.size = H at *
  refine ⟨b ++ (H ++ (growth data ++ (zeros (alignUp data.size 8 - data.size) ++ u64le rent))), ?_⟩
  have assoc : b ++ (H ++ (growth data ++ (zeros (alignUp data.size 8 - data.size) ++ u64le rent))) =
      b ++ H ++ growth data ++ zeros (alignUp data.size 8 - data.size) ++ u64le rent := by
    simp only [append_assoc']
  have at0 : ∀ a n, a + n ≤ 88 → loadLE (b ++ (H ++ (growth data ++
      (zeros (alignUp data.size 8 - data.size) ++ u64le rent)))) (b.size + a) n = loadLE H a n := by
    intro a n han
    rw [(BytesAt.right b _).loadLE_eq a n (by simp only [ByteArray.size_append]; omega)]
    exact loadLE_append _ _ (by omega)
  have hmod := recOff_mod b i
  rw [h.off] at hmod
  have hsz : (H ++ (growth data ++ (zeros (alignUp data.size 8 - data.size) ++ u64le rent))).size =
      (data.size + 7) / 8 * 8 + 10336 := by
    simp only [ByteArray.size_append, hH, growth_size, size_zeros, size_u64le, Bytes.alignUp]; omega
  have f255 := (at0 0 1 (by decide)).trans b1
  rw [Nat.add_zero] at f255
  have open1 : Cover (s.push H) (b ++ H) b.size 88 := by
    have := h.img.size
    refine ⟨by rw [ByteArray.size_append]; omega, Or.inl ?_⟩
    show s.regionsEnd ≤ _
    omega
  have cov : ∀ o k, Cover (s.push H) (b ++ H) o k → Cover ((writeAccount cfg (s.push H) i data false c).1.push
      (u64le rent)) (b ++ (H ++ (growth data ++ (zeros (alignUp data.size 8 - data.size) ++ u64le rent)))) o k := by
    intro o k c; rw [assoc]; exact (k2 o k c).push _
  have e80 := (at0 80 8 (by decide)).trans b3
  refine h.next (by rw [assoc]; exact i2.push _) (fun o k c => cov o k (c.push _))
    (fun o k c => by rw [assoc]; exact (k3 o k (c.push _)).push _)
    ⟨fun _ => ?_, fun h => absurd f255 h⟩ (fun _ n hn => ?_) ?_ ?_ (by omega)
    ((cov _ _ open1).sub (Nat.le_refl _) (by omega)) (fun _ => cov _ _ open1) ?_
  · obtain ⟨ia, k', a, w1, w2, w3, w4, w5⟩ := what
    refine ⟨ia, k', a, w1, w2, w3, ?_⟩
    rw [w5, w4]
    have := BytesAt.middle b (H ++ data) (zeros maxPermittedDataIncrease ++
      (zeros (alignUp data.size 8 - data.size) ++ u64le rent))
    simpa only [growth, append_assoc'] using this
  · rw [u64At, e80] at hn
    have := (k4 n hn).push (u64le rent)
    rw [ByteArray.size_append, hH] at this
    rw [assoc]; exact this
  · rw [recEnd_fresh _ _ f255, ByteArray.size_append, hsz]
    simp only [u64At, e80]; omega
  · rw [hsz]; simp only [maxRecord]; omega
  · intro hz
    exact ⟨f255, by rw [← h0 hz]; exact (at0 1 1 (by decide)).trans b2⟩

/-! ## Loops with an index -/

theorem forIn_idx {ε β : Type} {I : Nat → β → Prop} (n : Nat) (init : β)
    (f : Nat → β → Except ε (ForInStep β))
    (hf : ∀ i b, i < n → I i b → Post (fun r => ∃ b', r = .yield b' ∧ I (i + 1) b') (f i b))
    (h0 : I 0 init) : Post (I n) (forIn [0:n] init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have key : ∀ k i b, i + k = n → I i b → Post (I n) (forIn (List.range' i k 1) b f) := by
    intro k
    induction k with
    | zero => intro i b hi hb; simp at hi; subst hi; exact Post.pure hb
    | succ k ih =>
      intro i b hi hb
      rw [List.range'_succ, List.forIn_cons]
      refine Post.bind _ (hf i b (by omega) hb) ?_
      rintro r ⟨b', rfl, hb'⟩
      exact ih (i + 1) b' (by omega) hb'
  have := key n 0 init (by omega) h0
  simpa [Std.Legacy.Range.size] using this

theorem Rec.start (t : TxnCtx) (instr : InstrInfo) (hn : instr.accounts.size ≤ 255) :
    Rec t instr 0 (St.push {} (u64le instr.accounts.size)) (ByteArray.empty ++ u64le instr.accounts.size) := by
  have h0 : Img {} ByteArray.empty := ⟨Nat.le_refl _, rfl, fun j hj => absurd hj (by simp), by simp⟩
  refine ⟨h0.push _, ?_, ?_, ?_, by omega, by omega, by omega, ?_, by omega, by omega⟩
  · exact AlignedInput.read_word (BytesAt.right ByteArray.empty _) (by omega)
  · refine ⟨by rw [ByteArray.size_append, size_u64le]; simp, Or.inl (Nat.zero_le _)⟩
  · rw [ByteArray.size_append, size_u64le]; rfl
  · rw [ByteArray.size_append, size_u64le]; simp

/-! ## From the last state to VM memory -/

/-- A covered window of the finished serialization is a window of the
input region the VM maps. -/
theorem Cover.win {s : St} {b : ByteArray} (hi : Img s b) {o k : Nat} (hk : 0 < k)
    (h : Cover s b o k) {sr : Serialized} (hb : sr.buffer = s.buf)
    (hr : sr.regions = s.regions.push (metaRegion s)) {t : TxnCtx} {instr : InstrInfo} {M : Memory}
    (hM : M.input = sr.inputRegions t instr) : Win M b o k := by
  have c := h.closed hi (s' := { s with regions := sr.regions }) (y := ByteArray.empty)
    (x := ByteArray.empty) (rest := #[]) (by simp) (by simp [hr])
  obtain ⟨_, c⟩ := c
  have hend : St.regionsEnd { s with regions := sr.regions } = b.size := by
    have := hi.size
    simp only [St.regionsEnd, hr] at this ⊢
    simp [metaRegion]
    simp only [St.regionsEnd]; exact this
  rcases c with c | ⟨i, d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  · have := h.1; omega
  simp only [ByteArray.append_empty] at h10
  have h8 : d.bufOff + d.regionSz ≤ sr.buffer.size := by rw [hb]; exact h8
  let reg : InputRegion := ⟨d.vaddrOffset, sr.buffer.extract d.bufOff (d.bufOff + d.regionSz),
    d.addressSpaceReserved, true, d.bufOff⟩
  have hreg : M.input[i]? = some reg := by
    rw [hM, Serialized.inputRegions, Array.getElem?_map, show sr.regions[i]? = some d from h1]
    simp [h3, h4, reg]
  have hsize : reg.data.size = d.regionSz := by
    simp only [reg, ByteArray.size_extract]; omega
  have idx : ∀ j, o ≤ j → j < o + k → M.inputIdx j = i := by
    intro j j1 j2
    have : M.input.findIdx? (fun r => j < r.vaddrOffset + r.addressSpaceReserved) = some i := by
      rw [Array.findIdx?_eq_some_iff_getElem]
      obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.mp hreg
      refine ⟨hlt, ?_, ?_⟩
      · rw [he]; simp only [reg, decide_eq_true_eq]; omega
      · intro i' hi'
        have hlt' : i' < sr.regions.size := by
          have := (Array.getElem?_eq_some_iff.mp h1).1
          simp only at this; omega
        have hd' := h11 i' sr.regions[i'] hi' (Array.getElem?_eq_getElem hlt')
        have e : M.input[i'].vaddrOffset + M.input[i'].addressSpaceReserved =
            sr.regions[i'].vaddrOffset + sr.regions[i'].addressSpaceReserved := by
          simp [hM, Serialized.inputRegions]
        rw [e]; simp only [decide_eq_true_eq]; omega
    simp only [Memory.inputIdx, this, Option.getD_some]
  refine ⟨reg, by rw [idx o (Nat.le_refl _) (by omega)]; exact hreg, rfl, h5, by rw [hsize]; exact h6, ?_⟩
  intro j j1 j2
  refine ⟨by rw [idx j j1 j2, idx o (Nat.le_refl _) (by omega)], ?_⟩
  have e := h10 (j - d.vaddrOffset) (by omega)
  rw [show d.vaddrOffset + (j - d.vaddrOffset) = j by omega] at e
  show (sr.buffer.extract _ _).get! (j - d.vaddrOffset) = _
  rw [getByte_extract _ _ _ _ (by rw [ByteArray.size_extract]; omega), hb, e]

/-- The same for a window of account data. -/
theorem DCover.win {s : St} {b : ByteArray} {o k : Nat} {t : TxnCtx} {instr : InstrInfo}
    (h : DCover t instr s b o k) {sr : Serialized} (hb : sr.buffer = s.buf)
    (hr : sr.regions = s.regions.push (metaRegion s)) {M : Memory} (hk : 0 < k)
    (hM : M.input = sr.inputRegions t instr) : RWin M b o k := by
  obtain ⟨i, d, h1, h5, h6, h7, h9, hc, hd, h11⟩ := h
  have hlt := (Array.getElem?_eq_some_iff.mp h1).1
  have h1' : sr.regions[i]? = some d := by
    rw [hr, Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]; exact h1
  obtain ⟨reg, hreg, hv, hres, hsize, hbytes⟩ : ∃ reg, M.input[i]? = some reg ∧
      reg.vaddrOffset = d.vaddrOffset ∧ reg.addressSpaceReserved = d.addressSpaceReserved ∧
      reg.data.size = d.regionSz ∧
      ∀ j, j < d.regionSz → reg.data.get! j = b.get! (d.vaddrOffset + j) := by
    refine ⟨_, by rw [hM, Serialized.inputRegions, Array.getElem?_map, h1']; rfl, rfl, rfl, ?_, ?_⟩
    · cases z : d.direct
      · have := (hc z).1
        simp only [z, Bool.false_eq_true, ite_false, ByteArray.size_extract, hb]; omega
      · obtain ⟨a, c1, c2, _⟩ := hd z
        simp only [z, ite_true, c1, c2]
    · intro j hj
      cases z : d.direct
      · obtain ⟨c1, c2⟩ := hc z
        simp only [z, Bool.false_eq_true, ite_false, hb]
        rw [getByte_extract _ _ _ _ (by rw [ByteArray.size_extract]; omega), c2 j hj]
      · obtain ⟨a, c1, c2, c3⟩ := hd z
        simp only [z, ite_true, c1, c3 j hj]
  have idx : ∀ j, o ≤ j → j < o + k → M.inputIdx j = i := by
    intro j j1 j2
    have : M.input.findIdx? (fun r => j < r.vaddrOffset + r.addressSpaceReserved) = some i := by
      rw [Array.findIdx?_eq_some_iff_getElem]
      obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.mp hreg
      refine ⟨hlt, ?_, ?_⟩
      · rw [he]; simp only [decide_eq_true_eq]; omega
      · intro i' hi'
        have hlt' : i' < s.regions.size := by omega
        have hd' := h11 i' s.regions[i'] hi' (Array.getElem?_eq_getElem hlt')
        have e : M.input[i'].vaddrOffset + M.input[i'].addressSpaceReserved =
            s.regions[i'].vaddrOffset + s.regions[i'].addressSpaceReserved := by
          simp [hM, Serialized.inputRegions, hr, Array.getElem_push, hlt']
        rw [e]; simp only [decide_eq_true_eq]; omega
    simp only [Memory.inputIdx, this, Option.getD_some]
  refine ⟨reg, by rw [idx o (Nat.le_refl _) (by omega)]; exact hreg, by omega, by omega, ?_⟩
  intro j j1 j2
  refine ⟨by rw [idx j j1 j2, idx o (Nat.le_refl _) (by omega)], ?_⟩
  rw [hbytes _ (by omega), hv, show d.vaddrOffset + (j - d.vaddrOffset) = j by omega]

/-- What the finished serialization looks like: `n` records, then the data
length, the data, the program id and some tail (account pointers). -/
structure Done (t : TxnCtx) (instr : InstrInfo) (sr : Serialized) (b : ByteArray) : Prop where
  fin : ∃ s s0 b0 x, Rec t instr instr.accounts.size s0 b0 ∧
    (∃ pk y, t.programKey? instr = some pk ∧ x = pk.bytes ++ y) ∧
    s = s0.push (u64le instr.data.size ++ instr.data ++ x) ∧
    b = b0 ++ (u64le instr.data.size ++ instr.data ++ x) ∧ x.size ≤ 8 * instr.accounts.size + 48 ∧
    sr.buffer = s.buf ∧ sr.regions = s.regions.push (metaRegion s)

/-- What the caller put into the instruction, read off the image. -/
structure Describes (instr : InstrInfo) (b : ByteArray) : Prop where
  count : count b = instr.accounts.size
  dataLen : dataLen b = instr.data.size
  data : ∀ j, j < instr.data.size → byteAt b (dataOff b + 8 + j) = (instr.data.get! j).toNat
  first : 0 < instr.accounts.size → byteAt b 8 = 255 ∧
    byteAt b 9 = if (instr.accounts.getD 0 default).isSigner then 1 else 0

/-- The accounts and the program id, read off the image. -/
structure Carries (t : TxnCtx) (instr : InstrInfo) (b : ByteArray) : Prop where
  says : ∀ j, j < instr.accounts.size → Says t instr b j (recOff b j)
  program : ∃ pk, t.programKey? instr = some pk ∧ BytesAt b (dataOff b + 8 + dataLen b) pk.bytes

theorem Done.input {t : TxnCtx} {instr : InstrInfo} {sr : Serialized} {b : ByteArray}
    (h : Done t instr sr b)
    (hn : instr.accounts.size ≤ 255) (hd : instr.data.size ≤ 2 ^ 20) {M : Memory}
    (hM : M.input = sr.inputRegions t instr) (hs : 0x2000 ≤ M.stack.size) :
    FullInput M b ∧ Describes instr b ∧ Carries t instr b := by
  obtain ⟨s, s0, b0, x, r, hpk, rfl, rfl, hx, hb, hr⟩ := h
  have img := r.img.push (u64le instr.data.size ++ instr.data ++ x)
  have hcnt : count (b0 ++ (u64le instr.data.size ++ instr.data ++ x)) = instr.accounts.size := by
    have := r.cov0.1
    rw [← r.cnt]; exact loadLE_append _ _ (by omega)
  have hoff : dataOff (b0 ++ (u64le instr.data.size ++ instr.data ++ x)) = b0.size := by
    simp only [dataOff, hcnt]
    rw [recOff_append _ _ _ (by rw [r.off]; exact Nat.le_refl _), r.off]
  have slice := BytesAt.right b0 (u64le instr.data.size ++ instr.data ++ x)
  obtain ⟨sl1, _⟩ := slice.split
  obtain ⟨sl2, sl3⟩ := sl1.split
  rw [size_u64le] at sl3
  have hlen : dataLen (b0 ++ (u64le instr.data.size ++ instr.data ++ x)) = instr.data.size := by
    simp only [dataLen, u64At, hoff]
    exact AlignedInput.read_word sl2 (by omega)
  have hsz : (b0 ++ (u64le instr.data.size ++ instr.data ++ x)).size =
      b0.size + (8 + instr.data.size + x.size) := by
    simp only [ByteArray.size_append, size_u64le]
  have hbound := r.bound
  simp only [maxRecord] at hbound
  have win : ∀ {o k}, 0 < k → Cover s0 b0 o k →
      Win M (b0 ++ (u64le instr.data.size ++ instr.data ++ x)) o k :=
    fun hk c => (c.push _).win img hk hb hr hM
  have back : ∀ i, i < instr.accounts.size →
      recOff (b0 ++ (u64le instr.data.size ++ instr.data ++ x)) i = recOff b0 i ∧
      byteAt (b0 ++ (u64le instr.data.size ++ instr.data ++ x)) (recOff b0 i) =
        byteAt b0 (recOff b0 i) := by
    intro i hi
    have h1 := recOff_mono b0 (show i + 1 ≤ instr.accounts.size from hi)
    have h2 := recOff_succ_ge b0 i
    have h3 := r.off
    exact ⟨recOff_append _ _ _ (by omega), loadLE_append _ _ (by omega)⟩
  obtain ⟨pk, y, hpk, hx'⟩ := hpk
  have hps : 32 ≤ x.size := by rw [hx', ByteArray.size_append, pk.size_eq]; omega
  have says : ∀ j, j < instr.accounts.size →
      Says t instr (b0 ++ (u64le instr.data.size ++ instr.data ++ x)) j
        (recOff (b0 ++ (u64le instr.data.size ++ instr.data ++ x)) j) := by
    intro j hj
    have h1 := recOff_mono b0 (show j + 1 ≤ instr.accounts.size from hj)
    have h2 := recOff_succ_ge b0 j
    have h3 := r.off
    rw [(back j hj).1]; exact (r.says j hj).append (by omega) _
  have closed : ∀ {o k}, 0 < k → b0.size ≤ o →
      o + k ≤ (b0 ++ (u64le instr.data.size ++ instr.data ++ x)).size →
      Win M (b0 ++ (u64le instr.data.size ++ instr.data ++ x)) o k := by
    intro o k h1 h2 h3
    refine Cover.win img h1 ⟨h3, Or.inl ?_⟩ hb hr hM
    have := r.img.size
    show s0.regionsEnd ≤ _
    omega
  have pw : RWin M (b0 ++ (u64le instr.data.size ++ instr.data ++ x)) (b0.size + 8 + instr.data.size) 32 :=
    (closed (by decide) (by omega) (by rw [hsz]; omega)).rwin
  refine ⟨⟨⟨⟨by omega, by rw [hoff, hlen, hsz]; omega⟩, win (by decide) r.cov0, ?_, ?_, ?_, hs⟩,
      ?_, ?_, by rw [hoff, hlen]; exact pw, by rw [hoff, hlen, hsz]; omega⟩,
    ⟨hcnt, hlen, ?_, ?_⟩, ⟨says, pk, hpk, ?_⟩⟩
  · intro i hi
    rw [hcnt] at hi
    rw [(back i hi).1]; exact win (by decide) (r.mark i hi)
  · intro i hi hf
    rw [hcnt] at hi
    rw [(back i hi).1] at hf ⊢
    rw [(back i hi).2] at hf
    exact win (by decide) (r.hdr i hi hf)
  · rw [hoff, hlen]
    exact closed (by omega) (Nat.le_refl _) (by rw [hsz]; omega)
  · intro i hi hf n h0 hn
    rw [hcnt] at hi
    rw [(back i hi).1] at hf hn ⊢
    rw [(back i hi).2] at hf
    have h1 := recOff_mono b0 (show i + 1 ≤ instr.accounts.size from hi)
    have h2 := recEnd_fresh_ge b0 _ hf
    have h3 : recOff b0 (i + 1) = recEnd b0 (recOff b0 i) := rfl
    have h4 := r.off
    rw [show u64At _ (recOff b0 i + 80) = u64At b0 (recOff b0 i + 80) from
      loadLE_append _ _ (by omega)] at hn
    rcases (r.dat i hi hf n hn).push (u64le instr.data.size ++ instr.data ++ x) with c | c
    · exact (c.win img h0 hb hr hM).rwin
    · exact c.win hb hr h0 hM
  · intro i hi hf
    rw [hcnt] at hi
    exact ((says i hi).dup hf).1
  · intro j hj
    rw [hoff]
    simp only [byteAt]
    rw [sl3.loadLE_eq j 1 (by omega)]
    simp [loadLE]
  · intro hp
    have h1 := r.first hp
    have h2 := recOff_ge b0 instr.accounts.size
    rw [r.off] at h2
    rw [show byteAt _ 8 = byteAt b0 8 from loadLE_append _ _ (by omega),
      show byteAt _ 9 = byteAt b0 9 from loadLE_append _ _ (by omega)]
    exact h1
  · rw [hoff, hlen]
    have e : u64le instr.data.size ++ instr.data ++ x = u64le instr.data.size ++ instr.data ++ pk.bytes ++ y := by
      rw [hx', append_assoc' _ pk.bytes]
    have := (BytesAt.middle (u64le instr.data.size ++ instr.data) pk.bytes y).prepend b0
    rw [← e, ByteArray.size_append, size_u64le, ← Nat.add_assoc] at this
    exact this

/-! ## The serializer itself -/

theorem push_push (s : St) (x y : ByteArray) : (s.push x).push y = s.push (x ++ y) := by
  simp only [St.push, append_assoc']

theorem duplicate_lt {accounts : Array InstrAccount} {i first : Nat} {a : InstrAccount}
    (h : duplicateOf accounts i a = some first) : first < i := by
  simp only [duplicateOf] at h
  have := (List.findIdx?_eq_some_iff_getElem.mp h).1
  simp only [List.length_take] at this; omega

theorem duplicate_same {accounts : Array InstrAccount} {i first : Nat} {a : InstrAccount}
    (h : duplicateOf accounts i a = some first) :
    ∃ ia', accounts[first]? = some ia' ∧ indexByte ia' = indexByte a := by
  have hlt := duplicate_lt h
  simp only [duplicateOf] at h
  obtain ⟨h1, h2, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  simp only [List.length_take, Array.length_toList] at h1
  refine ⟨accounts[first]'(by omega), Array.getElem?_eq_getElem _, ?_⟩
  simpa using h2

/-- **Every successful serialization in the aligned ABI is `Done`.** -/
theorem run_done (cfg : SerializeCfg) (t : TxnCtx) (instr : InstrInfo)
    (hacc : ∀ (i : Nat) (a : Account), t.accounts[i]? = some a → a.data.size ≤ maxPermittedDataLength) :
    Post (fun sr => ∃ b, Done t instr sr b) (Serialize.run cfg t instr false) := by
  unfold Serialize.run writeParameters
  dsimp only
  split
  · exact ⟨fun a ha => by cases ha⟩
  rename_i hn
  have hn : instr.accounts.size ≤ 255 := by simpa [maxInstrAccounts] using hn
  split
  · rename_i pk hpk
    refine Post.bind (fun b => ∃ im, Rec t instr instr.accounts.size b.1 im) ?_ ?_
    · apply forIn_idx (I := fun (i : Nat) (b : St × Array AccMeta × Array Nat) => ∃ im, Rec t instr i b.1 im)
      · rintro i acc hi ⟨im, hb⟩
        have hia : instr.accounts[i]? = some (instr.accounts.getD i default) := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]; rfl
        split
        · rename_i first hdup
          have := duplicate_lt hdup
          simp only [Bool.false_eq_true, ite_false]
          refine Post.pure ⟨_, rfl, ?_⟩
          obtain ⟨ia', h1, h2⟩ := duplicate_same hdup
          exact hb.duplicate (by omega) (by omega) this ⟨_, ia', hia, h1, h2⟩
        · rename_i hdup
          split
          · rename_i a ha
            split
            · rename_i k hk
              simp only [Bool.false_eq_true, ite_false]
              refine Post.pure ⟨_, rfl, ?_⟩
              exact hb.fresh cfg _ _ _ _ _ _ _ _ _ (hacc _ _ ha) (by intro h; subst h; rfl)
                ⟨_, hia, hk, ha, rfl, rfl⟩
            · exact Post.throw_bind _ _
          · exact Post.throw_bind _ _
      · exact ⟨_, Rec.start t instr hn⟩
    · rintro b ⟨im, hb⟩
      have fin : ∀ (s : St) (x : ByteArray) (sr : Serialized),
          s = b.1.push (u64le instr.data.size ++ instr.data ++ x) →
          (∃ y, x = pk.bytes ++ y) →
          x.size ≤ 8 * instr.accounts.size + 48 → sr.buffer = s.buf →
          sr.regions = s.regions.push (metaRegion s) → ∃ b, Done t instr sr b :=
        fun s x sr h1 ⟨y, h0⟩ h2 h3 h4 => ⟨_, ⟨s, b.1, im, x, hb, ⟨pk, y, hpk, h0⟩, h1, rfl, h2, h3, h4⟩⟩
      split
      · refine Post.bind (fun s => ∃ x, s = b.1.push (u64le instr.data.size ++ instr.data ++ x) ∧
            (∃ y, x = pk.bytes ++ y) ∧ x.size ≤ 8 * instr.accounts.size + 40) ?_ ?_
        · apply forIn_idx (I := fun (i : Nat) (s : St) => ∃ x,
            s = b.1.push (u64le instr.data.size ++ instr.data ++ x) ∧
              (∃ y, x = pk.bytes ++ y) ∧ x.size ≤ 8 * i + 40)
          · rintro i s _ ⟨x, rfl, ⟨y, hy⟩, hx⟩
            refine Post.pure ⟨_, rfl, x ++ u64le (b.2.1.getD i default).vmAddr, ?_, ⟨_, by
              rw [hy, append_assoc']⟩, ?_⟩
            · rw [push_push, append_assoc' _ x]
            · rw [ByteArray.size_append, size_u64le]; omega
          · refine ⟨?tail, ?teq, ⟨?_, ?tpk⟩, ?tsz⟩
            case teq => simp only [push_push, append_assoc']; rfl
            case tpk => rfl
            rw [ByteArray.size_append, size_zeros, Pubkey.size_eq]
            simp only [Bytes.alignUp, bpfAlignOfU128]; omega
        · rintro s ⟨x, hx, hy, hl⟩
          exact Post.pure (fin s x _ hx hy (by omega) rfl rfl)
      · refine Post.pure (fin (((b.1.push (u64le instr.data.size)).push instr.data).push pk.bytes)
          pk.bytes _ (by simp only [push_push, append_assoc'])
          ⟨ByteArray.empty, by simp⟩ ?_ rfl rfl)
        rw [Pubkey.size_eq]; omega
  · exact Post.throw _

/-- The runtime's own size limits. -/
structure Limits (t : TxnCtx) (instr : InstrInfo) : Prop where
  /-- No account holds more than 10 MiB. -/
  accounts : ∀ (i : Nat) (a : Account), t.accounts[i]? = some a → a.data.size ≤ maxPermittedDataLength
  /-- Instruction data is far below 1 MiB (a transaction has 1232 bytes; CPI allows 10 KiB). -/
  data : instr.data.size ≤ 2 ^ 20

/-- **Whatever the runtime serializes is well-formed input**, and it carries
the instruction's accounts, data and program id. -/
theorem serialized_full {cfg : SerializeCfg} {t : TxnCtx} {instr : InstrInfo} {sr : Serialized}
    (hsr : serializeParameters cfg t instr false = .ok sr) (lim : Limits t instr) {M : Memory}
    (hM : M.input = sr.inputRegions t instr) (hs : 0x2000 ≤ M.stack.size) :
    ∃ b, FullInput M b ∧ Describes instr b ∧ Carries t instr b := by
  obtain ⟨b, hb⟩ := (run_done cfg t instr lim.accounts).out sr hsr
  have hn : instr.accounts.size ≤ 255 := by
    by_cases h : instr.accounts.size > maxInstrAccounts
    · have hsr : Serialize.run cfg t instr false = .ok sr := hsr
      unfold Serialize.run at hsr
      simp only [h, ite_true] at hsr
      cases hsr
    · simpa [maxInstrAccounts] using h
  exact ⟨b, hb.input hn lim.data hM hs⟩

theorem serialized_input {cfg : SerializeCfg} {t : TxnCtx} {instr : InstrInfo} {sr : Serialized}
    (hsr : serializeParameters cfg t instr false = .ok sr) (lim : Limits t instr) {M : Memory}
    (hM : M.input = sr.inputRegions t instr) (hs : 0x2000 ≤ M.stack.size) :
    ∃ b, Input M b ∧ Describes instr b := by
  obtain ⟨b, h1, h2, _⟩ := serialized_full hsr lim hM hs
  exact ⟨b, h1.toInput, h2⟩

end BytecodeProofs
