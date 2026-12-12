-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Load
import Svm.Proof.Path

/-!
# The serialized program input, as the entrypoint walks it

The loader writes the instruction's accounts into the input region
(`0x4_0000_0000`) in the aligned ABI. lean-svm's `Serialize.writeParameters`
is the reference; the entrypoint of both programs reads only:

* the account count `n`, a `u64` at offset 0;
* for each account position `i`, starting at offset 8, one byte: `0xff`
  opens a full record, anything else is a duplicate marker of 8 bytes;
* for a full record at `o`, its data length, a `u64` at `o + 80`. The
  record ends at `alignUp (o + 88 + len + 10240) 8 + 8` (header, data,
  10 KiB growth room, padding, `rent_epoch`);
* after the last position, the instruction-data length (`u64`) and the
  data.

`recOff b i` is the offset of position `i`, computed exactly as the
bytecode computes it. `WellFormed b` says the walk stays inside the
buffer; `Input M b` adds that the memory `M` backs the bytes the walk
touches. `Serializer.lean` derives both from lean-svm's serializer, for
every account list and memory layout.

The walk also *writes*: Pinocchio's entrypoint sets the first byte of
every full record (the `0xff` marker, which becomes the borrow state) to
0. `cleared b i` is the buffer after the first `i` positions.
-/

namespace BytecodeProofs
open Svm

/-! ## The walk -/

/-- Byte at `o`. -/
abbrev byteAt (b : ByteArray) (o : Nat) : Nat := loadLE b o 1

/-- Little-endian `u64` at `o`. -/
abbrev u64At (b : ByteArray) (o : Nat) : Nat := loadLE b o 8

/-- End of the account position that starts at `o`. -/
def recEnd (b : ByteArray) (o : Nat) : Nat :=
  if byteAt b o = 255 then (o + u64At b (o + 80) + 10335) / 8 * 8 + 8 else o + 8

/-- Offset of account position `i`. -/
def recOff (b : ByteArray) : Nat → Nat
  | 0 => 8
  | i + 1 => recEnd b (recOff b i)

/-- Number of account positions. -/
abbrev count (b : ByteArray) : Nat := u64At b 0

/-- Offset of the instruction-data length. -/
abbrev dataOff (b : ByteArray) : Nat := recOff b (count b)

/-- Instruction-data length. -/
abbrev dataLen (b : ByteArray) : Nat := u64At b (dataOff b)

/-- The buffer after the entrypoint has visited the first `i` positions:
every full record's marker byte is 0. -/
def cleared (b : ByteArray) : Nat → ByteArray
  | 0 => b
  | i + 1 =>
    if byteAt b (recOff b i) = 255 then storeLE (cleared b i) (recOff b i) 0 1 else cleared b i

/-- A buffer the entrypoint can walk. -/
structure WellFormed (b : ByteArray) : Prop where
  /-- The input region is addressed with 32-bit offsets. -/
  small : b.size < 2 ^ 32
  /-- Every account position, the data length and the data lie in the buffer. -/
  fits : dataOff b + 8 + dataLen b ≤ b.size

/-! ## Facts about the walk -/

theorem recEnd_ge (b : ByteArray) (o : Nat) : o + 8 ≤ recEnd b o := by
  unfold recEnd; split <;> omega

theorem recEnd_fresh (b : ByteArray) (o : Nat) (h : byteAt b o = 255) :
    recEnd b o = (o + u64At b (o + 80) + 10335) / 8 * 8 + 8 := by
  simp [recEnd, h]

theorem recEnd_dup (b : ByteArray) (o : Nat) (h : byteAt b o ≠ 255) : recEnd b o = o + 8 := by
  simp [recEnd, h]

theorem recEnd_fresh_ge (b : ByteArray) (o : Nat) (h : byteAt b o = 255) :
    o + u64At b (o + 80) + 10336 ≤ recEnd b o := by
  rw [recEnd_fresh b o h]; omega

theorem recOff_mono (b : ByteArray) {i j : Nat} (h : i ≤ j) : recOff b i ≤ recOff b j := by
  induction j with
  | zero => cases Nat.le_zero.mp h; exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact Nat.le_trans (ih (by omega)) (Nat.le_trans (Nat.le_add_right _ 8) (recEnd_ge b _))
    · rw [h]; exact Nat.le_refl _

theorem recOff_ge (b : ByteArray) (i : Nat) : 8 + 8 * i ≤ recOff b i := by
  induction i with
  | zero => simp [recOff]
  | succ i ih => have := recEnd_ge b (recOff b i); simp only [recOff]; omega

theorem recOff_succ_ge (b : ByteArray) (i : Nat) : recOff b i + 8 ≤ recOff b (i + 1) :=
  recEnd_ge b _

theorem recOff_mod (b : ByteArray) (i : Nat) : recOff b i % 8 = 0 := by
  induction i with
  | zero => simp [recOff]
  | succ i ih => simp only [recOff, recEnd]; split <;> omega

theorem cleared_size (b : ByteArray) (i : Nat) : (cleared b i).size = b.size := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [cleared]; split <;> simp [ih]

/-- Reads at or past position `i` see the original bytes. -/
theorem cleared_load_ge (b : ByteArray) (i j k : Nat) (h : recOff b i ≤ j) :
    loadLE (cleared b i) j k = loadLE b j k := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hs := recOff_succ_ge b i
    simp only [cleared]
    split
    · rw [loadLE_storeLE_disjoint _ _ _ _ _ _ (Or.inr (by omega))]; exact ih (by omega)
    · exact ih (by omega)

/-- Reads inside the 8-byte slot of a marker, past the marker, see the
original bytes. -/
theorem cleared_load_unaligned (b : ByteArray) (i j k : Nat) (hj : j % 8 ≠ 0)
    (hk : j % 8 + k ≤ 8) : loadLE (cleared b i) j k = loadLE b j k := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hm := recOff_mod b i
    simp only [cleared]
    split
    · rw [loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega)]; exact ih
    · exact ih

/-- Bytes the walk changes: exactly the markers of full records, each
from `0xff` to `0`. -/
theorem cleared_byte (b : ByteArray) (i j : Nat) (hb : recOff b i ≤ b.size) :
    byteAt (cleared b i) j = byteAt b j ∨
      (∃ i' < i, j = recOff b i' ∧ byteAt b j = 255 ∧ byteAt (cleared b i) j = 0) := by
  simp only [byteAt]
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    have hs := recOff_succ_ge b i
    have ih := ih (by omega)
    simp only [cleared]
    split
    · rename_i hf
      by_cases hj : j = recOff b i
      · subst hj
        right
        refine ⟨i, by omega, rfl, hf, ?_⟩
        rw [loadLE_storeLE _ _ _ _ (by rw [cleared_size]; omega)]
      · rw [loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega)]
        rcases ih with h | ⟨i', hi', rfl, h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨i', by omega, rfl, h1, h2⟩
    · rcases ih with h | ⟨i', hi', rfl, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨i', by omega, rfl, h1, h2⟩

/-- Everything in a full record after its marker byte is untouched: key,
owner, lamports, data length, data and growth room. (`a` is the offset
inside the record; lamports are `a = 72, k = 8`.) -/
theorem cleared_record (b : ByteArray) (n i a k : Nat) (hf : byteAt b (recOff b i) = 255)
    (ha : 1 ≤ a) (hk : a + k ≤ 10336 + u64At b (recOff b i + 80)) :
    loadLE (cleared b n) (recOff b i + a) k = loadLE b (recOff b i + a) k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cleared]
    split
    · rw [loadLE_storeLE_disjoint _ _ _ _ _ _ ?_]; · exact ih
      rcases Nat.lt_trichotomy n i with h | h | h
      · have := recOff_mono b (show n + 1 ≤ i from h); have := recOff_succ_ge b n; omega
      · subst h; omega
      · have := recOff_mono b (show i + 1 ≤ n from h)
        have := recEnd_fresh_ge b (recOff b i) hf
        have : recOff b (i + 1) = recEnd b (recOff b i) := rfl
        omega
    · exact ih

/-! ## Input memory, in any layout

`b` is the input as one contiguous image, indexed by offset from
`0x4_0000_0000`. How the VM backs that image depends on features: one
buffer, one region per piece (`virtual_address_space_adjustments`), or
account data mapped directly (`account_data_direct_mapping`). The walk
only touches headers and the trailer, so a layout is described by the
*windows* of `b` that are readable and writable in one piece. -/

/-- Bytes `[o, o+k)` of the image lie in one writable region of `M`. -/
def Win (M : Memory) (b : ByteArray) (o k : Nat) : Prop :=
  ∃ reg, M.input[M.inputIdx o]? = some reg ∧ reg.writable = true ∧ reg.vaddrOffset ≤ o ∧
    o + k ≤ reg.vaddrOffset + reg.data.size ∧
    ∀ j, o ≤ j → j < o + k → M.inputIdx j = M.inputIdx o ∧
      reg.data.get! (j - reg.vaddrOffset) = b.get! j

theorem Win.sub {M : Memory} {b : ByteArray} {o k o' k' : Nat} (h : Win M b o k) (lo : o ≤ o')
    (hi : o' + k' ≤ o + k) (pos : 0 < k') : Win M b o' k' := by
  obtain ⟨reg, slot, w, v, fit, bytes⟩ := h
  have e := (bytes o' lo (by omega)).1
  exact ⟨reg, by rw [e]; exact slot, w, by omega, by omega, fun j h1 h2 =>
    ⟨by rw [e]; exact (bytes j (by omega) (by omega)).1, (bytes j (by omega) (by omega)).2⟩⟩

/-- Physical location of image offset `o`. -/
def locOf (M : Memory) (o : Nat) : Loc :=
  ⟨.input (M.inputIdx o), o - ((M.input[M.inputIdx o]?).map (·.vaddrOffset)).getD 0⟩

/-- `M` with the byte at image offset `o` set to 0. -/
def poke (M : Memory) (o : Nat) : Memory := M.store (locOf M o) 1 0

/-- Memory after the entrypoint has visited the first `i` positions: the
marker byte of every full record among them is 0, nothing else changed. -/
def walkMem (M : Memory) (b : ByteArray) : Nat → Memory
  | 0 => M
  | i + 1 =>
    if byteAt b (recOff b i) = 255 then poke (walkMem M b i) (recOff b i) else walkMem M b i

/-- `M` with another stack. -/
def onStack (M : Memory) (stk : ByteArray) : Memory := { M with stack := stk }

theorem addr_parts (addr : U64) (seg o : Nat) (ha : addr.toNat = seg * 2 ^ 32 + o)
    (ho : o < 2 ^ 32) : (addr >>> 32).toNat = seg ∧ (addr &&& 0xffffffff).toNat = o := by
  constructor
  · rw [UInt64.toNat_shiftRight, show ((32 : UInt64).toNat % 64) = 32 from rfl,
      Nat.shiftRight_eq_div_pow, ha]
    omega
  · rw [UInt64.toNat_and, ha]
    change (seg * 2 ^ 32 + o) &&& (2 ^ 32 - 1) = o
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega

theorem loadLE_congr {a b : ByteArray} (k : Nat) : ∀ {x y : Nat},
    (∀ j, j < k → a.get! (x + j) = b.get! (y + j)) → loadLE a x k = loadLE b y k := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro x y h
    simp only [loadLE]
    rw [show a.get! x = b.get! y from h 0 (by omega), ih (x := x + 1) (y := y + 1)]
    intro j hj
    have := h (j + 1) (by omega)
    rwa [show x + 1 + j = x + (j + 1) by omega, show y + 1 + j = y + (j + 1) by omega]

theorem win_translate (cfg : MemCfg) {M : Memory} {b : ByteArray} (stk : ByteArray) {o k : Nat}
    (h : Win M b o k) (ho : o < 2 ^ 32) (w : Bool) {addr : U64}
    (ha : addr.toNat = 0x400000000 + o) :
    (onStack M stk).translate cfg addr k w = some (locOf M o) := by
  obtain ⟨reg, slot, wr, v, fit, _⟩ := h
  obtain ⟨hseg, hoff⟩ := addr_parts addr 4 o (by omega) ho
  have hidx : (onStack M stk).inputIdx o = M.inputIdx o := rfl
  have hin : (onStack M stk).input[M.inputIdx o]? = some reg := slot
  have fits : ¬ reg.data.size - (o - reg.vaddrOffset) < k := by omega
  simp only [Memory.translate, hseg, hoff, hidx, hin]
  simp [fits, wr, locOf, slot]

/-- A load inside a window reads the image. -/
theorem win_read (cfg : MemCfg) {M : Memory} {b : ByteArray} (stk : ByteArray) {o k : Nat}
    (h : Win M b o k) (ho : o < 2 ^ 32) {addr v : U64} (ha : addr.toNat = 0x400000000 + o)
    (hv : v = UInt64.ofNat (loadLE b o k)) :
    (onStack M stk).read? cfg addr k = some v := by
  rw [Memory.read?, win_translate cfg stk h ho false ha, hv]
  obtain ⟨reg, slot, _, le, _, bytes⟩ := h
  have e : (onStack M stk).bytes (.input (M.inputIdx o)) = reg.data := by
    show ((M.input[M.inputIdx o]?).map (·.data)).getD _ = _
    rw [slot]; rfl
  simp only [Option.map_some, Memory.load, locOf, e, slot, Option.getD_some, loadLE64]
  congr 2
  apply loadLE_congr
  intro j hj
  have := (bytes (o + j) (by omega) (by omega)).2
  rwa [show o + j - reg.vaddrOffset = o - reg.vaddrOffset + j by omega] at this

/-- The marker store. -/
theorem onStack_store_input (M : Memory) (stk : ByteArray) (o : Nat) :
    (onStack M stk).store (locOf M o) 1 0 = onStack (poke M o) stk := rfl

theorem stack_translate (cfg : MemCfg) (hg : cfg.stackGaps = false) (M : Memory)
    (stk : ByteArray) (w : Bool) {s k : Nat} (hk : s + k ≤ stk.size)
    (hs : s < 2 ^ 32) {addr : U64} (ha : addr.toNat = 0x200000000 + s) :
    (onStack M stk).translate cfg addr k w = some ⟨.stack, s⟩ := by
  obtain ⟨hseg, hoff⟩ := addr_parts addr 2 s (by omega) hs
  simp only [Memory.translate, hseg, hoff, hg]
  have hfit : k ≤ stk.size - min s stk.size := by omega
  simp [onStack, hfit]

theorem stack_read (cfg : MemCfg) (hg : cfg.stackGaps = false) (M : Memory)
    (stk : ByteArray) {s k : Nat} (hk : s + k ≤ stk.size)
    (hs : s < 2 ^ 32) {addr : U64} (ha : addr.toNat = 0x200000000 + s) :
    (onStack M stk).read? cfg addr k = some (loadLE64 stk s k) := by
  simp only [Memory.read?, stack_translate cfg hg M stk false hk hs ha]
  rfl

theorem stack_store (M : Memory) (stk : ByteArray) (s k : Nat) (v : U64) :
    (onStack M stk).store ⟨.stack, s⟩ k v = onStack M (storeLE stk s v.toNat k) := rfl

/-! ## Windows survive the walk -/

theorem findIdx?_modify {α : Type} (p : α → Bool) (g : α → α) (hg : ∀ x, p (g x) = p x)
    (a : Array α) (i : Nat) : (a.modify i g).findIdx? p = a.findIdx? p := by
  obtain ⟨l⟩ := a
  simp only [List.modify_toArray, List.findIdx?_toArray]
  induction l generalizing i with
  | nil => simp
  | cons x l ih => cases i <;> simp [List.findIdx?_cons, hg, ih]

theorem poke_inputIdx (M : Memory) (p j : Nat) : (poke M p).inputIdx j = M.inputIdx j := by
  simp only [poke, locOf, Memory.store, Memory.setBytes, Memory.inputIdx]
  rw [findIdx?_modify]
  · simp
  · intro x; rfl

theorem get!_set! (a : ByteArray) (i j : Nat) (v : UInt8) (hi : i < a.size) :
    (a.set! i v).get! j = if j = i then v else a.get! j := by
  obtain ⟨xs⟩ := a
  have hi : i < xs.size := hi
  show (xs.set! i v)[j]! = if j = i then v else xs[j]!
  by_cases h : j = i
  · subst h; simp [hi]
  · by_cases hj : j < xs.size
    · simp [h, hj, Array.getElem!_eq_getD, Array.getD, Array.getElem_setIfInBounds, Ne.symm h]
    · simp [h, hj, Array.getElem!_eq_getD, Array.getD]

theorem Win.poke {M : Memory} {b : ByteArray} {o k p : Nat} (h : Win M b o k) (hp : Win M b p 1)
    (hb : p < b.size) : Win (poke M p) (storeLE b p 0 1) o k := by
  obtain ⟨reg, slot, w, v, fit, bytes⟩ := h
  obtain ⟨rp, sp, _, vp, fp, _⟩ := hp
  have hst : storeLE b p 0 1 = b.set! p 0 := rfl
  have hin : (BytecodeProofs.poke M p).input =
      M.input.modify (M.inputIdx p) (fun x => { x with data := rp.data.set! (p - rp.vaddrOffset) 0 }) := by
    simp only [BytecodeProofs.poke, locOf, Memory.store, Memory.setBytes, Memory.bytes, sp,
      Option.map_some, Option.getD_some]
    rfl
  have hrs : p - rp.vaddrOffset < rp.data.size := by omega
  by_cases same : M.inputIdx p = M.inputIdx o
  · have : rp = reg := by rw [same, slot] at sp; exact (Option.some.inj sp).symm
    subst this
    refine ⟨{ rp with data := rp.data.set! (p - rp.vaddrOffset) 0 }, ?_, w, v, ?_, ?_⟩
    · rw [poke_inputIdx, hin, Array.getElem?_modify, same, ite_eq_left rfl, slot]; rfl
    · have : (rp.data.set! (p - rp.vaddrOffset) 0).size = rp.data.size := by
        show (rp.data.data.set! _ _).size = _; simp
      simp only [this]; exact fit
    · intro j h1 h2
      refine ⟨by simp only [poke_inputIdx]; exact (bytes j h1 h2).1, ?_⟩
      rw [hst, get!_set! _ _ _ _ hrs, get!_set! _ _ _ _ hb, (bytes j h1 h2).2]
      by_cases hj : j = p
      · simp [hj]
      · have v' : rp.vaddrOffset ≤ o := v
        have hne : ¬ (j - rp.vaddrOffset = p - rp.vaddrOffset) := by omega
        rw [ite_eq_right hj, ite_eq_right hne]
  · refine ⟨reg, ?_, w, v, fit, ?_⟩
    · rw [poke_inputIdx, hin, Array.getElem?_modify, ite_eq_right same]; exact slot
    · intro j h1 h2
      refine ⟨by simp only [poke_inputIdx]; exact (bytes j h1 h2).1, ?_⟩
      have hj : j ≠ p := by intro e; subst e; exact same (bytes j h1 h2).1
      rw [hst, get!_set! _ _ _ _ hb, ite_eq_right hj]; exact (bytes j h1 h2).2

/-! ## What the entrypoint needs from the input -/

/-- **Well-formed input memory.** `M` backs the image `b`: the walk stays
in the image, and the account count, every record header and the trailer
(data length and data) are each readable and writable in one piece. Every
input the runtime serializes satisfies this, in every layout
(`BytecodeProofs/Serializer.lean`). -/
structure Input (M : Memory) (b : ByteArray) : Prop where
  wf : WellFormed b
  head : Win M b 0 8
  mark : ∀ i, i < count b → Win M b (recOff b i) 1
  header : ∀ i, i < count b → byteAt b (recOff b i) = 255 → Win M b (recOff b i) 88
  trailer : Win M b (dataOff b) (8 + dataLen b)
  /-- The entry stack frame (4 KiB) and the next one exist. -/
  stack : 0x2000 ≤ M.stack.size

/-- Every position the loops visit starts and ends inside the image. -/
theorem recOff_le {buf : ByteArray} (wf : WellFormed buf) {i : Nat} (hi : i ≤ count buf) :
    recOff buf i ≤ buf.size := by
  have := recOff_mono buf hi; have := wf.fits; simp only [dataOff] at *; omega

theorem Input.walk {M : Memory} {b : ByteArray} (inp : Input M b) {o k : Nat} (h : Win M b o k) :
    ∀ n, n ≤ count b → Win (walkMem M b n) (cleared b n) o k := by
  suffices ∀ n, n ≤ count b → ∀ o k, Win M b o k → Win (walkMem M b n) (cleared b n) o k from
    fun n hn => this n hn o k h
  intro n
  induction n with
  | zero => intro _ o k h; exact h
  | succ n ih =>
    intro hn o k h
    simp only [walkMem, cleared]
    split
    · have hle := recOff_le inp.wf hn
      have hs := recOff_succ_ge b n
      exact (ih (by omega) o k h).poke (ih (by omega) _ _ (inp.mark n (by omega)))
        (by rw [cleared_size]; omega)
    · exact ih (by omega) o k h

/-- Window reads after the walk, for bytes the walk did not change. -/
theorem Input.read {M : Memory} {b : ByteArray} (inp : Input M b) (cfg : MemCfg) (stk : ByteArray)
    {n o k : Nat} (hn : n ≤ count b) (h : Win M b o k) (ho : o < 2 ^ 32)
    (keep : loadLE (cleared b n) o k = loadLE b o k) {addr : U64}
    (ha : addr.toNat = 0x400000000 + o) :
    (onStack (walkMem M b n) stk).read? cfg addr k = some (UInt64.ofNat (loadLE b o k)) :=
  win_read cfg stk (inp.walk h n hn) ho ha (by rw [keep])

/-- **What "no account is touched" means.** After the walk, every read
inside a full record past its marker byte (signer and writable flags, key,
owner, lamports, data length, data) returns the original bytes. -/
theorem Input.record_unchanged {M : Memory} {b : ByteArray} (inp : Input M b) (cfg : MemCfg)
    (stk : ByteArray) {n i a k : Nat} (hn : n ≤ count b) (hi : i < count b)
    (hf : byteAt b (recOff b i) = 255) (ha : 1 ≤ a)
    (hk : a + k ≤ 10336 + u64At b (recOff b i + 80)) (hw : Win M b (recOff b i + a) k)
    {addr : U64} (had : addr.toNat = 0x400000000 + (recOff b i + a)) :
    (onStack (walkMem M b n) stk).read? cfg addr k =
      some (UInt64.ofNat (loadLE b (recOff b i + a) k)) := by
  have h1 := recEnd_fresh_ge b (recOff b i) hf
  have h2 := recOff_le inp.wf (i := i + 1) (by omega)
  have h3 : recOff b (i + 1) = recEnd b (recOff b i) := rfl
  have h4 := inp.wf.small
  have h5 : a ≤ 10336 + u64At b (recOff b i + 80) := by omega
  by_cases hlt : recOff b i + a < 2 ^ 32
  · exact inp.read cfg stk hn hw hlt (cleared_record b n i a k hf ha hk) had
  · omega

/-- Lamports (offset 72 of the record) of every account are unchanged. -/
theorem Input.lamports_unchanged {M : Memory} {b : ByteArray} (inp : Input M b) (cfg : MemCfg)
    (stk : ByteArray) {n i : Nat} (hn : n ≤ count b) (hi : i < count b)
    (hf : byteAt b (recOff b i) = 255) {addr : U64}
    (had : addr.toNat = 0x400000000 + (recOff b i + 72)) :
    (onStack (walkMem M b n) stk).read? cfg addr 8 =
      some (UInt64.ofNat (u64At b (recOff b i + 72))) :=
  inp.record_unchanged cfg stk hn hi hf (by decide) (by omega)
    ((inp.header i hi hf).sub (by omega) (by omega) (by decide)) had

end BytecodeProofs
