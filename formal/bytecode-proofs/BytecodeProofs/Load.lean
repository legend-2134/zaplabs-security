-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Bytes
import Svm.Spec.Runtime.ProgramLoad

/-!
# Loading and verifying a pinned sBPF v3 ELF in the kernel

Generic glue between lean-svm's `Svm.Elf.load` / `Svm.verify` and the
`natByteArray` form of a pinned `.so`. The lemmas prove these statements
for *every* loader configuration and feature set. The per-program files
then discharge the leftover concrete facts with `decide +kernel`: a few
ELF header fields, and one pass of a fuel-bounded copy of the verifier
over the instruction words.

* `load_strict_v3`: if the header says sBPF v3 and the strict program
  header check accepts with the given layout, then `Elf.load` returns
  exactly that `Loaded` record.
* `text_getElem`: instruction word `i` of the loaded program is a 64-bit
  slice of the pinned natural number.
* `verify_of_vFrom`: `vFrom` (the copy of the verifier below) accepting
  implies `Svm.verify p = .ok ()`. lean-svm's `verifyFrom` is
  well-founded recursion over an `Array`, which the kernel cannot run on
  a 5,000-word program within memory. `vFrom` is structural recursion
  on fuel over a `Nat → U64` word function. Its per-instruction check
  `vInstr` is lean-svm's `verifyInstr` body, *unchanged*: the two are
  equal by `rfl` (`verifyInstr_eq`).
-/

namespace BytecodeProofs
open Svm

/-! ## The verifier, with the program's size and opcode lookup as parameters -/

/-- Exactly the body of `Svm.verifyInstr`, with `p.version`, `p.text.size`
and `p.opcodeAt` abstracted. `verifyInstr_eq` checks this by `rfl`. -/
def vInstr (v : SbpfVersion) (size : Nat) (opcodeAt : Nat → Nat) (i : Nat) (w : U64) :
    Except VerifyError Nat := do
  let r := RawInstr.ofWord w
  let some ins := decode v r | throw .invalidOpcode
  let checkJump (off : U16) : Except VerifyError Unit := do
    let target : Int := (i : Int) + off.toInt16.toInt + 1
    if target < 0 ∨ target ≥ (size : Int) then throw .jumpOutOfBounds
    if opcodeAt target.toNat = 0 then throw .jumpToLddwTail
  let skip : Nat ←
    match ins with
    | .ja off => do checkJump off; pure 0
    | .jmp _ _ _ _ off => do checkJump off; pure 0
    | .endian _ _ bits =>
      if bits.toNat = 16 ∨ bits.toNat = 32 ∨ bits.toNat = 64 then pure 0
      else throw .invalidEndianWidth
    | .lddw _ _ =>
      if i + 1 ≥ size then throw .incompleteLddw
      else if opcodeAt (i + 1) ≠ 0 then throw .lddwNoTail
      else pure 1
    | .alu w op _ (.imm x) =>
      match op with
      | .div | .mod => if x = 0 then throw .divideByZeroImm else pure 0
      | .lsh | .rsh | .arsh =>
        let bits := match w with | .w32 => 32 | .w64 => 64
        if x.toNat ≥ bits then throw .shiftOverflow else pure 0
      | _ => pure 0
    | .pqr _ op _ (.imm x) =>
      match op with
      | .udiv | .urem | .sdiv | .srem => if x = 0 then throw .divideByZeroImm else pure 0
      | _ => pure 0
    | .callx d s imm =>
      let n := if v.callxUsesSrcReg then s.val
               else if v.callxUsesDstReg then d.val
               else imm.toNat
      if n > 9 then throw .invalidCallxReg else pure 0
    | _ => pure 0
  if r.src.val > 10 then throw .invalidSrcReg
  if r.dst.val = 10 ∧ v.manualStackFrameBump ∧ r.opc.toNat = 0x07 ∧ r.imm.toNat % 64 = 0 then
    return skip
  let isStore := match ins with | .store .. => true | _ => false
  if r.dst.val = 10 ∧ !isStore then throw .invalidDstReg
  if r.dst.val > 10 then throw .invalidDstReg
  return skip

theorem verifyInstr_eq (p : Program) (i : Nat) (w : U64) :
    verifyInstr p i w = vInstr p.version p.text.size p.opcodeAt i w := rfl

/-- `Svm.verifyFrom` on fuel, reading words through `word`. -/
def vFrom (v : SbpfVersion) (size : Nat) (opcodeAt : Nat → Nat) (word : Nat → U64) :
    Nat → Nat → Bool
  | 0, i => !(i < size)
  | fuel + 1, i =>
    if i < size then
      match vInstr v size opcodeAt i (word i) with
      | .error _ => false
      | .ok skip => vFrom v size opcodeAt word fuel (i + 1 + skip)
    else true

theorem verifyFrom_of_vFrom (p : Program) (op : Nat → Nat) (word : Nat → U64)
    (hop : ∀ j, p.opcodeAt j = op j) (hw : ∀ i (h : i < p.text.size), p.text[i] = word i) :
    ∀ fuel i, p.text.size - i ≤ fuel →
      vFrom p.version p.text.size op word fuel i = true → verifyFrom p i = .ok ()
  | 0, i, hf, hv => by
    unfold verifyFrom
    have : ¬ i < p.text.size := by omega
    simp [this]
  | fuel + 1, i, hf, hv => by
    unfold verifyFrom
    by_cases hi : i < p.text.size
    · rw [dite_eq_left_of_eq_true (eq_true hi), verifyInstr_eq, hw i hi, show p.opcodeAt = op from funext hop]
      simp only [vFrom, hi, ite_true] at hv
      split at hv
      · exact absurd hv (by simp)
      · rename_i skip hs
        rw [hs]
        exact verifyFrom_of_vFrom p op word hop hw fuel (i + 1 + skip) (by omega) hv
    · rw [dite_eq_right_of_eq_false (eq_false hi)]

theorem verify_of_vFrom (p : Program) (op : Nat → Nat) (word : Nat → U64)
    (hop : ∀ j, p.opcodeAt j = op j) (hw : ∀ i (h : i < p.text.size), p.text[i] = word i)
    (hpos : 0 < p.text.size)
    (hv : vFrom p.version p.text.size op word p.text.size 0 = true) : verify p = .ok () := by
  unfold verify
  simp only [show ¬ p.text.size = 0 by omega, ↓reduceIte]
  exact verifyFrom_of_vFrom p op word hop hw p.text.size 0 (by omega) hv

/-! ## Words of a pinned image -/

/-- Instruction word `i` when the text starts at byte `base` of the file
whose bytes are the natural number `n`. -/
def wordOf (n base i : Nat) : U64 := UInt64.ofNat (n >>> (8 * (base + 8 * i)))

/-- The opcode byte the verifier sees (0 past the end, as `Program.opcodeAt`). -/
def opOf (n base size j : Nat) : Nat := if j < size then (wordOf n base j).toUInt8.toNat else 0

theorem textWords_size (L : Elf.Loaded) : L.textWords.size = L.textCnt := by
  simp [Elf.Loaded.textWords]

theorem toProgram_text (L : Elf.Loaded) (f : FeatureSet) (d : Bool) :
    (L.toProgram f d).text = L.textWords := rfl

theorem toProgram_version (L : Elf.Loaded) (f : FeatureSet) (d : Bool) :
    (L.toProgram f d).version = L.version := rfl

theorem toProgram_entryPc (L : Elf.Loaded) (f : FeatureSet) (d : Bool) :
    (L.toProgram f d).entryPc = L.entryPc := rfl

/-- Every instruction word of a program loaded from a pinned image. -/
theorem text_getElem (L : Elf.Loaded) (k n start stop : Nat)
    (himg : L.image = (natByteArray k n).extract start stop) (hstop : stop ≤ k)
    (hfit : start + L.textAt + 8 * L.textCnt ≤ stop) (f : FeatureSet) (d : Bool)
    (i : Nat) (hi : i < (L.toProgram f d).text.size) :
    (L.toProgram f d).text[i] = wordOf n (start + L.textAt) i := by
  have hi' : i < L.textCnt := by rw [toProgram_text, textWords_size] at hi; exact hi
  simp only [toProgram_text, Elf.Loaded.textWords, Array.getElem_map, Array.getElem_range]
  rw [loadLE64_eq_ofNat, himg, loadLE_extract_natByteArray k n start stop _ 8 hstop (by omega),
    wordOf, Nat.shiftRight_eq_div_pow]
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_ofNat']
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 256 ^ 8)]
  congr 2
  rw [Nat.pow_mul]
  congr 1
  omega

theorem text_getElem? (L : Elf.Loaded) (k n start stop : Nat)
    (himg : L.image = (natByteArray k n).extract start stop) (hstop : stop ≤ k)
    (hfit : start + L.textAt + 8 * L.textCnt ≤ stop) (f : FeatureSet) (d : Bool)
    (i : Nat) (hi : i < L.textCnt) :
    (L.toProgram f d).text[i]? = some (wordOf n (start + L.textAt) i) := by
  have hs : i < (L.toProgram f d).text.size := by
    rw [toProgram_text, textWords_size]; exact hi
  rw [Array.getElem?_eq_getElem hs, text_getElem L k n start stop himg hstop hfit f d i hs]

/-- `Svm.verify` on a program whose words are those of a loaded pinned
image, from one kernel run of `vFrom`. This covers `L.toProgram f d` for
every feature set and both deploy modes, and also the record that
`Svm.deployable` builds. The verifier reads only the version and the
words. -/
theorem verify_of_image (L : Elf.Loaded) (k n start stop : Nat)
    (himg : L.image = (natByteArray k n).extract start stop) (hstop : stop ≤ k)
    (hfit : start + L.textAt + 8 * L.textCnt ≤ stop) (hpos : 0 < L.textCnt)
    (hv : vFrom L.version L.textCnt (opOf n (start + L.textAt) L.textCnt)
      (wordOf n (start + L.textAt)) L.textCnt 0 = true)
    (p : Program) (hver : p.version = L.version) (htext : p.text = L.textWords) :
    verify p = .ok () := by
  -- Any `toProgram` has the right words; use it to read them.
  have hw0 := text_getElem L k n start stop himg hstop hfit FeatureSet.none false
  have hw0? := text_getElem? L k n start stop himg hstop hfit FeatureSet.none false
  rw [toProgram_text] at hw0 hw0?
  have hsz : p.text.size = L.textCnt := by rw [htext, textWords_size]
  apply verify_of_vFrom p (opOf n (start + L.textAt) L.textCnt) (wordOf n (start + L.textAt))
  · intro j
    simp only [Program.opcodeAt, opOf, htext]
    by_cases hj : j < L.textCnt
    · simp only [hj, ↓reduceIte]; rw [hw0? j hj]; rfl
    · simp only [hj, ↓reduceIte]; rw [Array.getElem?_eq_none (by rw [textWords_size]; omega)]; rfl
  · intro i hi
    simp only [htext]
    exact hw0 i (by rw [textWords_size]; rw [hsz] at hi; exact hi)
  · omega
  · rw [hsz, hver]; exact hv

theorem verify_loaded (L : Elf.Loaded) (k n start stop : Nat)
    (himg : L.image = (natByteArray k n).extract start stop) (hstop : stop ≤ k)
    (hfit : start + L.textAt + 8 * L.textCnt ≤ stop) (hpos : 0 < L.textCnt)
    (hv : vFrom L.version L.textCnt (opOf n (start + L.textAt) L.textCnt)
      (wordOf n (start + L.textAt)) L.textCnt 0 = true)
    (f : FeatureSet) (d : Bool) : verify (L.toProgram f d) = .ok () :=
  verify_of_image L k n start stop himg hstop hfit hpos hv _ rfl rfl

/-! ## Strict (sBPF v3) ELF load -/

/-- The strict-loader facts a kernel run checks for one file. -/
def peekFacts (b : ByteArray) (rodata text off vaddr : Nat) : Bool :=
  match Elf.peekStrict b with
  | .ok s => s.rodataSz == rodata && s.textSz == text && s.phdr0.offset == off &&
      s.bytecode.vaddr == vaddr
  | .error _ => false

/-- `Svm.Elf.load` on an sBPF v3 file, for every loader configuration
that admits v3. Mainnet's `Elf.configFor f deploy` always does
(`versionRange` caps at 3, and its floor is 0 or 3). -/
theorem load_strict_v3 (cfg : Elf.Config) (b : ByteArray) (rodata text off vaddr : Nat)
    (h1 : cfg.minVersion ≤ 3) (h2 : 3 ≤ cfg.maxVersion)
    (hsz : Elf.Ehdr.flagsEnd ≤ b.size) (hfl : (Elf.Ehdr.read b 0).flags = 3)
    (hpk : peekFacts b rodata text off vaddr = true) :
    Elf.load cfg b = .ok ⟨.v3, b.extract off (off + rodata + text), rodata, rodata, 0, text / 8,
      text, ((Elf.Ehdr.read b 0).entry - vaddr) / 8, []⟩ := by
  unfold peekFacts at hpk
  split at hpk
  · rename_i s hs
    simp only [Bool.and_eq_true, beq_iff_eq] at hpk
    obtain ⟨⟨⟨hr, ht⟩, ho⟩, hv⟩ := hpk
    have hrv : Elf.readVersion cfg b = .ok 3 := by
      unfold Elf.readVersion
      simp [hfl, Nat.not_lt.mpr hsz, h1, h2]
      rfl
    simp only [Elf.load, hrv, bind, Except.bind, SbpfVersion.ofNat?, SbpfVersion.stricterElfHeaders,
      SbpfVersion.geV3, ite_true, hs, pure, Except.pure, Elf.loadStrict, hr, ht, ho, hv]
  · exact absurd hpk (by simp)

theorem versionRange_admits_v3 (f : FeatureSet) :
    (Elf.versionRange f).1 ≤ 3 ∧ 3 ≤ (Elf.versionRange f).2 := by
  simp only [Elf.versionRange]
  split <;> decide

theorem configFor_admits_v3 (f : FeatureSet) (deploy : Bool) :
    (Elf.configFor f deploy).minVersion ≤ 3 ∧ 3 ≤ (Elf.configFor f deploy).maxVersion := by
  have := versionRange_admits_v3 f
  simp only [Elf.configFor]
  exact this

end BytecodeProofs
