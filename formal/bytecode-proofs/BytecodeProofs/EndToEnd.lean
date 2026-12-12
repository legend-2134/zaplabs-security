-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Serializer
import BytecodeProofs.Zappol01.Main
import BytecodeProofs.Zappos01.Main

/-!
# The end-to-end theorems, stated on the runtime's instruction

The hypotheses speak about the instruction (`instr`) and the transaction
(`t`), not about bytes: the input region is whatever lean-svm's
`serializeParameters` produces, in any layout (`cfg`). Conclusions are
about the deployed `.so` bytes run by `Svm.run` from `Program.initState`.
-/

namespace BytecodeProofs
open Svm

/-- Memory at entry: serialized input, zeroed 256 KiB stack (`Executor.lean`). -/
structure EntryMemory (cfg : SerializeCfg) (t : TxnCtx) (instr : InstrInfo) (M : Memory) : Prop where
  limits : Limits t instr
  input : ∃ sr, serializeParameters cfg t instr false = .ok sr ∧ M.input = sr.inputRegions t instr
  stack : M.stack = Bytes.zeros stackMax

/-- First byte of the instruction data. -/
def InstrInfo.tag (instr : InstrInfo) : Nat := (instr.data.get! 0).toNat

/-- `accounts[0]` is absent or did not sign. -/
def InstrInfo.unsigned (instr : InstrInfo) : Prop :=
  instr.accounts.size = 0 ∨ (instr.accounts.getD 0 default).isSigner = false

theorem EntryMemory.image {cfg : SerializeCfg} {t : TxnCtx} {instr : InstrInfo} {M : Memory}
    (h : EntryMemory cfg t instr M) : ∃ b, Input M b ∧ Describes instr b := by
  obtain ⟨sr, h1, h2⟩ := h.input
  exact serialized_input h1 h.limits h2 (by rw [h.stack, size_zeros]; decide)

theorem Describes.tag {instr : InstrInfo} {b : ByteArray} (d : Describes instr b)
    (h : 0 < instr.data.size) : byteAt b (dataOff b + 8) = InstrInfo.tag instr := d.data 0 h

theorem unsigned_image {instr : InstrInfo} {b : ByteArray} (d : Describes instr b)
    (h : InstrInfo.unsigned instr) : count b = 0 ∨ Zappos01.Unsigned b := by
  by_cases h0 : instr.accounts.size = 0
  · exact Or.inl (d.count.trans h0)
  · have hs := h.resolve_left h0
    obtain ⟨h1, h2⟩ := d.first (by omega)
    refine Or.inr ⟨by rw [d.count]; omega, h1, ?_⟩
    rw [h2, hs]; rfl

/-- **ZAPPOL01, unknown opcode**: exits with `InvalidInstructionData`; no
syscall, so no CPI (pc 2118); accounts untouched. -/
theorem zappol01_unknown_tag (f : FeatureSet) {cfg : SerializeCfg} {t : TxnCtx} {instr : InstrInfo}
    {M : Memory} (hM : EntryMemory cfg t instr M)
    (htag : instr.data.size = 0 ∨ 3 < InstrInfo.tag instr) :
    ∃ b, Input M b ∧ Describes instr b ∧
      ∀ {σ : Type} (h : SyscallHandler σ) (env : σ) (cu : Nat) (r2 : U64), 28 * count b + 41 ≤ cu →
      ∃ (n : Nat) (m' : Machine) (stk : ByteArray), n ≤ 28 * count b + 41 ∧
        Svm.run (Zappol01.prog f) h ((Zappol01.prog f).initState cu M r2) env =
          .exit ({ m' with cu := cu - n } : VmState) env ∧
        m'.getReg 0 = Zappol01.invalidInstructionData ∧
        m'.mem = onStack (walkMem M b (min (count b) 128)) stk ∧
        ∀ n s, Machine.Steps (Zappol01.prog f) n ((Zappol01.prog f).initState cu M r2).toMachine s →
          s.pc ≠ 2118 := by
  obtain ⟨b, inp, d⟩ := hM.image
  refine ⟨b, inp, d, fun h env cu r2 hcu =>
    Zappol01.unknown_tag_rejected f inp ?_ h env cu r2 hcu⟩
  by_cases h0 : instr.data.size = 0
  · exact Or.inl (d.dataLen.trans h0)
  · exact Or.inr (by have := d.tag (by omega); rw [this]; exact htag.resolve_left h0)

/-- **ZAPPOS01, unknown opcode.** -/
theorem zappos01_unknown_tag (f : FeatureSet) {cfg : SerializeCfg} {t : TxnCtx} {instr : InstrInfo}
    {M : Memory} (hM : EntryMemory cfg t instr M)
    (htag : instr.data.size = 0 ∨ 10 < InstrInfo.tag instr) :
    ∃ b, Input M b ∧ Describes instr b ∧
      Zappos01.ExitsClean f M b Zappos01.invalidInstructionData := by
  obtain ⟨b, inp, d⟩ := hM.image
  refine ⟨b, inp, d, Zappos01.unknown_tag_rejected f inp ?_⟩
  by_cases h0 : instr.data.size = 0
  · exact Or.inl (d.dataLen.trans h0)
  · exact Or.inr (by have := d.tag (by omega); simp only [Zappos01.tagOf, this]; exact htag.resolve_left h0)

/-- **ZAPPOS01, unsigned caller, any instruction at all**: exits with an
error, no CPI, accounts untouched. -/
theorem zappos01_unsigned (f : FeatureSet) {cfg : SerializeCfg} {t : TxnCtx} {instr : InstrInfo}
    {M : Memory} (hM : EntryMemory cfg t instr M) (hu : InstrInfo.unsigned instr) :
    ∃ b code, Input M b ∧ Describes instr b ∧ code ≠ 0 ∧ Zappos01.ExitsClean f M b code := by
  obtain ⟨b, inp, d⟩ := hM.image
  exact ⟨b, _, inp, d, Zappos01.errorCode_ne_zero _,
    Zappos01.unsigned_rejected f inp (unsigned_image d hu)⟩

/-- **ZAPPOS01, unsigned caller, each of the 11 instructions**: with the
accounts and data the handler asks for, the error is
`MissingRequiredSignature`. -/
theorem zappos01_unsigned_missing_signature (f : FeatureSet) {cfg : SerializeCfg} {t : TxnCtx}
    {instr : InstrInfo} {M : Memory} (hM : EntryMemory cfg t instr M)
    (hu : InstrInfo.unsigned instr) (htag : InstrInfo.tag instr ≤ 10)
    (hacc : Zappos01.minAccounts (InstrInfo.tag instr) ≤ min instr.accounts.size 128)
    (hdata : Zappos01.minData (InstrInfo.tag instr) ≤ instr.data.size)
    (h7 : InstrInfo.tag instr = 7 → (instr.data.get! 1).toNat ≤ 1) :
    ∃ b, Input M b ∧ Describes instr b ∧
      Zappos01.ExitsClean f M b Zappos01.missingRequiredSignature := by
  obtain ⟨b, inp, d⟩ := hM.image
  have hpos : 1 ≤ Zappos01.minData (InstrInfo.tag instr) := by
    unfold Zappos01.minData; split <;> decide
  have ha := Zappos01.minAccounts_pos (InstrInfo.tag instr)
  have e := d.tag (by omega)
  have hun : Zappos01.Unsigned b := (unsigned_image d hu).resolve_left (by rw [d.count]; omega)
  refine ⟨b, inp, d, Zappos01.unsigned_missing_signature f inp hun ?_ ?_ ?_ ?_⟩
  · rw [Zappos01.tagOf, e]; exact htag
  · rw [Zappos01.tagOf, e, d.count]; exact hacc
  · rw [Zappos01.tagOf, e, d.dataLen]; exact hdata
  · rw [Zappos01.tagOf, e]
    intro h
    have h2 : 2 ≤ instr.data.size := by rw [h] at hdata; exact hdata
    have := d.data 1 h2
    rw [show dataOff b + 9 = dataOff b + 8 + 1 from rfl, this]; exact h7 h

/-! ## The hypotheses are satisfiable -/

/-- The layout mainnet uses (all three features active, read 2026-12-11). -/
def mainnetLayout : SerializeCfg := ⟨true, true, true⟩

/-- **Not vacuous.** On the mainnet layout there is an entry memory for a
settle (tag 4) with five account positions and no signature, so
`zappos01_unsigned_missing_signature` applies to it. -/
theorem unsigned_settle_exists : ∃ (t : TxnCtx) (instr : InstrInfo) (M : Memory),
    EntryMemory mainnetLayout t instr M ∧ InstrInfo.unsigned instr ∧ InstrInfo.tag instr = 4 ∧
      Zappos01.minAccounts 4 ≤ min instr.accounts.size 128 ∧
      Zappos01.minData 4 ≤ instr.data.size := by
  let acc : Account := ⟨1, ⟨#[1, 2, 3]⟩, Pubkey.zero, false⟩
  let t : TxnCtx := { keys := #[Pubkey.zero], accounts := #[acc] }
  let ia : InstrAccount := ⟨0, 0, true, false⟩
  let instr : InstrInfo := ⟨0, #[ia, ia, ia, ia, ia], ⟨#[4, 1]⟩⟩
  have ok : (serializeParameters mainnetLayout t instr false).isOk = true := by decide +kernel
  cases h : serializeParameters mainnetLayout t instr false with
  | error e => rw [h] at ok; cases ok
  | ok sr =>
    refine ⟨t, instr, ⟨ByteArray.empty, Bytes.zeros stackMax, ByteArray.empty,
        sr.inputRegions t instr, 0⟩,
      ⟨⟨?_, by decide⟩, ⟨sr, h, rfl⟩, rfl⟩, Or.inr rfl, rfl, by decide, by decide⟩
    intro i a ha
    obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.mp ha
    have : i = 0 := by simp [t] at hlt; omega
    subst this
    have : a = acc := he.symm
    subst this; decide

end BytecodeProofs
