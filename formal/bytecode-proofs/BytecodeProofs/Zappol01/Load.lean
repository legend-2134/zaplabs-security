-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Zappol01.Elf

/-!
# ZAPPOL01 (`4d30ecfd`): ELF load and static verification

The ELF layout was read with `readelf` and is re-checked here by the kernel:

* rodata at file offset 0xe8 (232), 0x200 (512) bytes, mapped at 0;
* bytecode at file offset 0x2e8, 0xada0 (44,448) bytes, so 5,556 words,
  mapped at 0x1_0000_0000;
* entry 0x1_0000_4930, so entry pc 2342.
-/

namespace BytecodeProofs.Zappol01
open Svm

/-- The loader's result. The image is the read-only segment followed by
the bytecode, exactly as `Elf.loadStrict` cuts it from the file. -/
def loaded : Elf.Loaded :=
  ⟨.v3, elf.extract 232 (232 + 512 + 44448), 512, 512, 0, 5556, 44448, 2342, []⟩

theorem elf_size : elf.size = 45480 := natByteArray_size _ _

theorem elf_eq : elf = natByteArray 45480 elfNat := by unfold elf elfLen; rfl

theorem image_eq : loaded.image = (natByteArray 45480 elfNat).extract 232 (232 + 512 + 44448) := by
  show elf.extract _ _ = _
  rw [elf_eq]

theorem header_flags : (Elf.Ehdr.read elf 0).flags = 3 := by decide +kernel

theorem header_entry : (Elf.Ehdr.read elf 0).entry = 0x100004930 := by decide +kernel

theorem header_peek : peekFacts elf 512 44448 232 0x100000000 = true := by decide +kernel

/-- **ELF load.** For every loader configuration that admits sBPF v3,
`Svm.Elf.load` accepts the pinned file and returns `loaded`. -/
theorem load (cfg : Elf.Config) (h1 : cfg.minVersion ≤ 3) (h2 : 3 ≤ cfg.maxVersion) :
    Elf.load cfg elf = .ok loaded := by
  rw [load_strict_v3 cfg elf 512 44448 232 0x100000000 h1 h2
    (by rw [elf_size]; decide) header_flags header_peek, header_entry]
  rfl

/-- **ELF load, under every feature set.** Covers the runtime's
execution-time load (`deploy = false`) and its deployment checks
(`deploy = true`). -/
theorem load_configFor (f : FeatureSet) (deploy : Bool) :
    Elf.load (Elf.configFor f deploy) elf = .ok loaded :=
  load _ (configFor_admits_v3 f deploy).1 (configFor_admits_v3 f deploy).2

/-- One kernel run of the verifier over all 5,556 words. -/
theorem vFrom_ok :
    vFrom .v3 5556 (opOf elfNat (232 + 512) 5556) (wordOf elfNat (232 + 512)) 5556 0 = true := by
  decide +kernel

theorem verify_image (p : Program) (hver : p.version = loaded.version)
    (htext : p.text = loaded.textWords) : verify p = .ok () :=
  verify_of_image loaded 45480 elfNat 232 (232 + 512 + 44448) image_eq (by decide) (by decide)
    (by decide) vFrom_ok p hver htext

/-- **Static verification.** `Svm.verify` accepts the loaded program
under every feature set and both deploy modes. -/
theorem verify_ok (f : FeatureSet) (deploy : Bool) :
    verify (loaded.toProgram f deploy) = .ok () :=
  verify_image _ rfl rfl

/-- **Deployable.** lean-svm's model of `fd_deploy_program` accepts the
file under every feature set, including the SIMD-0500 v3-only rule. -/
theorem deployable_ok (f current : FeatureSet) :
    deployable f elf true current = true := by
  have hcfg : Elf.load { Elf.configFor f true with minVersion := 3 } elf = .ok loaded :=
    load _ (Nat.le_refl 3) (configFor_admits_v3 f true).2
  simp only [deployable, ite_true, hcfg]
  rw [verify_image _ rfl rfl]
  decide

/-- The program the VM runs, for feature set `f`. -/
abbrev prog (f : FeatureSet) : Program := loaded.toProgram f false

theorem prog_version (f : FeatureSet) : (prog f).version = .v3 := rfl
theorem prog_entryPc (f : FeatureSet) : (prog f).entryPc = 2342 := rfl

/-- Word `pc` of the program, as `Nat` arithmetic on the pinned bytes. -/
theorem prog_text (f : FeatureSet) (pc : Nat) (h : pc < 5556) :
    (prog f).text[pc]? = some (wordOf elfNat (232 + 512) pc) :=
  text_getElem? loaded 45480 elfNat 232 (232 + 512 + 44448) image_eq (by decide) (by decide) f false pc h

/-- Fetch-and-decode at `pc`. -/
theorem prog_instrAt (f : FeatureSet) (pc : Nat) (h : pc < 5556) :
    (prog f).instrAt pc = decode .v3 (RawInstr.ofWord (wordOf elfNat (232 + 512) pc)) := by
  simp only [Program.instrAt, prog_text f pc h, Option.bind_some, prog_version]

end BytecodeProofs.Zappol01
