-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Zappol01.Code
import Svm.Proof.Path

/-!
# ZAPPOL01: rejection trace for an unknown instruction tag

The entrypoint is pinocchio's deserializer, inlined into the dispatcher
(disassembly map in `README.md`). With zero accounts it runs straight
through:

    2342  mov r6, r1                 r1 = input region
    2343  ldxdw r2, [r6+0]           number of accounts
    2344  jeq r2, 0, +75   -> 2420   zero accounts: skip the account loop
    2420…2432                        read the data length, overflow guard
    2433  jeq r2, 0, +163  -> 2597   empty data: InvalidInstructionData
    2438  ldxb r1, [r8+0]            the tag, data[0]
    2439  jeq r1, 3 / 2440 jeq 1 / 2441 jeq 2 / 2442 jne 0 -> 2597
    2597  lddw r0, 0x3_0000_0000     ProgramError::InvalidInstructionData
    2599  exit

Every instruction lemma below is checked by the kernel against the
pinned bytes (`prog_instrAt`, then `decide +kernel` on lean-svm's
`decode`).

The trace is symbolic. It holds for every machine state whose input
region gives these reads, for every data length, every tag outside
`{0,1,2,3}`, every feature set and every syscall handler. The path has
no syscall, no store and no call: the program returns
InvalidInstructionData without writing memory. -/

namespace BytecodeProofs.Zappol01
open Svm


/-- `ProgramError::InvalidInstructionData` as the VM's return value. -/
def invalidInstructionData : U64 := 0x300000000

/-- **Dispatch block** (pc 2438): whatever happened before, if the tag
byte read here is not one of the four opcodes, the program exits after
5 more instructions with InvalidInstructionData and memory unchanged.
No syscall (so no CPI) and no store happen on the way. -/
theorem dispatch_rejects (f : FeatureSet) (m : Machine) (hpc : m.pc = 2438) (hfr : m.frames = [])
    (tag : U64) (hread : m.mem.read? (prog f).memCfg (m.getReg 8) 1 = some tag)
    (h0 : tag ≠ 0) (h1 : tag ≠ 1) (h2 : tag ≠ 2) (h3 : tag ≠ 3) :
    ∃ m', ExitsIn (prog f) 7 m m' ∧ m'.getReg 0 = invalidInstructionData ∧ m'.mem = m.mem := by
  refine ⟨?m', ?hx, ?hr, ?hm⟩
  case hx =>
    refine ExitsIn.next_at hpc (i2438 f) (by rw [exec_load_read]; simp [sbpf, MemSz.bytes, hread] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2439 f) (by simp [sbpf, h3] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2440 f) (by simp [sbpf, h1] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2441 f) (by simp [sbpf, h2] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2442 f) (by simp [sbpf, h0] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2597 f)
      (exec_lddw_at (by simp [sbpf, hpc]) (w2598 f) 0 0) ?_
    exact ExitsIn.exit_at (by simp [sbpf, hpc]) (i2599 f) (by simp [sbpf, hfr] <;> rfl)
  case hr => simp [sbpf, invalidInstructionData]; decide
  case hm => simp [sbpf]

/-- **Entry to exit, zero accounts** (28 instructions). For any data
length `len ≥ 1` (that does not overflow the pointer arithmetic, which a
serialized input never does) and any tag outside `{0,1,2,3}`, the
deployed bytes return InvalidInstructionData with memory unchanged. -/
theorem entry_rejects_unknown_tag (f : FeatureSet) (m : Machine) (hpc : m.pc = 2342)
    (hfr : m.frames = []) (len tag : U64)
    (hn : m.mem.read? (prog f).memCfg (m.getReg 1) 8 = some 0)
    (hl : m.mem.read? (prog f).memCfg (m.getReg 1 + 8) 8 = some len)
    (ht : m.mem.read? (prog f).memCfg (m.getReg 1 + 16) 1 = some tag)
    (hlen : len ≠ 0) (hov : ¬ len + 16 < len)
    (h0 : tag ≠ 0) (h1 : tag ≠ 1) (h2 : tag ≠ 2) (h3 : tag ≠ 3) :
    ∃ m', ExitsIn (prog f) 28 m m' ∧ m'.getReg 0 = invalidInstructionData ∧ m'.mem = m.mem := by
  refine ⟨?m', ?hx, ?hr, ?hm⟩
  case hx =>
    refine ExitsIn.next_at hpc (i2342 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2343 f)
      (by rw [exec_load_read]; simp [sbpf, MemSz.bytes, hn] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2344 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2420 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2421 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2422 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2423 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2424 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2425 f)
      (by rw [exec_load_read]; simp [sbpf, MemSz.bytes, hl] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2426 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2427 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2428 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2429 f) (by simp [sbpf, hov] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2430 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2431 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2432 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2433 f) (by simp [sbpf, hlen] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2434 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2435 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2436 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2437 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2438 f)
      (by rw [exec_load_read]; simp [sbpf, MemSz.bytes, ht] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2439 f) (by simp [sbpf, h3] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2440 f) (by simp [sbpf, h1] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2441 f) (by simp [sbpf, h2] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2442 f) (by simp [sbpf, h0] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i2597 f)
      (exec_lddw_at (by simp [sbpf, hpc]) (w2598 f) 0 0) ?_
    exact ExitsIn.exit_at (by simp [sbpf, hpc]) (i2599 f) (by simp [sbpf, hfr] <;> rfl)
  case hr => simp [sbpf, invalidInstructionData]; decide
  case hm => simp [sbpf]

/-- **The same trace through `Svm.run`.** With at least 28 compute units,
the run under *any* syscall handler exits with InvalidInstructionData,
uses exactly 28 units, and returns the environment untouched. -/
theorem run_rejects_unknown_tag (f : FeatureSet) (m : Machine) (hpc : m.pc = 2342)
    (hfr : m.frames = []) (len tag : U64)
    (hn : m.mem.read? (prog f).memCfg (m.getReg 1) 8 = some 0)
    (hl : m.mem.read? (prog f).memCfg (m.getReg 1 + 8) 8 = some len)
    (ht : m.mem.read? (prog f).memCfg (m.getReg 1 + 16) 1 = some tag)
    (hlen : len ≠ 0) (hov : ¬ len + 16 < len)
    (h0 : tag ≠ 0) (h1 : tag ≠ 1) (h2 : tag ≠ 2) (h3 : tag ≠ 3)
    {σ : Type} (h : SyscallHandler σ) (env : σ) (cu : Nat) (hcu : 28 ≤ cu) :
    ∃ m' : Machine, Svm.run (prog f) h ({ m with cu } : VmState) env =
        .exit ({ m' with cu := cu - 28 } : VmState) env ∧
      m'.getReg 0 = invalidInstructionData ∧ m'.mem = m.mem := by
  obtain ⟨m', hx, hr, hm⟩ :=
    entry_rejects_unknown_tag f m hpc hfr len tag hn hl ht hlen hov h0 h1 h2 h3
  exact ⟨m', hx.run h env cu hcu, hr, hm⟩

/-! ## A concrete run from the VM's initial state

The serialized input of an instruction with no accounts and data `[0x09]`
(sBPF "aligned" layout): `u64 0` accounts, `u64 1` data length, the data
byte, then the 32-byte program id. The program id is all zeros here; this
path never reads it. -/

/-- Input region for zero accounts and instruction data `[0x09]`. -/
def input09 : ByteArray :=
  ⟨#[0, 0, 0, 0, 0, 0, 0, 0,  1, 0, 0, 0, 0, 0, 0, 0,  9] ++ Array.replicate 32 0⟩

/-- VM memory at entry: the program's read-only image, zeroed stack and
heap, and the one input region. -/
def mem09 : Memory :=
  { rodata := loaded.image, stack := Bytes.zeros stackMax, heap := Bytes.zeros (32 * 1024)
    input := #[{ vaddrOffset := 0, data := input09, addressSpaceReserved := input09.size,
                 writable := true }] }

private theorem read09 (c : MemCfg) :
    mem09.read? c inputRegionStart 8 = some 0 ∧
    mem09.read? c (inputRegionStart + 8) 8 = some 1 ∧
    mem09.read? c (inputRegionStart + 16) 1 = some 9 := by
  obtain ⟨a, b, d⟩ := c
  cases a <;> cases b <;> cases d <;> decide +kernel

/-- **Concrete `Svm.run`.** From `Program.initState` (pc 2342, r1 =
`0x4_0000_0000`, no frames) with 200,000 compute units and the input
above, the run exits after exactly 28 instructions with r0 =
InvalidInstructionData. This holds for every feature set and every
syscall handler, because no syscall is reached. -/
theorem run_concrete_tag09 (f : FeatureSet) {σ : Type} (h : SyscallHandler σ) (env : σ) :
    ∃ m' : Machine, Svm.run (prog f) h ((prog f).initState 200000 mem09) env =
        .exit ({ m' with cu := 200000 - 28 } : VmState) env ∧
      m'.getReg 0 = invalidInstructionData ∧ m'.mem = mem09 := by
  let s := (prog f).initState 200000 mem09
  have hs : s = ({ s.toMachine with cu := 200000 } : VmState) := rfl
  have hr1 : s.toMachine.getReg 1 = inputRegionStart := rfl
  obtain ⟨r0, r8, r16⟩ := read09 (prog f).memCfg
  have := run_rejects_unknown_tag f s.toMachine rfl rfl 1 9
    (by rw [hr1]; exact r0) (by rw [hr1]; exact r8) (by rw [hr1]; exact r16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h env 200000 (by decide)
  rw [← hs] at this
  exact this

end BytecodeProofs.Zappol01
