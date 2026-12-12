-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Zappos01.Code
import Svm.Proof.Path

/-!
# ZAPPOS01: `SettleSolToOwner` (tag 4) without the caller's signature

The entrypoint deserializes the accounts into a stack array, then calls
`process_instruction` (pc 337) with `call -0xe60` at pc 4016:
r2 = account array, r3 = account count, r4 = data pointer, r5 = data
length. Tag 4 dispatches to pc 579, the inlined `ix_settle_sol_to_owner`:

     579  jlt r8, 5, …              accounts.len() < 5      -> InvalidInstructionData
     580  jeq r0, 0, …              rest.is_empty()          -> InvalidInstructionData
     581  ldxdw r9, [r4+0]          r9 = &accounts[0]        (the caller)
     582  ldxb  r1, [r9+1]          caller.is_signer()
     583  jeq r1, 0, +540  -> 1124
    1124  mov r5, 7                 ProgramError::MissingRequiredSignature (pinocchio index 7)
    1125  ja +529          -> 1655  shared error return
    1655  mov r0, r5 ; 1656 mov r1, r3 ; 1657 exit   (return to pc 4017)
    4017…4021                       r2 = r0 as u32; 26 means Ok
    4023…4030                       error index -> builtin code; 7 -> 4116
    4116  lddw r0, 0x8_0000_0000    MISSING_REQUIRED_SIGNATURES
    4118  ja -97           -> 4022
    4022  exit

This path runs 26 instructions and has no syscall, no `call` and no
store. The caller check is the first thing the handler does after its
two length guards. So whenever settle runs with an unsigned caller, the
program returns `MissingRequiredSignature` before any lamport move, any
account write and any CPI. Memory, including every account's lamports
and data, is unchanged on exit. -/

namespace BytecodeProofs.Zappos01
open Svm


/-- `ProgramError::MissingRequiredSignature` as the VM's return value. -/
def missingRequiredSignature : U64 := 0x800000000

/-- Segment 1, pc 579 → return to pc 4017 (10 instructions): the
handler's guards, the signer check, and the shared error return with
`r0 = 7`. -/
theorem settle_unsigned_returns (f : FeatureSet) (m : Machine) (hpc : m.pc = 579)
    (fr : Frame) (hfr : m.frames = [fr]) (hcall : fr.pc = 4016)
    (hacc : ¬ m.getReg 8 < 5) (hrest : m.getReg 0 ≠ 0) (acct0 : U64)
    (hp : m.mem.read? (prog f).memCfg (m.getReg 4) 8 = some acct0)
    (hs : m.mem.read? (prog f).memCfg (acct0 + 1) 1 = some 0) :
    RunsTo (prog f) 10 m fun m' =>
      m'.pc = 4017 ∧ m'.frames = [] ∧ m'.getReg 0 = 7 ∧ m'.mem = m.mem := by
  refine RunsTo.next_at hpc (i579 f) (by simp [sbpf, hacc] <;> rfl) ?_
  refine RunsTo.next_at (by simp [sbpf, hpc]) (i580 f) (by simp [sbpf, hrest] <;> rfl) ?_
  refine RunsTo.next_at (by simp [sbpf, hpc]) (i581 f)
    (by rw [exec_load_read]; simp [sbpf, MemSz.bytes, hp] <;> rfl) ?_
  refine RunsTo.next_at (by simp [sbpf, hpc]) (i582 f)
    (by rw [exec_load_read]; simp [sbpf, MemSz.bytes, hs] <;> rfl) ?_
  refine RunsTo.next_at (by simp [sbpf, hpc]) (i583 f) (by simp [sbpf] <;> rfl) ?_
  refine RunsTo.next_at (by simp [sbpf, hpc]) (i1124 f) (by simp [sbpf] <;> rfl) ?_
  refine RunsTo.next_at (by simp [sbpf, hpc]) (i1125 f) (by simp [sbpf] <;> rfl) ?_
  refine RunsTo.next_at (by simp [sbpf, hpc]) (i1655 f) (by simp [sbpf] <;> rfl) ?_
  refine RunsTo.next_at (by simp [sbpf, hpc]) (i1656 f) (by simp [sbpf] <;> rfl) ?_
  refine RunsTo.next_at (by simp [sbpf, hpc]) (i1657 f) (by simp [sbpf, hfr] <;> rfl) ?_
  exact RunsTo.done ⟨by simp [sbpf, hcall], by simp [sbpf], by simp [sbpf], by simp [sbpf]⟩

/-- Segment 2, pc 4017 → exit (16 instructions): the entrypoint turns
error index 7 into the builtin code `MISSING_REQUIRED_SIGNATURES`. -/
theorem entry_maps_index7 (f : FeatureSet) (m : Machine) (hpc : m.pc = 4017)
    (hfr : m.frames = []) (hr0 : m.getReg 0 = 7) :
    ∃ m', ExitsIn (prog f) 16 m m' ∧ m'.getReg 0 = missingRequiredSignature ∧ m'.mem = m.mem := by
  refine ⟨?m', ?hx, ?hr, ?hm⟩
  case hx =>
    refine ExitsIn.next_at hpc (i4017 f) (by simp [sbpf, hr0] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4018 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4019 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4020 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4021 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4023 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4024 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4025 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4026 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4027 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4028 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4029 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4030 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4116 f)
      (exec_lddw_at (by simp [sbpf, hpc]) (w4117 f) 0 0) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4118 f) (by simp [sbpf] <;> rfl) ?_
    exact ExitsIn.exit_at (by simp [sbpf, hpc]) (i4022 f) (by simp [sbpf, hfr] <;> rfl)
  case hr =>
    rw [Machine.setPc_getReg, Machine.advance_getReg, Machine.getReg_setReg_same]
    decide +kernel
  case hm => rfl

/-- **Settle without a signer.** From the settle handler (pc 579), inside
`process_instruction` called from the entrypoint's pc 4016, with at least
5 accounts, non-empty `rest`, and `accounts[0].is_signer == 0`: the
program exits after 26 instructions with `MissingRequiredSignature`,
memory unchanged. The path has no syscall (so no CPI, no transfer) and no
store. The account pointer and the signer byte are whatever the
serialized input holds; nothing else is assumed. -/
theorem settle_unsigned_rejects (f : FeatureSet) (m : Machine) (hpc : m.pc = 579)
    (fr : Frame) (hfr : m.frames = [fr]) (hcall : fr.pc = 4016)
    (hacc : ¬ m.getReg 8 < 5) (hrest : m.getReg 0 ≠ 0) (acct0 : U64)
    (hp : m.mem.read? (prog f).memCfg (m.getReg 4) 8 = some acct0)
    (hs : m.mem.read? (prog f).memCfg (acct0 + 1) 1 = some 0) :
    ∃ m', ExitsIn (prog f) 26 m m' ∧ m'.getReg 0 = missingRequiredSignature ∧ m'.mem = m.mem := by
  obtain ⟨mid, steps, hpc', hfr', hr0, hmem⟩ :=
    settle_unsigned_returns f m hpc fr hfr hcall hacc hrest acct0 hp hs
  obtain ⟨m', hx, hr, hm⟩ := entry_maps_index7 f mid hpc' hfr' hr0
  exact ⟨m', steps.then_exit hx, hr, hm.trans hmem⟩

/-- **The same block through `Svm.run`**, under any syscall handler. -/
theorem run_settle_unsigned_rejects (f : FeatureSet) (m : Machine) (hpc : m.pc = 579)
    (fr : Frame) (hfr : m.frames = [fr]) (hcall : fr.pc = 4016)
    (hacc : ¬ m.getReg 8 < 5) (hrest : m.getReg 0 ≠ 0) (acct0 : U64)
    (hp : m.mem.read? (prog f).memCfg (m.getReg 4) 8 = some acct0)
    (hs : m.mem.read? (prog f).memCfg (acct0 + 1) 1 = some 0)
    {σ : Type} (h : SyscallHandler σ) (env : σ) (cu : Nat) (hcu : 26 ≤ cu) :
    ∃ m' : Machine, Svm.run (prog f) h ({ m with cu } : VmState) env =
        .exit ({ m' with cu := cu - 26 } : VmState) env ∧
      m'.getReg 0 = missingRequiredSignature ∧ m'.mem = m.mem := by
  obtain ⟨m', hx, hr, hm⟩ :=
    settle_unsigned_rejects f m hpc fr hfr hcall hacc hrest acct0 hp hs
  exact ⟨m', hx.run h env cu hcu, hr, hm⟩

end BytecodeProofs.Zappos01
