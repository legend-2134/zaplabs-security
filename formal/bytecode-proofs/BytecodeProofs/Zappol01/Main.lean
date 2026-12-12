-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Zappol01.Entry
import BytecodeProofs.Zappol01.Trace

/-!
# ZAPPOL01: every unknown opcode is rejected, from the entrypoint

`unknown_tag_rejected`: start the deployed bytes at `Program.initState` on
any well-formed input, with any number of accounts. If the instruction
data is empty or its first byte is not 0, 1, 2 or 3, the run exits with
`InvalidInstructionData`, under every syscall handler, without executing
a syscall.

Memory is *not* literally unchanged when there are accounts: Pinocchio's
deserializer zeroes the marker byte of each of the first 128 full records
and fills its account array on the stack. The theorem states the final
input memory exactly (`walkMem`); `cleared_record` shows that lamports,
owner, key and data of every account are untouched.
-/

namespace BytecodeProofs.Zappol01
open Svm

/-- pc 2597: load `InvalidInstructionData`, exit. -/
theorem reject_exit (f : FeatureSet) (m : Machine) (hpc : m.pc = 2597) (hfr : m.frames = []) :
    ∃ m', ExitsIn (prog f) 2 m m' ∧ m'.getReg 0 = invalidInstructionData ∧ m'.mem = m.mem := by
  refine ⟨?m', ?hx, ?hr, ?hm⟩
  case hx =>
    refine ExitsIn.next_at hpc (i2597 f) (exec_lddw_at hpc (w2598 f) 0 0) ?_
    exact ExitsIn.exit_at (by simp [sbpf, hpc]) (i2599 f) (by simp [sbpf, hfr] <;> rfl)
  case hr => simp [sbpf, invalidInstructionData]; decide
  case hm => simp [sbpf]

/-- Accounts parsed → exit, for empty data or an unknown tag (at most 21
instructions, no store). -/
theorem tail_rejects (f : FeatureSet) {M : Memory} {buf : ByteArray}
    (env : Input M buf) {m : Machine} (st : Parsed M buf m)
    (htag : dataLen buf = 0 ∨ 3 < byteAt buf (dataOff buf + 8)) :
    ∃ t m', t ≤ 21 ∧ ExitsIn (prog f) t m m' ∧ m'.getReg 0 = invalidInstructionData ∧
      m'.mem = m.mem := by
  obtain ⟨hpc, hfr, hr1, hr3, hr6, hr7, hr10, stk, hstk, hmem⟩ := st
  have hsmall := env.wf.small
  have hfits := env.wf.fits
  have hL : dataLen buf < 2 ^ 64 := loadLE_lt _ _ 8
  have hmono : recOff buf (min (count buf) 128) ≤ dataOff buf := recOff_mono buf (Nat.min_le_left _ _)
  have hlen := cleared_load_ge buf (min (count buf) 128) (dataOff buf) 8 hmono
  have htg := cleared_load_ge buf (min (count buf) 128) (dataOff buf + 8) 1 (by omega)
  have rlen := fun a => env.read (prog f).memCfg stk (n := min (count buf) 128) (by omega)
    (env.trailer.sub (o' := dataOff buf) (k' := 8) (by omega) (by omega) (by omega)) (by omega)
    hlen (addr := a)
  -- up to the empty-data check
  have seg : RunsTo (prog f) 9 m (fun m' => m'.pc = 2433 ∧ m'.frames = [] ∧
      (m'.getReg 1).toNat = dataOff buf + 8 ∧ (m'.getReg 2).toNat = dataLen buf ∧
      (m'.getReg 6).toNat = 0x400000000 ∧ m'.mem = m.mem) := by
    salu 2424
    refine RunsTo.next_at (pc := 2425) (by simp [sbpf, hpc]) (i2425 f)
      (exec_load_of_read _ _ _ _ _ _ (value := UInt64.ofNat (dataLen buf)) rfl ?rd) ?_
    case rd =>
      simp only [sbpf, MemSz.bytes, hmem]
      exact rlen _ (by uint_omega)
    salu 2426
    salu 2427
    salu 2428
    sjf 2429
    salu 2430
    salu 2431
    sjf 2432
    exact RunsTo.done ⟨by simp [sbpf, hpc], hfr, by uint_omega, by uint_omega, by uint_omega,
      by simp [sbpf]⟩
  obtain ⟨m1, path, hpc, hfr, hr1, hr2, hr6, hm1⟩ := seg
  by_cases h0 : dataLen buf = 0
  · have step : RunsTo (prog f) 1 m1 (fun m' => m'.pc = 2597 ∧ m'.frames = [] ∧ m'.mem = m1.mem) := by
      sjt 2433 2597
      exact RunsTo.done ⟨rfl, hfr, rfl⟩
    obtain ⟨m2, p2, hpc, hfr, hm2⟩ := step
    obtain ⟨e, hx, hr, hm⟩ := reject_exit f m2 hpc hfr
    exact ⟨_, e, by decide, path.then_exit (p2.then_exit hx), hr, by rw [hm, hm2, hm1]⟩
  · have step : RunsTo (prog f) 5 m1 (fun m' => m'.pc = 2438 ∧ m'.frames = [] ∧
        (m'.getReg 8).toNat = 0x400000000 + (dataOff buf + 8) ∧ m'.mem = m1.mem) := by
      sjf 2433
      salu 2434
      salu 2435
      salu 2436
      salu 2437
      exact RunsTo.done ⟨by simp [sbpf, hpc], hfr, by uint_omega, by simp [sbpf]⟩
    obtain ⟨m2, p2, hpc, hfr, hr8, hm2⟩ := step
    have hB : byteAt buf (dataOff buf + 8) < 256 := loadLE_lt _ _ 1
    have hread : m2.mem.read? (prog f).memCfg (m2.getReg 8) 1 =
        some (UInt64.ofNat (byteAt buf (dataOff buf + 8))) := by
      rw [hm2, hm1, hmem]
      exact env.read _ stk (by omega) (env.trailer.sub (o' := dataOff buf + 8) (k' := 1)
        (by omega) (by omega) (by omega)) (by omega) htg hr8
    have ne : ∀ k : Nat, k ≤ 3 → UInt64.ofNat (byteAt buf (dataOff buf + 8)) ≠ UInt64.ofNat k := by
      intro k hk h
      have := congrArg UInt64.toNat h
      rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at this
      omega
    obtain ⟨e, hx, hr, hm⟩ := dispatch_rejects f m2 hpc hfr _ hread (ne 0 (by decide))
      (ne 1 (by decide)) (ne 2 (by decide)) (ne 3 (by decide))
    exact ⟨_, e, by decide, path.then_exit (p2.then_exit hx), hr, by rw [hm, hm2, hm1]⟩

theorem start_of_init (f : FeatureSet) (M : Memory) (buf : ByteArray) (cu : Nat) (r2 : U64) :
    Start M buf ((prog f).initState cu M r2).toMachine := by
  refine ⟨prog_entryPc f, rfl, rfl, ?_, rfl⟩
  show (stackRegionStart + UInt64.ofNat
    (if (prog f).version.manualStackFrameBump then stackMax else stackFrameSize)).toNat = _
  rw [version f]; decide

/-- **ZAPPOL01 rejects every unknown opcode, from entrypoint to exit.** -/
theorem unknown_tag_rejected (f : FeatureSet) {M : Memory} {b : ByteArray} (inp : Input M b)
    (htag : dataLen b = 0 ∨ 3 < byteAt b (dataOff b + 8))
    {σ : Type} (h : SyscallHandler σ) (env : σ) (cu : Nat) (r2 : U64)
    (hcu : 28 * count b + 41 ≤ cu) :
    ∃ (t : Nat) (m' : Machine) (stk : ByteArray), t ≤ 28 * count b + 41 ∧
      Svm.run (prog f) h ((prog f).initState cu M r2) env =
        .exit ({ m' with cu := cu - t } : VmState) env ∧
      m'.getReg 0 = invalidInstructionData ∧
      -- the only input bytes written are the markers of the first 128 full records
      m'.mem = onStack (walkMem M b (min (count b) 128)) stk ∧
      -- the only CPI instruction in the program is never reached
      ∀ n s, Machine.Steps (prog f) n ((prog f).initState cu M r2).toMachine s → s.pc ≠ 2118 := by
  obtain ⟨t, m', ht, hx, hr, stk, hm⟩ := (walk f inp (start_of_init f M b cu r2)).exits (b := 21)
    (post := fun m' => m'.getReg 0 = invalidInstructionData ∧
      ∃ stk, m'.mem = onStack (walkMem M b (min (count b) 128)) stk)
    (by
      intro mid st
      obtain ⟨u, e, hu, hx, hr, hm⟩ := tail_rejects f inp st htag
      obtain ⟨stk, _, hmem⟩ := st.mem
      exact ⟨u, e, hu, hx, hr, stk, by rw [hm, hmem]⟩) (Nat.le_refl _)
  exact ⟨t, m', stk, by omega, hx.run h env cu (by omega), hr, hm,
    never_at_syscall hx (version f) (i2118 f)⟩

end BytecodeProofs.Zappol01
