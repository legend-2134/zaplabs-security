-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Zappos01.Entry

/-!
# ZAPPOS01: dispatch and the signer check of every instruction

`process_instruction` (pc 337) gets the account array (r2), the account
count (r3, at most 128), the data pointer (r4) and the data length (r5).
It dispatches on the first data byte to one of 11 inlined handlers. Each
handler starts with one or two length guards and then reads
`accounts[0].is_signer`; no handler reaches a syscall or a store outside
its own stack frame before that check.

| tag | pc | accounts ≥ | data ≥ | unsigned |
|---|---|---|---|---|
| 0 | 369 | 7 | 3 | 1124 |
| 1 | 411 | 7 | 3 | 1655 with r5 = 7 |
| 2 | 1021 | 4 | 130 | 1124 |
| 3 | 710 | 6 | 9 | 1124 |
| 4 | 579 | 5 | 2 | 1124 |
| 5 | 925 | 7 | 10 | 1124 |
| 6 | 481 | 6 | 1 | 1124 |
| 7 | 573 | 2 | 2 | 1124 (after `data[1] ≤ 1`) |
| 8 | 807 | 9 | 3 | 1124 |
| 9 | 872 | 3 | 1 | 1124 |
| 10 | 732 | 3 | 1 | 1124 |

Every rejection goes through pc 1655, which returns the `ProgramError`
index in r5 to the entrypoint.
-/

namespace BytecodeProofs.Zappos01
open Svm

/-- Fewest accounts the handler of `tag` accepts. -/
def minAccounts : Nat → Nat
  | 0 => 7 | 1 => 7 | 2 => 4 | 3 => 6 | 4 => 5 | 5 => 7 | 6 => 6 | 7 => 2 | 8 => 9 | _ => 3

/-- Fewest instruction-data bytes (tag included) the handler of `tag` accepts. -/
def minData : Nat → Nat
  | 0 => 3 | 1 => 3 | 2 => 130 | 3 => 9 | 4 => 2 | 5 => 10 | 7 => 2 | 8 => 3 | _ => 1

theorem text_size (f : FeatureSet) {pc : Nat} (h : pc < 5403) : pc < (prog f).text.size := by
  have := prog_text f pc h
  rw [Array.getElem?_eq_some_iff] at this
  exact this.1

/-- Memory inside the handlers: the walk's input memory, some stack. -/
def MemOk (M : Memory) (buf : ByteArray) (m : Machine) : Prop :=
  ∃ stk, stk.size = M.stack.size ∧ Slot0 buf (min (count buf) 128) stk ∧
    m.mem = onStack (walkMem M buf (min (count buf) 128)) stk

/-- Inside `process_instruction`, called from pc 4016. -/
structure H (M : Memory) (buf : ByteArray) (pc : Nat) (m : Machine) : Prop where
  pc : m.pc = pc
  frames : ∃ fr, m.frames = [fr] ∧ fr.pc = 4016
  r4 : (m.getReg 4).toNat = 0x200000000
  r5 : (m.getReg 5).toNat = 2
  r6 : (m.getReg 6).toNat = dataLen buf
  r8 : (m.getReg 8).toNat = min (count buf) 128
  r9 : (m.getReg 9).toNat = 0x400000000 + (dataOff buf + 8)
  r10 : (m.getReg 10).toNat = 0x200002000
  mem : MemOk M buf m

/-- The same, with the data split into tag and rest. -/
structure HR (M : Memory) (buf : ByteArray) (pc : Nat) (m : Machine) : Prop extends H M buf pc m where
  r0 : (m.getReg 0).toNat = dataLen buf - 1
  r2 : (m.getReg 2).toNat = 0x400000000 + (dataOff buf + 9)

/-- At the shared return (pc 1655) with error index `idx`. -/
structure Ret (M : Memory) (buf : ByteArray) (idx : Nat) (m : Machine) : Prop where
  pc : m.pc = 1655
  frames : ∃ fr, m.frames = [fr] ∧ fr.pc = 4016
  r5 : (m.getReg 5).toNat = idx
  mem : MemOk M buf m

/-- accounts[0] is present, a full record, and not a signer. -/
structure Unsigned (buf : ByteArray) : Prop where
  some : 0 < count buf
  full : byteAt buf 8 = 255
  signer : byteAt buf 9 = 0

/-! ## Reads the handlers make -/

theorem read_slot0 (f : FeatureSet) {M : Memory} {buf : ByteArray} (env : Input M buf)
    (u : Unsigned buf) {m : Machine} (h : MemOk M buf m) :
    ∀ a : U64, a.toNat = 0x200000000 → m.mem.read? (prog f).memCfg a 8 = some 0x400000008 := by
  intro a ha
  obtain ⟨stk, hstk, hs0, hmem⟩ := h
  have := env.stack
  have := u.some
  rw [hmem, stack_read _ (gaps f) _ _ (s := 0) (by omega) (by omega) ha, loadLE64,
    show loadLE stk 0 8 = 0x400000008 from hs0 0 8 (by omega) (.full u.full)]
  rfl

theorem read_signer (f : FeatureSet) {M : Memory} {buf : ByteArray} (env : Input M buf)
    (u : Unsigned buf) {m : Machine} (h : MemOk M buf m) :
    ∀ a : U64, a.toNat = 0x400000009 → m.mem.read? (prog f).memCfg a 1 = some 0 := by
  intro a ha
  obtain ⟨stk, hstk, hs0, hmem⟩ := h
  have w : Win M buf 9 1 := (env.header 0 u.some u.full).sub (by simp [recOff]) (by simp [recOff])
    (by decide)
  rw [hmem, env.read _ stk (by omega) w (by omega)
    (cleared_load_unaligned _ _ _ _ (by decide) (by decide)) ha]
  show some (UInt64.ofNat (byteAt buf 9)) = _
  rw [u.signer]; rfl

theorem read_data (f : FeatureSet) {M : Memory} {buf : ByteArray} (env : Input M buf)
    {j : Nat} (hj : j < dataLen buf) {m : Machine} (h : MemOk M buf m) :
    ∀ a : U64, a.toNat = 0x400000000 + (dataOff buf + 8 + j) →
      m.mem.read? (prog f).memCfg a 1 = some (UInt64.ofNat (byteAt buf (dataOff buf + 8 + j))) := by
  intro a ha
  obtain ⟨stk, hstk, hs0, hmem⟩ := h
  have := env.wf.small
  have := env.wf.fits
  have hmono : recOff buf (min (count buf) 128) ≤ dataOff buf := recOff_mono buf (Nat.min_le_left _ _)
  rw [hmem]
  exact env.read _ stk (by omega) (env.trailer.sub (by omega) (by omega) (by omega)) (by omega)
    (cleared_load_ge _ _ _ _ (by omega)) ha

/-! ## From the parsed accounts into `process_instruction` -/

theorem call_process (f : FeatureSet) {M : Memory} {buf : ByteArray} (env : Input M buf)
    {m : Machine} (st : Parsed M buf m) : Reaches (prog f) 21 m (H M buf 343) := by
  obtain ⟨hpc, hfr, hr2, hr5, hr4, hr3, hr10, stk, hstk, hs0, hmem⟩ := st
  have hsmall := env.wf.small
  have hfits := env.wf.fits
  have hL : dataLen buf < 2 ^ 64 := loadLE_lt _ _ 8
  have hmono : recOff buf (min (count buf) 128) ≤ dataOff buf := recOff_mono buf (Nat.min_le_left _ _)
  have hlen := cleared_load_ge buf (min (count buf) 128) (dataOff buf) 8 hmono
  have rlen := fun a => env.read (prog f).memCfg stk (n := min (count buf) 128) (by omega)
    (env.trailer.sub (o' := dataOff buf) (k' := 8) (by omega) (by omega) (by omega)) (by omega)
    hlen (addr := a)
  rw [← hmem] at rlen
  refine Reaches.bind (a := 14) (b := 7) (cut := fun m' => m'.pc = 4016 ∧ m'.frames = [] ∧
      (m'.getReg 2).toNat = 0x200000000 ∧ (m'.getReg 3).toNat = min (count buf) 128 ∧
      (m'.getReg 4).toNat = 0x400000000 + (dataOff buf + 8) ∧
      (m'.getReg 5).toNat = dataLen buf ∧ (m'.getReg 10).toNat = 0x200001000 ∧ m'.mem = m.mem)
    (RunsTo.reaches (n := 14) ?_ (by decide)) ?_ (by decide)
  · salu 4002
    sld 4003 (UInt64.ofNat (dataLen buf)) rlen
    salu 4004
    salu 4005
    salu 4006
    sjf 4007
    salu 4008
    salu 4009
    sjf 4010
    salu 4011
    salu 4012
    salu 4013
    salu 4014
    salu 4015
    exact RunsTo.done ⟨by simp [sbpf, hpc], hfr, by uint_omega, by uint_omega, by uint_omega,
      by uint_omega, by uint_omega, by simp [sbpf]⟩
  rintro m1 ⟨hpc, hfr, hr2, hr3, hr4, hr5, hr10, hm1⟩
  refine Reaches.bind (a := 1) (b := 6) (cut := fun m' => m'.pc = 337 ∧
      (∃ fr, m'.frames = [fr] ∧ fr.pc = 4016) ∧
      (m'.getReg 2).toNat = 0x200000000 ∧ (m'.getReg 3).toNat = min (count buf) 128 ∧
      (m'.getReg 4).toNat = 0x400000000 + (dataOff buf + 8) ∧
      (m'.getReg 5).toNat = dataLen buf ∧ (m'.getReg 10).toNat = 0x200002000 ∧ m'.mem = m1.mem)
    (RunsTo.reaches (n := 1) ?_ (by decide)) ?_ (by decide)
  · refine RunsTo.next_at (pc := 4016) hpc (i4016 f)
      (exec_call_to (t := 337) (version f) hpc (by decide) (text_size f (by decide))
        (by rw [hfr]; decide)) ?_
    exact RunsTo.done ⟨by simp [sbpf], ⟨_, by simp [sbpf, hfr]; rfl, rfl⟩, by uint_omega,
      by uint_omega, by uint_omega, by uint_omega, by uint_omega, by simp [sbpf]⟩
  rintro m2 ⟨hpc, hfr, hr2, hr3, hr4, hr5, hr10, hm2⟩
  refine RunsTo.reaches (n := 6) ?_ (by decide)
  salu 337
  salu 338
  salu 339
  salu 340
  salu 341
  salu 342
  exact RunsTo.done ⟨by simp [sbpf, hpc], by simpa [sbpf] using hfr, by uint_omega, by uint_omega,
    by uint_omega, by uint_omega, by uint_omega, by uint_omega,
    ⟨stk, hstk, hs0, by simp [sbpf, hm2, hm1, hmem]⟩⟩

/-! ## The shared return -/

/-- pc 1655 → pc 4017 with the index in r0. -/
theorem ret_index (f : FeatureSet) {M : Memory} {buf : ByteArray} {idx : Nat} {m : Machine}
    (st : Ret M buf idx m) : RunsTo (prog f) 3 m fun m' =>
      m'.pc = 4017 ∧ m'.frames = [] ∧ (m'.getReg 0).toNat = idx ∧ MemOk M buf m' := by
  obtain ⟨hpc, ⟨fr, hfr, hfp⟩, hr5, stk, hstk, hs0, hmem⟩ := st
  salu 1655
  salu 1656
  refine RunsTo.next_at (pc := 1657) (by simp [sbpf, hpc]) (i1657 f)
    (exec_ret (fr := fr) (rest := []) (by simp [sbpf, hfr])) ?_
  exact RunsTo.done ⟨by simp [sbpf, hfp], by simp [sbpf], by uint_omega,
    ⟨stk, hstk, hs0, by simp [sbpf, hmem]⟩⟩

/-- `ProgramError` indices the guards return. -/
def errorCode : Nat → U64
  | 1 => 0x200000000  -- InvalidArgument
  | 2 => 0x300000000  -- InvalidInstructionData
  | _ => 0x800000000  -- MissingRequiredSignature

/-- The entrypoint maps error index 1 to its builtin code. -/
theorem exit_index1 (f : FeatureSet) {m : Machine} (hpc : m.pc = 4017) (hfr : m.frames = [])
    (h0 : (m.getReg 0).toNat = 1) :
    ∃ m', ExitsIn (prog f) 10 m m' ∧ m'.getReg 0 = 0x200000000 ∧ m'.mem = m.mem := by
  have hr0 : m.getReg 0 = 1 := by rw [← UInt64.toNat_inj, h0]; rfl
  refine ⟨?m', ?hx, ?hr, ?hm⟩
  case hx =>
    refine ExitsIn.next_at hpc (i4017 f) (by simp [sbpf, hr0] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4018 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4019 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4020 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4021 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4023 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4024 f) (by simp [sbpf] <;> rfl) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4089 f)
      (exec_lddw_at (by simp [sbpf, hpc]) (w4090 f) 0 0) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4091 f) (by simp [sbpf] <;> rfl) ?_
    exact ExitsIn.exit_at (by simp [sbpf, hpc]) (i4022 f) (by simp [sbpf, hfr] <;> rfl)
  case hr =>
    rw [Machine.setPc_getReg, Machine.advance_getReg, Machine.getReg_setReg_same]
    decide +kernel
  case hm => rfl

/-- The entrypoint maps error index 2 to its builtin code. -/
theorem exit_index2 (f : FeatureSet) {m : Machine} (hpc : m.pc = 4017) (hfr : m.frames = [])
    (h0 : (m.getReg 0).toNat = 2) :
    ∃ m', ExitsIn (prog f) 11 m m' ∧ m'.getReg 0 = 0x300000000 ∧ m'.mem = m.mem := by
  have hr0 : m.getReg 0 = 2 := by rw [← UInt64.toNat_inj, h0]; rfl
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
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4122 f)
      (exec_lddw_at (by simp [sbpf, hpc]) (w4123 f) 0 0) ?_
    refine ExitsIn.next_at (by simp [sbpf, hpc]) (i4124 f) (by simp [sbpf] <;> rfl) ?_
    exact ExitsIn.exit_at (by simp [sbpf, hpc]) (i4022 f) (by simp [sbpf, hfr] <;> rfl)
  case hr =>
    rw [Machine.setPc_getReg, Machine.advance_getReg, Machine.getReg_setReg_same]
    decide +kernel
  case hm => rfl

/-- The entrypoint maps error index 7 to its builtin code. -/
theorem exit_index7 (f : FeatureSet) {m : Machine} (hpc : m.pc = 4017) (hfr : m.frames = [])
    (h0 : (m.getReg 0).toNat = 7) :
    ∃ m', ExitsIn (prog f) 16 m m' ∧ m'.getReg 0 = 0x800000000 ∧ m'.mem = m.mem := by
  have hr0 : m.getReg 0 = 7 := by rw [← UInt64.toNat_inj, h0]; rfl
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

theorem ret_exits (f : FeatureSet) {M : Memory} {buf : ByteArray} {idx : Nat}
    (hi : idx = 1 ∨ idx = 2 ∨ idx = 7) {m : Machine} (st : Ret M buf idx m) :
    ∃ t m', t ≤ 19 ∧ ExitsIn (prog f) t m m' ∧ m'.getReg 0 = errorCode idx ∧ MemOk M buf m' := by
  obtain ⟨m1, path, hpc, hfr, h0, hm⟩ := ret_index f st
  have fin : ∀ {u e}, u ≤ 16 → ExitsIn (prog f) u m1 e → e.getReg 0 = errorCode idx →
      e.mem = m1.mem → ∃ t m', t ≤ 19 ∧ ExitsIn (prog f) t m m' ∧ m'.getReg 0 = errorCode idx ∧
        MemOk M buf m' := by
    intro u e hu hx hr hme
    obtain ⟨stk, h1, h2, h3⟩ := hm
    exact ⟨_, e, by omega, path.then_exit hx, hr, stk, h1, h2, by rw [hme, h3]⟩
  rcases hi with rfl | rfl | rfl
  · obtain ⟨e, hx, hr, hme⟩ := exit_index1 f hpc hfr h0; exact fin (by decide) hx hr hme
  · obtain ⟨e, hx, hr, hme⟩ := exit_index2 f hpc hfr h0; exact fin (by decide) hx hr hme
  · obtain ⟨e, hx, hr, hme⟩ := exit_index7 f hpc hfr h0; exact fin (by decide) hx hr hme

/-! ## Dispatch -/

/-- Empty instruction data. -/
theorem empty_data (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : H M buf 343 m) (h0 : dataLen buf = 0) : RunsTo (prog f) 1 m (Ret M buf 2) := by
  obtain ⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩ := st
  sjt 343 1655
  exact RunsTo.done ⟨rfl, hfr, hr5, hm⟩

/-- Read the tag. -/
theorem disp_tag (f : FeatureSet) {M : Memory} {buf : ByteArray} (env : Input M buf) {m : Machine}
    (st : H M buf 343 m) (h0 : dataLen buf ≠ 0) : RunsTo (prog f) 3 m fun m' =>
      H M buf 346 m' ∧ (m'.getReg 1).toNat = byteAt buf (dataOff buf + 8) := by
  obtain ⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩ := st
  have hB : byteAt buf (dataOff buf + 8) < 256 := loadLE_lt _ _ 1
  obtain ⟨stk, hstk, hs0, hmem⟩ := hm
  have hst := env.stack
  sjf 343
  refine RunsTo.next_at (pc := 344) (by simp [sbpf, hpc]) (i344 f)
    (exec_store_translated _ _ _ _ _ _ (loc := ⟨.stack, 5472⟩) (by
      simp only [sbpf, MemSz.bytes, hmem, stack_store]
      exact stack_translate _ (gaps f) _ _ _ (by simp; omega) (by omega) (by uint_omega))) ?_
  have hm' : MemOk M buf (m.setMem (onStack (walkMem M buf (min (count buf) 128))
      (storeLE stk 5472 (m.getReg 1).toNat 8))) :=
    ⟨_, by simp [hstk], hs0.store (by omega), rfl⟩
  have rtag := read_data f env (j := 0) (by omega) hm'
  refine RunsTo.next_at (pc := 345) (by simp [sbpf, hpc]) (i345 f)
    (exec_load_of_read _ _ _ _ _ _ (value := UInt64.ofNat (byteAt buf (dataOff buf + 8))) rfl (by
      simp only [sbpf, hmem, stack_store, MemSz.bytes]
      simpa [sbpf] using rtag _ (by uint_omega))) ?_
  refine RunsTo.done ⟨⟨by simp [sbpf, hpc], by simpa [sbpf] using hfr, by uint_omega, by uint_omega, by uint_omega, by uint_omega, by uint_omega, by uint_omega, ?_⟩, by uint_omega⟩
  refine ⟨?stk, ?sz, ?sl, ?eq⟩
  case eq =>
    simp only [sbpf, hmem, stack_store, MemSz.bytes]
    rfl
  case sz => simp [hstk]
  case sl => exact hs0.store (by omega)

/-- Split the data into tag and rest (tags other than 1, 2 and 10). -/
theorem disp_rest (f : FeatureSet) {M : Memory} {buf : ByteArray} (env : Input M buf) {m : Machine}
    {tag : Nat} (st : H M buf 346 m) (h1 : (m.getReg 1).toNat = tag) (h0 : dataLen buf ≠ 0)
    (ht : tag ≠ 10 ∧ tag ≠ 1 ∧ tag ≠ 2) : RunsTo (prog f) 7 m fun m' =>
      HR M buf 353 m' ∧ (m'.getReg 1).toNat = tag := by
  obtain ⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩ := st
  have hL : dataLen buf < 2 ^ 64 := loadLE_lt _ _ 8
  have hsmall := env.wf.small
  have hfits := env.wf.fits
  obtain ⟨stk, hstk, hs0, hmem⟩ := hm
  sjf 346
  sjf 347
  sjf 348
  salu 349
  salu 350
  salu 351
  salu 352
  exact RunsTo.done ⟨⟨⟨by simp [sbpf, hpc], by simpa [sbpf] using hfr, by uint_omega, by uint_omega, by uint_omega, by uint_omega, by uint_omega, by uint_omega, ⟨stk, hstk, hs0, by simp [sbpf, hmem]⟩⟩, by uint_omega, by uint_omega⟩,
    by uint_omega⟩

/-- Past tags 3 and 4. -/
theorem disp_high (f : FeatureSet) {M : Memory} {buf : ByteArray} (env : Input M buf) {m : Machine}
    {tag : Nat} (st : HR M buf 353 m) (h1 : (m.getReg 1).toNat = tag)
    (ht : tag ≠ 3 ∧ tag ≠ 4) : RunsTo (prog f) 10 m fun m' =>
      HR M buf 363 m' ∧ (m'.getReg 1).toNat = tag := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  obtain ⟨stk, hstk, hs0, hmem⟩ := hm
  have hst := env.stack
  sjf 353
  sjf 354
  salu 355
  salu 356
  refine RunsTo.next_at (pc := 357) (by simp [sbpf, hpc]) (i357 f)
    (exec_store_translated _ _ _ _ _ _ (loc := ⟨.stack, 5480⟩) (by
      simp only [sbpf, MemSz.bytes, hmem, stack_store]
      exact stack_translate _ (gaps f) _ _ _ (by simp; omega) (by omega) (by uint_omega))) ?_
  salu 358
  salu 359
  refine RunsTo.next_at (pc := 360) (by simp [sbpf, hpc]) (i360 f)
    (exec_store_translated _ _ _ _ _ _ (loc := ⟨.stack, 5488⟩) (by
      simp only [sbpf, MemSz.bytes, hmem, stack_store]
      exact stack_translate _ (gaps f) _ _ _ (by simp; omega) (by omega) (by uint_omega))) ?_
  salu 361
  salu 362
  refine RunsTo.done ⟨⟨⟨by simp [sbpf, hpc], by simpa [sbpf] using hfr, by uint_omega, by uint_omega, by uint_omega, by uint_omega, by uint_omega, by uint_omega, ?_⟩,
    by uint_omega, by uint_omega⟩, by uint_omega⟩
  refine ⟨?stk, ?sz, ?sl, ?eq⟩
  case eq =>
    simp only [sbpf, hmem, stack_store, MemSz.bytes]
    rfl
  case sz => simp [hstk]
  case sl => exact (hs0.store (by omega)).store (by omega)

theorem branch0 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : HR M buf 363 m) (h1 : (m.getReg 1).toNat = 0) :
    RunsTo (prog f) 6 m (HR M buf 369) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  sjf 363
  sjf 364
  sjf 365
  sjf 366
  sjf 367
  sjf 368
  exact RunsTo.done ⟨⟨by simp [sbpf, hpc], hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩

theorem branch1 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : H M buf 346 m) (h1 : (m.getReg 1).toNat = 1) :
    RunsTo (prog f) 2 m (H M buf 411) := by
  obtain ⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩ := st
  sjf 346
  sjt 347 411
  exact RunsTo.done ⟨by simp [sbpf, hpc], hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩

theorem branch2 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : H M buf 346 m) (h1 : (m.getReg 1).toNat = 2) :
    RunsTo (prog f) 3 m (H M buf 1021) := by
  obtain ⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩ := st
  sjf 346
  sjf 347
  sjt 348 1021
  exact RunsTo.done ⟨by simp [sbpf, hpc], hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩

theorem branch3 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : HR M buf 353 m) (h1 : (m.getReg 1).toNat = 3) :
    RunsTo (prog f) 1 m (HR M buf 710) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  sjt 353 710
  exact RunsTo.done ⟨⟨by simp [sbpf, hpc], hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩

theorem branch4 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : HR M buf 353 m) (h1 : (m.getReg 1).toNat = 4) :
    RunsTo (prog f) 2 m (HR M buf 579) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  sjf 353
  sjt 354 579
  exact RunsTo.done ⟨⟨by simp [sbpf, hpc], hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩

theorem branch5 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : HR M buf 363 m) (h1 : (m.getReg 1).toNat = 5) :
    RunsTo (prog f) 1 m (HR M buf 925) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  sjt 363 925
  exact RunsTo.done ⟨⟨by simp [sbpf, hpc], hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩

theorem branch6 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : HR M buf 363 m) (h1 : (m.getReg 1).toNat = 6) :
    RunsTo (prog f) 2 m (HR M buf 481) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  sjf 363
  sjt 364 481
  exact RunsTo.done ⟨⟨by simp [sbpf, hpc], hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩

theorem branch7 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : HR M buf 363 m) (h1 : (m.getReg 1).toNat = 7) :
    RunsTo (prog f) 3 m (HR M buf 573) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  sjf 363
  sjf 364
  sjt 365 573
  exact RunsTo.done ⟨⟨by simp [sbpf, hpc], hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩

theorem branch8 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : HR M buf 363 m) (h1 : (m.getReg 1).toNat = 8) :
    RunsTo (prog f) 4 m (HR M buf 807) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  sjf 363
  sjf 364
  sjf 365
  sjt 366 807
  exact RunsTo.done ⟨⟨by simp [sbpf, hpc], hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩

theorem branch9 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : HR M buf 363 m) (h1 : (m.getReg 1).toNat = 9) :
    RunsTo (prog f) 5 m (HR M buf 872) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  sjf 363
  sjf 364
  sjf 365
  sjf 366
  sjt 367 872
  exact RunsTo.done ⟨⟨by simp [sbpf, hpc], hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩

theorem branch10 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : H M buf 346 m) (h1 : (m.getReg 1).toNat = 10) :
    RunsTo (prog f) 1 m (H M buf 732) := by
  obtain ⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩ := st
  sjt 346 732
  exact RunsTo.done ⟨by simp [sbpf, hpc], hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩

/-- Any tag past 10 falls through to the error return. -/
theorem branch_unknown (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine} {tag : Nat}
    (st : HR M buf 363 m) (h1 : (m.getReg 1).toNat = tag) (ht : 10 < tag) :
    RunsTo (prog f) 6 m (Ret M buf 2) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  sjf 363
  sjf 364
  sjf 365
  sjf 366
  sjf 367
  sjt 368 1655
  exact RunsTo.done ⟨rfl, hfr, hr5, hm⟩

/-! ## The handlers -/

theorem short0 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : HR M buf 369 m) (h0 : dataLen buf ≠ 0)
    (h : min (count buf) 128 < 7 ∨ dataLen buf < 3) :
    Reaches (prog f) 2 m (Ret M buf 2) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  by_cases ha : min (count buf) 128 < 7
  · refine RunsTo.reaches (n := 1) ?_ (by decide)
    sjt 369 1655
    exact RunsTo.done ⟨rfl, hfr, hr5, hm⟩
  · refine RunsTo.reaches (n := 2) ?_ (by decide)
    sjf 369
    sjt 370 1655
    exact RunsTo.done ⟨rfl, hfr, hr5, hm⟩

theorem unsigned0 (f : FeatureSet) {M : Memory} {buf : ByteArray} (env : Input M buf)
    (u : Unsigned buf) {m : Machine} (st : HR M buf 369 m)
    (ha : 7 ≤ min (count buf) 128) (hd : 3 ≤ dataLen buf) :
    RunsTo (prog f) 7 m (Ret M buf 7) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  have hs := read_slot0 f env u hm
  have hg := read_signer f env u hm
  sjf 369
  sjf 370
  sld 371 0x400000008 hs
  sld 372 0 hg
  sjt 373 1124
  salu 1124
  sja 1125 1655
  exact RunsTo.done ⟨rfl, hfr, by uint_omega, hm⟩

theorem short1 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : H M buf 411 m) (h0 : dataLen buf ≠ 0)
    (h : min (count buf) 128 < 7 ∨ dataLen buf < 3) :
    Reaches (prog f) 2 m (Ret M buf 2) := by
  obtain ⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩ := st
  by_cases ha : min (count buf) 128 < 7
  · refine RunsTo.reaches (n := 1) ?_ (by decide)
    sjt 411 1655
    exact RunsTo.done ⟨rfl, hfr, hr5, hm⟩
  · refine RunsTo.reaches (n := 2) ?_ (by decide)
    sjf 411
    sjt 412 1655
    exact RunsTo.done ⟨rfl, hfr, hr5, hm⟩

theorem unsigned1 (f : FeatureSet) {M : Memory} {buf : ByteArray} (env : Input M buf)
    (u : Unsigned buf) {m : Machine} (st : H M buf 411 m)
    (ha : 7 ≤ min (count buf) 128) (hd : 3 ≤ dataLen buf) :
    RunsTo (prog f) 6 m (Ret M buf 7) := by
  obtain ⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩ := st
  have hs := read_slot0 f env u hm
  have hg := read_signer f env u hm
  sjf 411
  sjf 412
  salu 413
  sld 414 0x400000008 hs
  sld 415 0 hg
  sjt 416 1655
  exact RunsTo.done ⟨rfl, hfr, by uint_omega, hm⟩

theorem short2 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : H M buf 1021 m) (h0 : dataLen buf ≠ 0)
    (h : min (count buf) 128 < 4 ∨ dataLen buf < 130) :
    Reaches (prog f) 2 m (Ret M buf 2) := by
  obtain ⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩ := st
  by_cases ha : min (count buf) 128 < 4
  · refine RunsTo.reaches (n := 1) ?_ (by decide)
    sjt 1021 1655
    exact RunsTo.done ⟨rfl, hfr, hr5, hm⟩
  · refine RunsTo.reaches (n := 2) ?_ (by decide)
    sjf 1021
    sjt 1022 1655
    exact RunsTo.done ⟨rfl, hfr, hr5, hm⟩

theorem unsigned2 (f : FeatureSet) {M : Memory} {buf : ByteArray} (env : Input M buf)
    (u : Unsigned buf) {m : Machine} (st : H M buf 1021 m)
    (ha : 4 ≤ min (count buf) 128) (hd : 130 ≤ dataLen buf) :
    RunsTo (prog f) 7 m (Ret M buf 7) := by
  obtain ⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩ := st
  have hs := read_slot0 f env u hm
  have hg := read_signer f env u hm
  sjf 1021
  sjf 1022
  sld 1023 0x400000008 hs
  sld 1024 0 hg
  sjt 1025 1124
  salu 1124
  sja 1125 1655
  exact RunsTo.done ⟨rfl, hfr, by uint_omega, hm⟩

theorem short4 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : HR M buf 579 m) (h0 : dataLen buf ≠ 0)
    (h : min (count buf) 128 < 5 ∨ dataLen buf < 2) :
    Reaches (prog f) 2 m (Ret M buf 2) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  by_cases ha : min (count buf) 128 < 5
  · refine RunsTo.reaches (n := 1) ?_ (by decide)
    sjt 579 1655
    exact RunsTo.done ⟨rfl, hfr, hr5, hm⟩
  · refine RunsTo.reaches (n := 2) ?_ (by decide)
    sjf 579
    sjt 580 1655
    exact RunsTo.done ⟨rfl, hfr, hr5, hm⟩

theorem unsigned4 (f : FeatureSet) {M : Memory} {buf : ByteArray} (env : Input M buf)
    (u : Unsigned buf) {m : Machine} (st : HR M buf 579 m)
    (ha : 5 ≤ min (count buf) 128) (hd : 2 ≤ dataLen buf) :
    RunsTo (prog f) 7 m (Ret M buf 7) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  have hs := read_slot0 f env u hm
  have hg := read_signer f env u hm
  sjf 579
  sjf 580
  sld 581 0x400000008 hs
  sld 582 0 hg
  sjt 583 1124
  salu 1124
  sja 1125 1655
  exact RunsTo.done ⟨rfl, hfr, by uint_omega, hm⟩

theorem short5 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : HR M buf 925 m) (h0 : dataLen buf ≠ 0)
    (h : min (count buf) 128 < 7 ∨ dataLen buf < 10) :
    Reaches (prog f) 2 m (Ret M buf 2) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  by_cases ha : min (count buf) 128 < 7
  · refine RunsTo.reaches (n := 1) ?_ (by decide)
    sjt 925 1655
    exact RunsTo.done ⟨rfl, hfr, hr5, hm⟩
  · refine RunsTo.reaches (n := 2) ?_ (by decide)
    sjf 925
    sjt 926 1655
    exact RunsTo.done ⟨rfl, hfr, hr5, hm⟩

theorem unsigned5 (f : FeatureSet) {M : Memory} {buf : ByteArray} (env : Input M buf)
    (u : Unsigned buf) {m : Machine} (st : HR M buf 925 m)
    (ha : 7 ≤ min (count buf) 128) (hd : 10 ≤ dataLen buf) :
    RunsTo (prog f) 7 m (Ret M buf 7) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  have hs := read_slot0 f env u hm
  have hg := read_signer f env u hm
  sjf 925
  sjf 926
  sld 927 0x400000008 hs
  sld 928 0 hg
  sjt 929 1124
  salu 1124
  sja 1125 1655
  exact RunsTo.done ⟨rfl, hfr, by uint_omega, hm⟩

theorem short6 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : HR M buf 481 m) (h0 : dataLen buf ≠ 0)
    (h : min (count buf) 128 < 6 ∨ dataLen buf < 1) :
    Reaches (prog f) 2 m (Ret M buf 2) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  by_cases ha : min (count buf) 128 < 6
  · refine RunsTo.reaches (n := 1) ?_ (by decide)
    sjt 481 1655
    exact RunsTo.done ⟨rfl, hfr, hr5, hm⟩
  · omega

theorem unsigned6 (f : FeatureSet) {M : Memory} {buf : ByteArray} (env : Input M buf)
    (u : Unsigned buf) {m : Machine} (st : HR M buf 481 m)
    (ha : 6 ≤ min (count buf) 128) (hd : 1 ≤ dataLen buf) :
    RunsTo (prog f) 6 m (Ret M buf 7) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  have hs := read_slot0 f env u hm
  have hg := read_signer f env u hm
  sjf 481
  sld 482 0x400000008 hs
  sld 483 0 hg
  sjt 484 1124
  salu 1124
  sja 1125 1655
  exact RunsTo.done ⟨rfl, hfr, by uint_omega, hm⟩

theorem short8 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : HR M buf 807 m) (h0 : dataLen buf ≠ 0)
    (h : min (count buf) 128 < 9 ∨ dataLen buf < 3) :
    Reaches (prog f) 2 m (Ret M buf 2) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  by_cases ha : min (count buf) 128 < 9
  · refine RunsTo.reaches (n := 1) ?_ (by decide)
    sjt 807 1655
    exact RunsTo.done ⟨rfl, hfr, hr5, hm⟩
  · refine RunsTo.reaches (n := 2) ?_ (by decide)
    sjf 807
    sjt 808 1655
    exact RunsTo.done ⟨rfl, hfr, hr5, hm⟩

theorem unsigned8 (f : FeatureSet) {M : Memory} {buf : ByteArray} (env : Input M buf)
    (u : Unsigned buf) {m : Machine} (st : HR M buf 807 m)
    (ha : 9 ≤ min (count buf) 128) (hd : 3 ≤ dataLen buf) :
    RunsTo (prog f) 7 m (Ret M buf 7) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  have hs := read_slot0 f env u hm
  have hg := read_signer f env u hm
  sjf 807
  sjf 808
  sld 809 0x400000008 hs
  sld 810 0 hg
  sjt 811 1124
  salu 1124
  sja 1125 1655
  exact RunsTo.done ⟨rfl, hfr, by uint_omega, hm⟩

theorem short9 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : HR M buf 872 m) (h0 : dataLen buf ≠ 0)
    (h : min (count buf) 128 < 3 ∨ dataLen buf < 1) :
    Reaches (prog f) 2 m (Ret M buf 2) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  by_cases ha : min (count buf) 128 < 3
  · refine RunsTo.reaches (n := 1) ?_ (by decide)
    sjt 872 1655
    exact RunsTo.done ⟨rfl, hfr, hr5, hm⟩
  · omega

theorem unsigned9 (f : FeatureSet) {M : Memory} {buf : ByteArray} (env : Input M buf)
    (u : Unsigned buf) {m : Machine} (st : HR M buf 872 m)
    (ha : 3 ≤ min (count buf) 128) (hd : 1 ≤ dataLen buf) :
    RunsTo (prog f) 6 m (Ret M buf 7) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  have hs := read_slot0 f env u hm
  have hg := read_signer f env u hm
  sjf 872
  sld 873 0x400000008 hs
  sld 874 0 hg
  sjt 875 1124
  salu 1124
  sja 1125 1655
  exact RunsTo.done ⟨rfl, hfr, by uint_omega, hm⟩

theorem short10 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : H M buf 732 m) (h0 : dataLen buf ≠ 0)
    (h : min (count buf) 128 < 3 ∨ dataLen buf < 1) :
    Reaches (prog f) 2 m (Ret M buf 2) := by
  obtain ⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩ := st
  by_cases ha : min (count buf) 128 < 3
  · refine RunsTo.reaches (n := 1) ?_ (by decide)
    sjt 732 1655
    exact RunsTo.done ⟨rfl, hfr, hr5, hm⟩
  · omega

theorem unsigned10 (f : FeatureSet) {M : Memory} {buf : ByteArray} (env : Input M buf)
    (u : Unsigned buf) {m : Machine} (st : H M buf 732 m)
    (ha : 3 ≤ min (count buf) 128) (hd : 1 ≤ dataLen buf) :
    RunsTo (prog f) 6 m (Ret M buf 7) := by
  obtain ⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩ := st
  have hs := read_slot0 f env u hm
  have hg := read_signer f env u hm
  sjf 732
  sld 733 0x400000008 hs
  sld 734 0 hg
  sjt 735 1124
  salu 1124
  sja 1125 1655
  exact RunsTo.done ⟨rfl, hfr, by uint_omega, hm⟩

theorem short3 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : HR M buf 710 m) (h0 : dataLen buf ≠ 0)
    (h : min (count buf) 128 < 6 ∨ dataLen buf < 9) :
    Reaches (prog f) 2 m (Ret M buf 2) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  by_cases ha : min (count buf) 128 < 6
  · refine RunsTo.reaches (n := 1) ?_ (by decide)
    sjt 710 1655
    exact RunsTo.done ⟨rfl, hfr, hr5, hm⟩
  · refine RunsTo.reaches (n := 2) ?_ (by decide)
    sjf 710
    sjt 711 1655
    exact RunsTo.done ⟨rfl, hfr, hr5, hm⟩

theorem short7 (f : FeatureSet) {M : Memory} {buf : ByteArray} {m : Machine}
    (st : HR M buf 573 m) (h0 : dataLen buf ≠ 0)
    (h : min (count buf) 128 < 2 ∨ dataLen buf < 2) :
    Reaches (prog f) 2 m (Ret M buf 2) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  by_cases ha : min (count buf) 128 < 2
  · refine RunsTo.reaches (n := 1) ?_ (by decide)
    sjt 573 1655
    exact RunsTo.done ⟨rfl, hfr, hr5, hm⟩
  · refine RunsTo.reaches (n := 2) ?_ (by decide)
    sjf 573
    sjt 574 1655
    exact RunsTo.done ⟨rfl, hfr, hr5, hm⟩

/-- Tag 3 first splits the account list (`split_at(4)`, pc 3867). -/
theorem unsigned3 (f : FeatureSet) {M : Memory} {buf : ByteArray} (env : Input M buf)
    (u : Unsigned buf) {m : Machine} (st : HR M buf 710 m)
    (ha : 6 ≤ min (count buf) 128) (hd : 9 ≤ dataLen buf) :
    RunsTo (prog f) 21 m (Ret M buf 7) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  have hst := env.stack
  refine RunsTo.bind (n := 8) (k := 13) (cut := fun m' => m'.pc = 718 ∧
      (∃ fr, m'.frames = [fr] ∧ fr.pc = 4016) ∧ (m'.getReg 1).toNat = 4 ∧
      (m'.getReg 2).toNat = 0x200000000 ∧ (m'.getReg 3).toNat = min (count buf) 128 ∧
      (m'.getReg 7).toNat = 0x200000000 ∧ (m'.getReg 10).toNat = 0x200002000 ∧ MemOk M buf m') ?_ ?_
  · obtain ⟨stk, hstk, hs0, hmem⟩ := hm
    sjf 710
    sjf 711
    refine RunsTo.next_at (pc := 712) (by simp [sbpf, hpc]) (i712 f)
      (exec_store_translated _ _ _ _ _ _ (loc := ⟨.stack, 5488⟩) (by
        simp only [sbpf, MemSz.bytes, hmem, stack_store]
        exact stack_translate _ (gaps f) _ _ _ (by simp; omega) (by omega) (by uint_omega))) ?_
    refine RunsTo.next_at (pc := 713) (by simp [sbpf, hpc]) (i713 f)
      (exec_store_translated _ _ _ _ _ _ (loc := ⟨.stack, 5480⟩) (by
        simp only [sbpf, MemSz.bytes, hmem, stack_store]
        exact stack_translate _ (gaps f) _ _ _ (by simp; omega) (by omega) (by uint_omega))) ?_
    salu 714
    salu 715
    salu 716
    salu 717
    refine RunsTo.done ⟨by simp [sbpf, hpc], by simpa [sbpf] using hfr, by uint_omega, by uint_omega,
      by uint_omega, by uint_omega, by uint_omega, ?_⟩
    refine ⟨?stk, ?sz, ?sl, ?eq⟩
    case eq =>
      simp only [sbpf, hmem, stack_store, MemSz.bytes]
      rfl
    case sz => simp [hstk]
    case sl => exact (hs0.store (by omega)).store (by omega)
  rintro m1 ⟨hpc, ⟨fr, hfr, hfp⟩, hr1, hr2, hr3, hr7, hr10, hm⟩
  -- the call and the helper
  refine RunsTo.bind (n := 8) (k := 5) (cut := fun m' => m'.pc = 719 ∧
      (∃ fr, m'.frames = [fr] ∧ fr.pc = 4016) ∧ (m'.getReg 7).toNat = 0x200000000 ∧
      MemOk M buf m') ?_ ?_
  · refine RunsTo.next_at (pc := 718) hpc (i718 f)
      (exec_call_to (t := 3867) (version f) hpc (by decide) (text_size f (by decide))
        (by rw [hfr]; simp [maxCallDepth])) ?_
    sjf 3867
    refine RunsTo.next_at (pc := 3868) (by simp [sbpf]) (i3868 f) exec_sub64_reg ?_
    salu 3869
    salu 3870
    salu 3871
    salu 3872
    refine RunsTo.next_at (pc := 3873) (by simp [sbpf]) (i3873 f)
      (exec_ret (rest := [fr]) (by simp [sbpf, hfr]; rfl)) ?_
    obtain ⟨stk, hstk, hs0, hmem⟩ := hm
    exact RunsTo.done ⟨by simp [sbpf], ⟨fr, by simp [sbpf], hfp⟩, by uint_omega,
      ⟨stk, hstk, hs0, by simp [sbpf, hmem]⟩⟩
  rintro m2 ⟨hpc, hfr, hr7, hm⟩
  have hs := read_slot0 f env u hm
  have hg := read_signer f env u hm
  sld 719 0x400000008 hs
  sld 720 0 hg
  sjt 721 1124
  salu 1124
  sja 1125 1655
  exact RunsTo.done ⟨rfl, hfr, by uint_omega, hm⟩

/-- Tag 7 checks `data[1] ≤ 1` before the signer. -/
theorem unsigned7 (f : FeatureSet) {M : Memory} {buf : ByteArray} (env : Input M buf)
    (u : Unsigned buf) {m : Machine} (st : HR M buf 573 m)
    (ha : 2 ≤ min (count buf) 128) (hd : 2 ≤ dataLen buf)
    (hv : byteAt buf (dataOff buf + 9) ≤ 1) : RunsTo (prog f) 9 m (Ret M buf 7) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  have hB : byteAt buf (dataOff buf + 9) < 256 := loadLE_lt _ _ 1
  have hs := read_slot0 f env u hm
  have hg := read_signer f env u hm
  have hw := read_data f env (j := 1) (by omega) hm
  sjf 573
  sjf 574
  sld 575 (UInt64.ofNat (byteAt buf (dataOff buf + 9))) hw
  sjt 576 1091
  sld 1091 0x400000008 hs
  sld 1092 0 hg
  sjt 1093 1124
  salu 1124
  sja 1125 1655
  exact RunsTo.done ⟨rfl, hfr, by uint_omega, hm⟩

theorem invalid7 (f : FeatureSet) {M : Memory} {buf : ByteArray} (env : Input M buf)
    {m : Machine} (st : HR M buf 573 m)
    (ha : 2 ≤ min (count buf) 128) (hd : 2 ≤ dataLen buf)
    (hv : 1 < byteAt buf (dataOff buf + 9)) : RunsTo (prog f) 6 m (Ret M buf 1) := by
  obtain ⟨⟨hpc, hfr, hr4, hr5, hr6, hr8, hr9, hr10, hm⟩, hr0, hr2⟩ := st
  have hB : byteAt buf (dataOff buf + 9) < 256 := loadLE_lt _ _ 1
  have hw := read_data f env (j := 1) (by omega) hm
  sjf 573
  sjf 574
  sld 575 (UInt64.ofNat (byteAt buf (dataOff buf + 9))) hw
  sjf 576
  salu 577
  sja 578 1655
  exact RunsTo.done ⟨rfl, hfr, by uint_omega, hm⟩

end BytecodeProofs.Zappos01
