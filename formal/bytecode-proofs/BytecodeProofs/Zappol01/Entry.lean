-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Zappol01.Code
import BytecodeProofs.Step

/-!
# ZAPPOL01: the entrypoint's account walk (pc 2342–2437)

Pinocchio's `entrypoint!` deserializer, inlined into `entrypoint`:

    2342–2352  n := [r1]; k := min n 128; r1 := 8 (offset); r3 := array
    2353–2388  loop A, k times: record i at offset r1
                 marker = 0xff: store 0 to the marker, read the data
                   length, r1 := alignUp(r1 + 88 + len + 10240) + 8,
                   store the record's address into the array
                 marker ≠ 0xff: copy array[marker] into the array, r1 += 8
    2389–2417  loop B, n - k times: the same walk without stores
    2418–2437  data length, data pointer, program-id pointer
    2438       tag := data[0]; dispatch

Register use in loop A: r6 input, r1 offset, r2 n, r7 k, r4 iterations
left, r3 next array slot (array at r10 - 0x838). In loop B: r2 iterations
left, r3 scratch.
-/

namespace BytecodeProofs.Zappol01
open Svm

/-- Loop A at pc `pc` after `i` records. -/
structure AState (M : Memory) (buf : ByteArray) (pc i : Nat) (m : Machine) :
    Prop where
  pc : m.pc = pc
  frames : m.frames = []
  r1 : (m.getReg 1).toNat = recOff buf i
  r2 : (m.getReg 2).toNat = count buf
  r3 : (m.getReg 3).toNat = 0x200001000 - 0x838 + 8 * i
  r4 : (m.getReg 4).toNat = min (count buf) 128 - i
  r6 : (m.getReg 6).toNat = 0x400000000
  r7 : (m.getReg 7).toNat = min (count buf) 128
  r10 : (m.getReg 10).toNat = 0x200001000
  mem : ∃ stk, stk.size = M.stack.size ∧ m.mem = onStack (walkMem M buf i) stk

theorem version (f : FeatureSet) : (prog f).version = .v3 := prog_version f

theorem gaps (f : FeatureSet) : (prog f).memCfg.stackGaps = false := stackGaps_v3 _ (version f)

/-- One loop-A iteration over a full record (27 instructions). -/
theorem iterA_fresh (f : FeatureSet) {M : Memory} {buf : ByteArray}
    (env : Input M buf) {i : Nat} {m : Machine} (st : AState M buf 2353 i m)
    (hi : i < min (count buf) 128) (hf : byteAt buf (recOff buf i) = 255) :
    RunsTo (prog f) 27 m (AState M buf 2388 (i + 1)) := by
  obtain ⟨hpc, hfr, hr1, hr2, hr3, hr4, hr6, hr7, hr10, stk, hstk, hmem⟩ := st
  have hsmall := env.wf.small
  have hst := env.stack
  have hnext := recOff_le env.wf (i := i + 1) (by omega)
  have hge := recEnd_fresh_ge buf (recOff buf i) hf
  have hend := recEnd_fresh buf (recOff buf i) hf
  simp only [recOff] at hnext
  have hD : u64At buf (recOff buf i + 80) < 2 ^ 64 := loadLE_lt _ _ _
  -- the marker, read from the current buffer
  have hmark : loadLE (cleared buf i) (recOff buf i) 1 = byteAt buf (recOff buf i) :=
    cleared_load_ge _ _ _ _ (Nat.le_refl _)
  have hcl : storeLE (cleared buf i) (recOff buf i) 0 1 = cleared buf (i + 1) := by
    simp [cleared, hf]
  have hlen : loadLE (cleared buf (i + 1)) (recOff buf i + 80) 8 = u64At buf (recOff buf i + 80) := by
    rw [← hcl, loadLE_storeLE_disjoint _ _ _ _ _ _ (Or.inr (by omega)),
      cleared_load_ge _ _ _ _ (by omega)]
  have hpk : poke (walkMem M buf i) (recOff buf i) = walkMem M buf (i + 1) := by
    simp [walkMem, hf]
  have rmark := fun a => env.read (prog f).memCfg stk (n := i) (by omega) (env.mark i (by omega))
    (by omega) hmark (addr := a)
  have rlen := fun a => env.read (prog f).memCfg stk (n := i + 1) (by omega)
    ((env.header i (by omega) hf).sub (o' := recOff buf i + 80) (k' := 8) (by omega) (by omega)
      (by omega)) (by omega) hlen (addr := a)
  have hD8 := Nat.mod_eq_of_lt hD
  have hsucc : recOff buf (i + 1) = recEnd buf (recOff buf i) := rfl
  -- 2353 mov64 r5, r6 ; 2354 add64 r5, r1
  salu 2353
  salu 2354
  -- 2355 ldxb r0, [r5]: the marker
  refine RunsTo.next_at (pc := 2355) (by simp [sbpf, hpc]) (i2355 f)
    (exec_load_of_read _ _ _ _ _ _ (value := 255) rfl ?rd) ?_
  case rd =>
    simp only [sbpf, MemSz.bytes, hmem]
    rw [rmark _ (by uint_omega)]
    show some (UInt64.ofNat (byteAt buf (recOff buf i))) = _
    rw [hf]; rfl
  sjt 2356 2365
  -- 2365 stb [r5], 0: clear the marker
  refine RunsTo.next_at (pc := 2365) (by simp [sbpf, hpc]) (i2365 f)
    (exec_store_translated _ _ _ _ _ _ (loc := locOf (walkMem M buf i) (recOff buf i)) ?tr) ?_
  case tr =>
    simp only [sbpf, MemSz.bytes, hmem]
    exact win_translate _ stk (env.walk (env.mark i (by omega)) i (by omega)) (by omega) true (by uint_omega)
  sjf 2366
  -- 2367 ldxdw r8, [r5+0x50]: the data length
  refine RunsTo.next_at (pc := 2367) (by simp [sbpf, hpc]) (i2367 f)
    (exec_load_of_read _ _ _ _ _ _ (value := UInt64.ofNat (u64At buf (recOff buf i + 80))) rfl ?rd2) ?_
  case rd2 =>
    simp only [sbpf, MemSz.bytes, hmem, onStack_store_input, hpk]
    exact rlen _ (by uint_omega)
  salu 2368
  salu 2369
  salu 2370
  sjf 2371
  salu 2372
  salu 2373
  sjf 2374
  sjf 2375
  salu 2376
  salu 2377
  salu 2378
  salu 2379
  salu 2380
  sjf 2381
  sjf 2382
  -- 2383 stxdw [r3], r5: the record's address into the array
  refine RunsTo.next_at (pc := 2383) (by simp [sbpf, hpc]) (i2383 f)
    (exec_store_translated _ _ _ _ _ _ (loc := ⟨.stack, 0x7c8 + 8 * i⟩) ?tr2) ?_
  case tr2 =>
    simp only [sbpf, MemSz.bytes, hmem, onStack_store_input, hpk]
    exact stack_translate _ (gaps f) _ _ _ (by omega) (by omega) (by uint_omega)
  salu 2384
  salu 2385
  salu 2386
  salu 2387
  refine RunsTo.done ⟨by simp [sbpf, hpc], by simp [sbpf, hfr], by uint_omega, by uint_omega,
    by uint_omega, by uint_omega, by uint_omega, by uint_omega, by uint_omega, ?_⟩
  refine ⟨?stk, ?sz, ?eq⟩
  case eq =>
    simp only [sbpf, hmem, onStack_store_input, stack_store, MemSz.bytes, hpk]
    rfl
  case sz => simp [hstk]


/-- One loop-A iteration over a duplicate marker (15 instructions): copy
`array[marker]` into the next slot. -/
theorem iterA_dup (f : FeatureSet) {M : Memory} {buf : ByteArray}
    (env : Input M buf) {i : Nat} {m : Machine} (st : AState M buf 2353 i m)
    (hi : i < min (count buf) 128) (hf : byteAt buf (recOff buf i) ≠ 255) :
    RunsTo (prog f) 15 m (AState M buf 2388 (i + 1)) := by
  obtain ⟨hpc, hfr, hr1, hr2, hr3, hr4, hr6, hr7, hr10, stk, hstk, hmem⟩ := st
  have hsmall := env.wf.small
  have hst := env.stack
  have hnext := recOff_le env.wf (i := i + 1) (by omega)
  have hsucc : recOff buf (i + 1) = recEnd buf (recOff buf i) := rfl
  have hend := recEnd_dup buf (recOff buf i) hf
  have hB : byteAt buf (recOff buf i) < 256 := loadLE_lt _ _ 1
  have hmark : loadLE (cleared buf i) (recOff buf i) 1 = byteAt buf (recOff buf i) :=
    cleared_load_ge _ _ _ _ (Nat.le_refl _)
  have hcl : walkMem M buf (i + 1) = walkMem M buf i := by simp [walkMem, hf]
  have rmark := fun a => env.read (prog f).memCfg stk (n := i) (by omega) (env.mark i (by omega))
    (by omega) hmark (addr := a)
  -- the slot the marker names, and the slot this iteration fills
  let src := 0x7c8 + 8 * byteAt buf (recOff buf i)
  let v := loadLE64 stk src 8
  refine RunsTo.bind (n := 5) (k := 10) (cut := fun m' => m'.pc = 2358 ∧ m'.frames = [] ∧
      (m'.getReg 0).toNat = byteAt buf (recOff buf i) ∧ m'.getReg 1 = m.getReg 1 ∧
      m'.getReg 2 = m.getReg 2 ∧ m'.getReg 3 = m.getReg 3 ∧ m'.getReg 4 = m.getReg 4 ∧
      m'.getReg 6 = m.getReg 6 ∧ m'.getReg 7 = m.getReg 7 ∧ m'.getReg 10 = m.getReg 10 ∧
      m'.mem = m.mem) ?s1 ?s2
  case s1 =>
    salu 2353
    salu 2354
    refine RunsTo.next_at (pc := 2355) (by simp [sbpf, hpc]) (i2355 f)
      (exec_load_of_read _ _ _ _ _ _ (value := UInt64.ofNat (byteAt buf (recOff buf i))) rfl ?rd) ?_
    case rd =>
      simp only [sbpf, MemSz.bytes, hmem]
      exact rmark _ (by uint_omega)
    sjf 2356
    sjf 2357
    exact RunsTo.done ⟨by simp [sbpf, hpc], by simp [sbpf, hfr], by uint_omega, by simp [sbpf],
      by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf],
      by simp [sbpf]⟩
  intro m1 ⟨hpc, hfr1, h0, h1, h2, h3, h4, h6, h7, h10, hm1⟩
  rw [← h1] at hr1; rw [← h2] at hr2; rw [← h3] at hr3; rw [← h4] at hr4; rw [← h6] at hr6
  rw [← h7] at hr7; rw [← h10] at hr10; rw [hmem] at hm1
  refine RunsTo.bind (n := 4) (k := 6) (cut := fun m' => m'.pc = 2362 ∧ m'.frames = [] ∧
      (m'.getReg 5).toNat = 0x200000000 + src ∧ m'.getReg 1 = m1.getReg 1 ∧
      m'.getReg 2 = m1.getReg 2 ∧ m'.getReg 3 = m1.getReg 3 ∧ m'.getReg 4 = m1.getReg 4 ∧
      m'.getReg 6 = m1.getReg 6 ∧ m'.getReg 7 = m1.getReg 7 ∧ m'.getReg 10 = m1.getReg 10 ∧
      m'.mem = m1.mem) ?s3 ?s4
  case s3 =>
    salu 2358
    salu 2359
    salu 2360
    salu 2361
    exact RunsTo.done ⟨by simp [sbpf, hpc], by simp [sbpf, hfr1], by uint_omega, by simp [sbpf],
      by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf],
      by simp [sbpf]⟩
  intro m2 ⟨hpc, hfr2, h5, h1, h2, h3, h4, h6, h7, h10, hm2⟩
  rw [← h1] at hr1; rw [← h2] at hr2; rw [← h3] at hr3; rw [← h4] at hr4; rw [← h6] at hr6
  rw [← h7] at hr7; rw [← h10] at hr10; rw [hm1] at hm2
  refine RunsTo.next_at (pc := 2362) (by simp [sbpf, hpc]) (i2362 f)
    (exec_load_of_read _ _ _ _ _ _ (value := v) rfl ?rd2) ?_
  case rd2 =>
    simp only [sbpf, MemSz.bytes, hm2]
    exact stack_read _ (gaps f) _ _ (s := src) (by omega) (by omega) (by uint_omega)
  refine RunsTo.next_at (pc := 2363) (by simp [sbpf, hpc]) (i2363 f)
    (exec_store_translated _ _ _ _ _ _ (loc := ⟨.stack, 0x7c8 + 8 * i⟩) ?tr) ?_
  case tr =>
    simp only [sbpf, MemSz.bytes, hm2]
    exact stack_translate _ (gaps f) _ _ _ (by omega) (by omega) (by uint_omega)
  sja 2364 2385
  salu 2385
  salu 2386
  salu 2387
  refine RunsTo.done ⟨by simp [sbpf, hpc], by simp [sbpf, hfr2], by uint_omega, by uint_omega,
    by uint_omega, by uint_omega, by uint_omega, by uint_omega, by uint_omega, ?_⟩
  refine ⟨?stk, ?sz, ?eq⟩
  case eq =>
    simp only [sbpf, hm2, stack_store, MemSz.bytes, hcl]
    rfl
  case sz => simp [hstk]

/-! ## Loop A, all iterations -/

/-- From the head of loop A with `j + 1` records left to the first
instruction after the loop. -/
theorem loopA (f : FeatureSet) {M : Memory} {buf : ByteArray}
    (env : Input M buf) (j : Nat) : ∀ (i : Nat) (m : Machine),
    i + (j + 1) = min (count buf) 128 → AState M buf 2353 i m →
    Reaches (prog f) (28 * (j + 1)) m (AState M buf 2389 (min (count buf) 128)) := by
  have hstep : ∀ (i : Nat) (m : Machine), i < min (count buf) 128 → AState M buf 2353 i m →
      Reaches (prog f) 27 m (AState M buf 2388 (i + 1)) := by
    intro i m hi st
    by_cases hf : byteAt buf (recOff buf i) = 255
    · exact (iterA_fresh f env st hi hf).reaches (by decide)
    · exact (iterA_dup f env st hi hf).reaches (by decide)
  induction j with
  | zero =>
    intro i m hi st
    refine (hstep i m (by omega) st).bind (b := 1) ?_ (by omega)
    rintro m1 ⟨hpc, hfr, hr1, hr2, hr3, hr4, hr6, hr7, hr10, hm⟩
    refine RunsTo.reaches (n := 1) ?_ (by decide)
    sjf 2388
    rw [← hi]
    exact RunsTo.done ⟨by simp [sbpf, hpc], hfr, hr1, hr2, hr3, hr4, hr6, hr7, hr10, hm⟩
  | succ j ih =>
    intro i m hi st
    refine (hstep i m (by omega) st).bind (b := 1 + 28 * (j + 1)) ?_ (by omega)
    rintro m1 ⟨hpc, hfr, hr1, hr2, hr3, hr4, hr6, hr7, hr10, hm⟩
    refine Reaches.bind (a := 1) (b := 28 * (j + 1)) (cut := AState M buf 2353 (i + 1))
      (RunsTo.reaches (n := 1) ?_ (by decide)) (fun mid h => ih (i + 1) mid (by omega) h) (by omega)
    sjt 2388 2353
    exact RunsTo.done ⟨rfl, hfr, hr1, hr2, hr3, hr4, hr6, hr7, hr10, hm⟩

/-! ## Loop B -/

/-- Loop B at its head (pc 2390) after `i` positions, `i ≥ 128`. No store
happens here, so memory stays as loop A left it. -/
structure BState (M : Memory) (buf : ByteArray) (pc i : Nat) (m : Machine) :
    Prop where
  pc : m.pc = pc
  frames : m.frames = []
  r1 : (m.getReg 1).toNat = recOff buf i
  r2 : (m.getReg 2).toNat = count buf - i
  r6 : (m.getReg 6).toNat = 0x400000000
  r7 : (m.getReg 7).toNat = min (count buf) 128
  r10 : (m.getReg 10).toNat = 0x200001000
  mem : ∃ stk, stk.size = M.stack.size ∧
    m.mem = onStack (walkMem M buf (min (count buf) 128)) stk

theorem iterB_dup (f : FeatureSet) {M : Memory} {buf : ByteArray}
    (env : Input M buf) {i : Nat} {m : Machine} (st : BState M buf 2390 i m)
    (hk : min (count buf) 128 ≤ i) (hi : i < count buf) (hf : byteAt buf (recOff buf i) ≠ 255) :
    RunsTo (prog f) 10 m (BState M buf 2390 (i + 1)) := by
  obtain ⟨hpc, hfr, hr1, hr2, hr6, hr7, hr10, stk, hstk, hmem⟩ := st
  have hsmall := env.wf.small
  have hnext := recOff_le env.wf (i := i + 1) (by omega)
  have hsucc : recOff buf (i + 1) = recEnd buf (recOff buf i) := rfl
  have hend := recEnd_dup buf (recOff buf i) hf
  have hB : byteAt buf (recOff buf i) < 256 := loadLE_lt _ _ 1
  have hC : count buf < 2 ^ 64 := loadLE_lt _ _ 8
  have hmark := cleared_load_ge buf (min (count buf) 128) (recOff buf i) 1 (recOff_mono buf hk)
  have rmark := fun a => env.read (prog f).memCfg stk (n := min (count buf) 128) (by omega)
    (env.mark i hi) (by omega) hmark (addr := a)
  salu 2390
  salu 2391
  sjf 2392
  refine RunsTo.next_at (pc := 2393) (by simp [sbpf, hpc]) (i2393 f)
    (exec_load_of_read _ _ _ _ _ _ (value := UInt64.ofNat (byteAt buf (recOff buf i))) rfl ?rd) ?_
  case rd =>
    simp only [sbpf, MemSz.bytes, hmem]
    exact rmark _ (by uint_omega)
  sjf 2394
  sjf 2395
  sja 2396 2415
  salu 2415
  salu 2416
  sja 2417 2390
  exact RunsTo.done ⟨rfl, hfr, by uint_omega, by uint_omega, by uint_omega, by uint_omega,
    by uint_omega, stk, hstk, hmem⟩

theorem iterB_fresh (f : FeatureSet) {M : Memory} {buf : ByteArray}
    (env : Input M buf) {i : Nat} {m : Machine} (st : BState M buf 2390 i m)
    (hk : min (count buf) 128 ≤ i) (hi : i < count buf) (hf : byteAt buf (recOff buf i) = 255) :
    RunsTo (prog f) 26 m (BState M buf 2390 (i + 1)) := by
  obtain ⟨hpc, hfr, hr1, hr2, hr6, hr7, hr10, stk, hstk, hmem⟩ := st
  have hsmall := env.wf.small
  have hnext := recOff_le env.wf (i := i + 1) (by omega)
  have hsucc : recOff buf (i + 1) = recEnd buf (recOff buf i) := rfl
  have hge := recEnd_fresh_ge buf (recOff buf i) hf
  have hend := recEnd_fresh buf (recOff buf i) hf
  have hD : u64At buf (recOff buf i + 80) < 2 ^ 64 := loadLE_lt _ _ 8
  have hC : count buf < 2 ^ 64 := loadLE_lt _ _ 8
  have hmono := recOff_mono buf hk
  have hmark := cleared_load_ge buf (min (count buf) 128) (recOff buf i) 1 hmono
  have hlen := cleared_load_ge buf (min (count buf) 128) (recOff buf i + 80) 8 (by omega)
  have rmark := fun a => env.read (prog f).memCfg stk (n := min (count buf) 128) (by omega)
    (env.mark i hi) (by omega) hmark (addr := a)
  have rlen := fun a => env.read (prog f).memCfg stk (n := min (count buf) 128) (by omega)
    ((env.header i hi hf).sub (o' := recOff buf i + 80) (k' := 8) (by omega) (by omega)
      (by omega)) (by omega) hlen (addr := a)
  salu 2390
  salu 2391
  sjf 2392
  refine RunsTo.next_at (pc := 2393) (by simp [sbpf, hpc]) (i2393 f)
    (exec_load_of_read _ _ _ _ _ _ (value := 255) rfl ?rd) ?_
  case rd =>
    simp only [sbpf, MemSz.bytes, hmem]
    rw [rmark _ (by uint_omega)]
    show some (UInt64.ofNat (byteAt buf (recOff buf i))) = _
    rw [hf]; rfl
  sjt 2394 2397
  sjf 2397
  refine RunsTo.next_at (pc := 2398) (by simp [sbpf]) (i2398 f)
    (exec_load_of_read _ _ _ _ _ _ (value := UInt64.ofNat (u64At buf (recOff buf i + 80))) rfl ?rd2) ?_
  case rd2 =>
    simp only [sbpf, MemSz.bytes, hmem]
    exact rlen _ (by uint_omega)
  salu 2399
  salu 2400
  salu 2401
  sjf 2402
  salu 2403
  salu 2404
  sjf 2405
  sjf 2406
  salu 2407
  salu 2408
  salu 2409
  salu 2410
  salu 2411
  sjf 2412
  salu 2413
  sjf 2414
  salu 2415
  salu 2416
  sja 2417 2390
  exact RunsTo.done ⟨by simp [sbpf], by simp [sbpf, hfr], by uint_omega, by uint_omega,
    by uint_omega, by uint_omega, by uint_omega, stk, hstk, by simp [sbpf, hmem]⟩

theorem loopB (f : FeatureSet) {M : Memory} {buf : ByteArray}
    (env : Input M buf) (j : Nat) : ∀ (i : Nat) (m : Machine),
    min (count buf) 128 ≤ i → i + j = count buf → BState M buf 2390 i m →
    Reaches (prog f) (26 * j) m (BState M buf 2390 (count buf)) := by
  induction j with
  | zero =>
    intro i m _ hi st
    have : i = count buf := by omega
    exact (RunsTo.done (this ▸ st)).reaches (by decide)
  | succ j ih =>
    intro i m hk hi st
    refine Reaches.bind (a := 26) (b := 26 * j) (cut := BState M buf 2390 (i + 1)) ?_
      (fun mid h => ih (i + 1) mid (by omega) (by omega) h) (by omega)
    by_cases hf : byteAt buf (recOff buf i) = 255
    · exact (iterB_fresh f env st hk (by omega) hf).reaches (by decide)
    · exact (iterB_dup f env st hk (by omega) hf).reaches (by decide)

/-! ## Entry prefix and the walk as a whole -/

/-- All accounts parsed (pc 2424): r1 is the offset of the data length, r3
its address, r7 the number of accounts handed to the program. -/
structure Parsed (M : Memory) (buf : ByteArray) (m : Machine) : Prop where
  pc : m.pc = 2424
  frames : m.frames = []
  r1 : (m.getReg 1).toNat = dataOff buf
  r3 : (m.getReg 3).toNat = 0x400000000 + dataOff buf
  r6 : (m.getReg 6).toNat = 0x400000000
  r7 : (m.getReg 7).toNat = min (count buf) 128
  r10 : (m.getReg 10).toNat = 0x200001000
  mem : ∃ stk, stk.size = M.stack.size ∧
    m.mem = onStack (walkMem M buf (min (count buf) 128)) stk

/-- The machine `Program.initState` sets up, as the facts used here. -/
structure Start (M : Memory) (buf : ByteArray) (m : Machine) : Prop where
  pc : m.pc = 2342
  frames : m.frames = []
  r1 : (m.getReg 1).toNat = 0x400000000
  r10 : (m.getReg 10).toNat = 0x200001000
  mem : m.mem = onStack M M.stack

/-- **The account walk.** From the entrypoint, for every well-formed input
with any number of accounts, the program reaches pc 2424 within
`28 n + 20` instructions, without a syscall. -/
theorem walk (f : FeatureSet) {M : Memory} {buf : ByteArray}
    (env : Input M buf) {m : Machine} (st : Start M buf m) :
    Reaches (prog f) (28 * count buf + 20) m (Parsed M buf) := by
  obtain ⟨hpc, hfr, hr1, hr10, hmem⟩ := st
  have hsmall := env.wf.small
  have hfits := env.wf.fits
  have hge := recOff_ge buf (count buf)
  have hC : count buf < 2 ^ 64 := loadLE_lt _ _ 8
  simp only [dataOff] at hfits
  -- 2342, 2343: n
  refine Reaches.bind (a := 2) (b := 28 * count buf + 18) (cut := fun m' => m'.pc = 2344 ∧
      m'.frames = [] ∧ (m'.getReg 2).toNat = count buf ∧ (m'.getReg 6).toNat = 0x400000000 ∧
      (m'.getReg 10).toNat = 0x200001000 ∧ m'.mem = onStack M M.stack)
    (RunsTo.reaches (n := 2) ?_ (by decide)) ?_ (by omega)
  · salu 2342
    refine RunsTo.next_at (pc := 2343) (by simp [sbpf, hpc]) (i2343 f)
      (exec_load_of_read _ _ _ _ _ _ (value := UInt64.ofNat (count buf)) rfl ?rd) ?_
    case rd =>
      simp only [sbpf, MemSz.bytes, hmem]
      exact env.read _ _ (n := 0) (by omega) env.head (by omega) rfl (by uint_omega)
    exact RunsTo.done ⟨by simp [sbpf, hpc], hfr, by uint_omega, by uint_omega, by uint_omega, hmem⟩
  rintro m1 ⟨hpc, hfr, hr2, hr6, hr10, hmem⟩
  by_cases h0 : count buf = 0
  · -- no accounts
    refine RunsTo.reaches (n := 5) ?_ (by omega)
    sjt 2344 2420
    salu 2420
    salu 2421
    salu 2422
    salu 2423
    have hk : min (count buf) 128 = 0 := by omega
    have hd : dataOff buf = 8 := by simp only [dataOff, h0]; rfl
    exact RunsTo.done ⟨by simp [sbpf], hfr, by rw [hd]; uint_omega, by rw [hd]; uint_omega,
      by uint_omega, by rw [hk]; uint_omega, by uint_omega, M.stack, rfl, by rw [hk]; exact hmem⟩
  -- at least one account: up to loop A
  refine Reaches.bind (a := 9) (b := 28 * count buf + 9) (cut := AState M buf 2353 0) ?_ ?_ (by omega)
  · by_cases hlt : count buf < 128
    · refine RunsTo.reaches (n := 8) ?_ (by decide)
      sjf 2344
      salu 2345
      sjt 2346 2348
      salu 2348
      salu 2349
      salu 2350
      salu 2351
      sjf 2352
      have h8 : recOff buf 0 = 8 := rfl
      exact RunsTo.done ⟨by simp [sbpf], hfr, by uint_omega, by uint_omega, by uint_omega,
        by uint_omega, by uint_omega, by uint_omega, by uint_omega, M.stack, rfl, hmem⟩
    · refine RunsTo.reaches (n := 9) ?_ (by decide)
      sjf 2344
      salu 2345
      sjf 2346
      salu 2347
      salu 2348
      salu 2349
      salu 2350
      salu 2351
      sjf 2352
      have h8 : recOff buf 0 = 8 := rfl
      exact RunsTo.done ⟨by simp [sbpf, hpc], hfr, by uint_omega, by uint_omega, by uint_omega,
        by uint_omega, by uint_omega, by uint_omega, by uint_omega, M.stack, rfl, hmem⟩
  intro m2 hA
  obtain ⟨j, hj⟩ : ∃ j, 0 + (j + 1) = min (count buf) 128 := ⟨min (count buf) 128 - 1, by omega⟩
  refine (loopA f env j 0 m2 hj hA).bind (b := 28 * (count buf - min (count buf) 128) + 9) ?_ (by omega)
  rintro m3 ⟨hpc, hfr, hr1, hr2, hr3, hr4, hr6, hr7, hr10, hm⟩
  refine Reaches.bind (a := 1) (b := 28 * (count buf - min (count buf) 128) + 8)
    (cut := BState M buf 2390 (min (count buf) 128)) (RunsTo.reaches (n := 1) ?_ (by decide)) ?_ (by omega)
  · salu 2389
    exact RunsTo.done ⟨by simp [sbpf, hpc], hfr, by uint_omega, by uint_omega, by uint_omega,
      by uint_omega, by uint_omega, hm⟩
  intro m4 hB
  refine (loopB f env (count buf - min (count buf) 128) _ m4 (Nat.le_refl _) (by omega) hB).bind
    (b := 4) ?_ (by omega)
  rintro m5 ⟨hpc, hfr, hr1, hr2, hr6, hr7, hr10, hm⟩
  have hd : dataOff buf = recOff buf (count buf) := rfl
  refine RunsTo.reaches (n := 4) ?_ (by decide)
  salu 2390
  salu 2391
  sjt 2392 2418
  sjt 2418 2424
  exact RunsTo.done ⟨rfl, hfr, by uint_omega, by uint_omega, by uint_omega, by uint_omega,
    by uint_omega, hm⟩

end BytecodeProofs.Zappol01
