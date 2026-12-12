-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Zappos01.Code
import BytecodeProofs.Step

/-!
# ZAPPOS01: the entrypoint's account walk (pc 3920–4001)

The same Pinocchio deserializer as in ZAPPOL01 (`Zappol01/Entry.lean`),
compiled 1578 instructions later with other registers: r4 input, r2 offset,
r1 count, r3 k = min n 128, r0 iterations left, r5 next array slot. The
array starts at the bottom of the entry frame (`r10 - 0x1000`, stack
offset 0).

On top of the ZAPPOL01 invariant the walk tracks the account array: slot
`j` holds the address of the record position `j` stands for (`Resolves`,
which follows duplicate markers). The signer checks read slot 0; the settle
proof reads slots 0 to 5.
-/

namespace BytecodeProofs.Zappos01
open Svm

/-- Account position `j` stands for the full record at offset `r`: its own,
or through duplicate markers that of an earlier position. -/
inductive Resolves (buf : ByteArray) : Nat → Nat → Prop
  | full {j : Nat} (h : byteAt buf (recOff buf j) = 255) : Resolves buf j (recOff buf j)
  | dup {j k r : Nat} (h : byteAt buf (recOff buf j) = k) (lt : k < j) (ne : k ≠ 255)
      (of : Resolves buf k r) : Resolves buf j r

/-- The account array after `i` positions: slot `j` holds the address of the
record that position `j` stands for. -/
def Slot0 (buf : ByteArray) (i : Nat) (stk : ByteArray) : Prop :=
  ∀ j r, j < i → Resolves buf j r → loadLE stk (8 * j) 8 = 0x400000000 + r

theorem Slot0.store {buf stk : ByteArray} {i : Nat} (h : Slot0 buf i stk) {s v k : Nat}
    (hs : 8 * i ≤ s) : Slot0 buf i (storeLE stk s v k) := by
  intro j r hj hr
  rw [loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega)]
  exact h j r hj hr

/-- Loop A at pc `pc` after `i` records. -/
structure AState (M : Memory) (buf : ByteArray) (pc i : Nat) (m : Machine) :
    Prop where
  pc : m.pc = pc
  frames : m.frames = []
  r2 : (m.getReg 2).toNat = recOff buf i
  r1 : (m.getReg 1).toNat = count buf
  r5 : (m.getReg 5).toNat = 0x200001000 - 0x1000 + 8 * i
  r0 : (m.getReg 0).toNat = min (count buf) 128 - i
  r4 : (m.getReg 4).toNat = 0x400000000
  r3 : (m.getReg 3).toNat = min (count buf) 128
  r10 : (m.getReg 10).toNat = 0x200001000
  mem : ∃ stk, stk.size = M.stack.size ∧ Slot0 buf i stk ∧
    m.mem = onStack (walkMem M buf i) stk

theorem version (f : FeatureSet) : (prog f).version = .v3 := prog_version f

theorem gaps (f : FeatureSet) : (prog f).memCfg.stackGaps = false := stackGaps_v3 _ (version f)

/-- One loop-A iteration over a full record (27 instructions). -/
theorem iterA_fresh (f : FeatureSet) {M : Memory} {buf : ByteArray}
    (env : Input M buf) {i : Nat} {m : Machine} (st : AState M buf 3931 i m)
    (hi : i < min (count buf) 128) (hf : byteAt buf (recOff buf i) = 255) :
    RunsTo (prog f) 27 m (AState M buf 3966 (i + 1)) := by
  obtain ⟨hpc, hfr, hr2, hr1, hr5, hr0, hr4, hr3, hr10, stk, hstk, hs0, hmem⟩ := st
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
  -- 3931 mov64 r5, r6 ; 3932 add64 r5, r1
  salu 3931
  salu 3932
  -- 3933 ldxb r0, [r5]: the marker
  refine RunsTo.next_at (pc := 3933) (by simp [sbpf, hpc]) (i3933 f)
    (exec_load_of_read _ _ _ _ _ _ (value := 255) rfl ?rd) ?_
  case rd =>
    simp only [sbpf, MemSz.bytes, hmem]
    rw [rmark _ (by uint_omega)]
    show some (UInt64.ofNat (byteAt buf (recOff buf i))) = _
    rw [hf]; rfl
  sjt 3934 3943
  -- 3943 stb [r5], 0: clear the marker
  refine RunsTo.next_at (pc := 3943) (by simp [sbpf, hpc]) (i3943 f)
    (exec_store_translated _ _ _ _ _ _ (loc := locOf (walkMem M buf i) (recOff buf i)) ?tr) ?_
  case tr =>
    simp only [sbpf, MemSz.bytes, hmem]
    exact win_translate _ stk (env.walk (env.mark i (by omega)) i (by omega)) (by omega) true (by uint_omega)
  sjf 3944
  -- 3945 ldxdw r8, [r5+0x50]: the data length
  refine RunsTo.next_at (pc := 3945) (by simp [sbpf, hpc]) (i3945 f)
    (exec_load_of_read _ _ _ _ _ _ (value := UInt64.ofNat (u64At buf (recOff buf i + 80))) rfl ?rd2) ?_
  case rd2 =>
    simp only [sbpf, MemSz.bytes, hmem, onStack_store_input, hpk]
    exact rlen _ (by uint_omega)
  salu 3946
  salu 3947
  salu 3948
  sjf 3949
  salu 3950
  salu 3951
  sjf 3952
  sjf 3953
  salu 3954
  salu 3955
  salu 3956
  salu 3957
  salu 3958
  sjf 3959
  sjf 3960
  -- 3961 stxdw [r3], r5: the record's address into the array
  refine RunsTo.next_at (pc := 3961) (by simp [sbpf, hpc]) (i3961 f)
    (exec_store_translated _ _ _ _ _ _ (loc := ⟨.stack, 8 * i⟩) ?tr2) ?_
  case tr2 =>
    simp only [sbpf, MemSz.bytes, hmem, onStack_store_input, hpk]
    exact stack_translate _ (gaps f) _ _ _ (by omega) (by omega) (by uint_omega)
  salu 3962
  salu 3963
  salu 3964
  salu 3965
  refine RunsTo.done ⟨by simp [sbpf, hpc], by simp [sbpf, hfr], by uint_omega, by uint_omega,
    by uint_omega, by uint_omega, by uint_omega, by uint_omega, by uint_omega, ?_⟩
  refine ⟨storeLE stk (8 * i) (m.getReg 4 + m.getReg 2).toNat 8, by simp [hstk], ?slot, ?eq⟩
  case eq =>
    simp only [sbpf, hmem, onStack_store_input, stack_store, MemSz.bytes, hpk]
    simp [sbpf]
  case slot =>
    intro j r hj hr
    by_cases h : j = i
    · subst h
      have hv : (m.getReg 4 + m.getReg 2).toNat = 0x400000000 + recOff buf j := by uint_omega
      rw [loadLE_storeLE_self _ _ _ _ (by omega) (by rw [hv]; omega), hv]
      cases hr with
      | full _ => rfl
      | dup h _ ne _ => exact absurd (h.symm.trans hf) ne
    · rw [loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega)]
      exact hs0 j r (by omega) hr

/-- One loop-A iteration over a duplicate marker (15 instructions): copy
`array[marker]` into the next slot. -/
theorem iterA_dup (f : FeatureSet) {M : Memory} {buf : ByteArray}
    (env : Input M buf) {i : Nat} {m : Machine} (st : AState M buf 3931 i m)
    (hi : i < min (count buf) 128) (hf : byteAt buf (recOff buf i) ≠ 255) :
    RunsTo (prog f) 15 m (AState M buf 3966 (i + 1)) := by
  obtain ⟨hpc, hfr, hr2, hr1, hr5, hr0, hr4, hr3, hr10, stk, hstk, hs0, hmem⟩ := st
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
  let src := 8 * byteAt buf (recOff buf i)
  let v := loadLE64 stk src 8
  refine RunsTo.bind (n := 5) (k := 10) (cut := fun m' => m'.pc = 3936 ∧ m'.frames = [] ∧
      (m'.getReg 7).toNat = byteAt buf (recOff buf i) ∧ m'.getReg 2 = m.getReg 2 ∧
      m'.getReg 1 = m.getReg 1 ∧ m'.getReg 5 = m.getReg 5 ∧ m'.getReg 0 = m.getReg 0 ∧
      m'.getReg 4 = m.getReg 4 ∧ m'.getReg 3 = m.getReg 3 ∧ m'.getReg 10 = m.getReg 10 ∧
      m'.mem = m.mem) ?s1 ?s2
  case s1 =>
    salu 3931
    salu 3932
    refine RunsTo.next_at (pc := 3933) (by simp [sbpf, hpc]) (i3933 f)
      (exec_load_of_read _ _ _ _ _ _ (value := UInt64.ofNat (byteAt buf (recOff buf i))) rfl ?rd) ?_
    case rd =>
      simp only [sbpf, MemSz.bytes, hmem]
      exact rmark _ (by uint_omega)
    sjf 3934
    sjf 3935
    exact RunsTo.done ⟨by simp [sbpf, hpc], by simp [sbpf, hfr], by uint_omega, by simp [sbpf],
      by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf],
      by simp [sbpf]⟩
  intro m1 ⟨hpc, hfr1, h7, h2, h1, h5, h0, h4, h3, h10, hm1⟩
  rw [← h2] at hr2; rw [← h1] at hr1; rw [← h5] at hr5; rw [← h0] at hr0; rw [← h4] at hr4
  rw [← h3] at hr3; rw [← h10] at hr10; rw [hmem] at hm1
  refine RunsTo.bind (n := 4) (k := 6) (cut := fun m' => m'.pc = 3940 ∧ m'.frames = [] ∧
      (m'.getReg 6).toNat = 0x200000000 + src ∧ m'.getReg 2 = m1.getReg 2 ∧
      m'.getReg 1 = m1.getReg 1 ∧ m'.getReg 5 = m1.getReg 5 ∧ m'.getReg 0 = m1.getReg 0 ∧
      m'.getReg 4 = m1.getReg 4 ∧ m'.getReg 3 = m1.getReg 3 ∧ m'.getReg 10 = m1.getReg 10 ∧
      m'.mem = m1.mem) ?s3 ?s4
  case s3 =>
    salu 3936
    salu 3937
    salu 3938
    salu 3939
    exact RunsTo.done ⟨by simp [sbpf, hpc], by simp [sbpf, hfr1], by uint_omega, by simp [sbpf],
      by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf],
      by simp [sbpf]⟩
  intro m2 ⟨hpc, hfr2, h6, h2, h1, h5, h0, h4, h3, h10, hm2⟩
  rw [← h2] at hr2; rw [← h1] at hr1; rw [← h5] at hr5; rw [← h0] at hr0; rw [← h4] at hr4
  rw [← h3] at hr3; rw [← h10] at hr10; rw [hm1] at hm2
  refine RunsTo.next_at (pc := 3940) (by simp [sbpf, hpc]) (i3940 f)
    (exec_load_of_read _ _ _ _ _ _ (value := v) rfl ?rd2) ?_
  case rd2 =>
    simp only [sbpf, MemSz.bytes, hm2]
    exact stack_read _ (gaps f) _ _ (s := src) (by omega) (by omega) (by uint_omega)
  refine RunsTo.next_at (pc := 3941) (by simp [sbpf, hpc]) (i3941 f)
    (exec_store_translated _ _ _ _ _ _ (loc := ⟨.stack, 8 * i⟩) ?tr) ?_
  case tr =>
    simp only [sbpf, MemSz.bytes, hm2]
    exact stack_translate _ (gaps f) _ _ _ (by omega) (by omega) (by uint_omega)
  sja 3942 3963
  salu 3963
  salu 3964
  salu 3965
  refine RunsTo.done ⟨by simp [sbpf, hpc], by simp [sbpf, hfr2], by uint_omega, by uint_omega,
    by uint_omega, by uint_omega, by uint_omega, by uint_omega, by uint_omega, ?_⟩
  refine ⟨storeLE stk (8 * i) v.toNat 8, by simp [hstk], ?slot, ?eq⟩
  case eq =>
    simp only [sbpf, hm2, stack_store, MemSz.bytes, hcl]
  case slot =>
    intro j r hj hr
    by_cases h : j = i
    · subst h
      cases hr with
      | full h => exact absurd h hf
      | @dup _ k _ h lt _ of =>
        have e := hs0 k r lt of
        have hv : v.toNat = 0x400000000 + r := by
          show (loadLE64 stk (8 * byteAt buf (recOff buf j)) 8).toNat = _
          rw [h, ← e]; exact loadLE64_toNat _ _ _ (by decide)
        rw [loadLE_storeLE_self _ _ _ _ (by omega) (by have := v.toNat_lt; omega), hv]
    · rw [loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega)]
      exact hs0 j r (by omega) hr


/-! ## Loop A, all iterations -/

/-- From the head of loop A with `j + 1` records left to the first
instruction after the loop. -/
theorem loopA (f : FeatureSet) {M : Memory} {buf : ByteArray}
    (env : Input M buf) (j : Nat) : ∀ (i : Nat) (m : Machine),
    i + (j + 1) = min (count buf) 128 → AState M buf 3931 i m →
    Reaches (prog f) (28 * (j + 1)) m (AState M buf 3967 (min (count buf) 128)) := by
  have hstep : ∀ (i : Nat) (m : Machine), i < min (count buf) 128 → AState M buf 3931 i m →
      Reaches (prog f) 27 m (AState M buf 3966 (i + 1)) := by
    intro i m hi st
    by_cases hf : byteAt buf (recOff buf i) = 255
    · exact (iterA_fresh f env st hi hf).reaches (by decide)
    · exact (iterA_dup f env st hi hf).reaches (by decide)
  induction j with
  | zero =>
    intro i m hi st
    refine (hstep i m (by omega) st).bind (b := 1) ?_ (by omega)
    rintro m1 ⟨hpc, hfr, hr2, hr1, hr5, hr0, hr4, hr3, hr10, hm⟩
    refine RunsTo.reaches (n := 1) ?_ (by decide)
    sjf 3966
    rw [← hi]
    exact RunsTo.done ⟨by simp [sbpf, hpc], hfr, hr2, hr1, hr5, hr0, hr4, hr3, hr10, hm⟩
  | succ j ih =>
    intro i m hi st
    refine (hstep i m (by omega) st).bind (b := 1 + 28 * (j + 1)) ?_ (by omega)
    rintro m1 ⟨hpc, hfr, hr2, hr1, hr5, hr0, hr4, hr3, hr10, hm⟩
    refine Reaches.bind (a := 1) (b := 28 * (j + 1)) (cut := AState M buf 3931 (i + 1))
      (RunsTo.reaches (n := 1) ?_ (by decide)) (fun mid h => ih (i + 1) mid (by omega) h) (by omega)
    sjt 3966 3931
    exact RunsTo.done ⟨rfl, hfr, hr2, hr1, hr5, hr0, hr4, hr3, hr10, hm⟩

/-! ## Loop B -/

/-- Loop B at its head (pc 3968) after `i` positions, `i ≥ 128`. No store
happens here, so memory stays as loop A left it. -/
structure BState (M : Memory) (buf : ByteArray) (pc i : Nat) (m : Machine) :
    Prop where
  pc : m.pc = pc
  frames : m.frames = []
  r2 : (m.getReg 2).toNat = recOff buf i
  r1 : (m.getReg 1).toNat = count buf - i
  r4 : (m.getReg 4).toNat = 0x400000000
  r3 : (m.getReg 3).toNat = min (count buf) 128
  r10 : (m.getReg 10).toNat = 0x200001000
  mem : ∃ stk, stk.size = M.stack.size ∧ Slot0 buf (min (count buf) 128) stk ∧
    m.mem = onStack (walkMem M buf (min (count buf) 128)) stk

theorem iterB_dup (f : FeatureSet) {M : Memory} {buf : ByteArray}
    (env : Input M buf) {i : Nat} {m : Machine} (st : BState M buf 3968 i m)
    (hk : min (count buf) 128 ≤ i) (hi : i < count buf) (hf : byteAt buf (recOff buf i) ≠ 255) :
    RunsTo (prog f) 10 m (BState M buf 3968 (i + 1)) := by
  obtain ⟨hpc, hfr, hr2, hr1, hr4, hr3, hr10, stk, hstk, hs0, hmem⟩ := st
  have hsmall := env.wf.small
  have hnext := recOff_le env.wf (i := i + 1) (by omega)
  have hsucc : recOff buf (i + 1) = recEnd buf (recOff buf i) := rfl
  have hend := recEnd_dup buf (recOff buf i) hf
  have hB : byteAt buf (recOff buf i) < 256 := loadLE_lt _ _ 1
  have hC : count buf < 2 ^ 64 := loadLE_lt _ _ 8
  have hmark := cleared_load_ge buf (min (count buf) 128) (recOff buf i) 1 (recOff_mono buf hk)
  have rmark := fun a => env.read (prog f).memCfg stk (n := min (count buf) 128) (by omega)
    (env.mark i hi) (by omega) hmark (addr := a)
  salu 3968
  salu 3969
  sjf 3970
  refine RunsTo.next_at (pc := 3971) (by simp [sbpf, hpc]) (i3971 f)
    (exec_load_of_read _ _ _ _ _ _ (value := UInt64.ofNat (byteAt buf (recOff buf i))) rfl ?rd) ?_
  case rd =>
    simp only [sbpf, MemSz.bytes, hmem]
    exact rmark _ (by uint_omega)
  sjf 3972
  sjf 3973
  sja 3974 3993
  salu 3993
  salu 3994
  sja 3995 3968
  exact RunsTo.done ⟨rfl, hfr, by uint_omega, by uint_omega, by uint_omega, by uint_omega,
    by uint_omega, stk, hstk, hs0, hmem⟩

theorem iterB_fresh (f : FeatureSet) {M : Memory} {buf : ByteArray}
    (env : Input M buf) {i : Nat} {m : Machine} (st : BState M buf 3968 i m)
    (hk : min (count buf) 128 ≤ i) (hi : i < count buf) (hf : byteAt buf (recOff buf i) = 255) :
    RunsTo (prog f) 26 m (BState M buf 3968 (i + 1)) := by
  obtain ⟨hpc, hfr, hr2, hr1, hr4, hr3, hr10, stk, hstk, hs0, hmem⟩ := st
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
  salu 3968
  salu 3969
  sjf 3970
  refine RunsTo.next_at (pc := 3971) (by simp [sbpf, hpc]) (i3971 f)
    (exec_load_of_read _ _ _ _ _ _ (value := 255) rfl ?rd) ?_
  case rd =>
    simp only [sbpf, MemSz.bytes, hmem]
    rw [rmark _ (by uint_omega)]
    show some (UInt64.ofNat (byteAt buf (recOff buf i))) = _
    rw [hf]; rfl
  sjt 3972 3975
  sjf 3975
  refine RunsTo.next_at (pc := 3976) (by simp [sbpf]) (i3976 f)
    (exec_load_of_read _ _ _ _ _ _ (value := UInt64.ofNat (u64At buf (recOff buf i + 80))) rfl ?rd2) ?_
  case rd2 =>
    simp only [sbpf, MemSz.bytes, hmem]
    exact rlen _ (by uint_omega)
  salu 3977
  salu 3978
  salu 3979
  sjf 3980
  salu 3981
  salu 3982
  sjf 3983
  sjf 3984
  salu 3985
  salu 3986
  salu 3987
  salu 3988
  salu 3989
  sjf 3990
  salu 3991
  sjf 3992
  salu 3993
  salu 3994
  sja 3995 3968
  exact RunsTo.done ⟨by simp [sbpf], by simp [sbpf, hfr], by uint_omega, by uint_omega,
    by uint_omega, by uint_omega, by uint_omega, stk, hstk, hs0, by simp [sbpf, hmem]⟩

theorem loopB (f : FeatureSet) {M : Memory} {buf : ByteArray}
    (env : Input M buf) (j : Nat) : ∀ (i : Nat) (m : Machine),
    min (count buf) 128 ≤ i → i + j = count buf → BState M buf 3968 i m →
    Reaches (prog f) (26 * j) m (BState M buf 3968 (count buf)) := by
  induction j with
  | zero =>
    intro i m _ hi st
    have : i = count buf := by omega
    exact (RunsTo.done (this ▸ st)).reaches (by decide)
  | succ j ih =>
    intro i m hk hi st
    refine Reaches.bind (a := 26) (b := 26 * j) (cut := BState M buf 3968 (i + 1)) ?_
      (fun mid h => ih (i + 1) mid (by omega) (by omega) h) (by omega)
    by_cases hf : byteAt buf (recOff buf i) = 255
    · exact (iterB_fresh f env st hk (by omega) hf).reaches (by decide)
    · exact (iterB_dup f env st hk (by omega) hf).reaches (by decide)

/-! ## Entry prefix and the walk as a whole -/

/-- All accounts parsed (pc 4002): r1 is the offset of the data length, r3
its address, r7 the number of accounts handed to the program. -/
structure Parsed (M : Memory) (buf : ByteArray) (m : Machine) : Prop where
  pc : m.pc = 4002
  frames : m.frames = []
  r2 : (m.getReg 2).toNat = dataOff buf
  r5 : (m.getReg 5).toNat = 0x400000000 + dataOff buf
  r4 : (m.getReg 4).toNat = 0x400000000
  r3 : (m.getReg 3).toNat = min (count buf) 128
  r10 : (m.getReg 10).toNat = 0x200001000
  mem : ∃ stk, stk.size = M.stack.size ∧ Slot0 buf (min (count buf) 128) stk ∧
    m.mem = onStack (walkMem M buf (min (count buf) 128)) stk

/-- The machine `Program.initState` sets up, as the facts used here. -/
structure Start (M : Memory) (buf : ByteArray) (m : Machine) : Prop where
  pc : m.pc = 3920
  frames : m.frames = []
  r1 : (m.getReg 1).toNat = 0x400000000
  r10 : (m.getReg 10).toNat = 0x200001000
  mem : m.mem = onStack M M.stack

/-- **The account walk.** From the entrypoint, for every well-formed input
with any number of accounts, the program reaches pc 4002 within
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
  -- 3920, 3921: n
  refine Reaches.bind (a := 2) (b := 28 * count buf + 18) (cut := fun m' => m'.pc = 3922 ∧
      m'.frames = [] ∧ (m'.getReg 1).toNat = count buf ∧ (m'.getReg 4).toNat = 0x400000000 ∧
      (m'.getReg 10).toNat = 0x200001000 ∧ m'.mem = onStack M M.stack)
    (RunsTo.reaches (n := 2) ?_ (by decide)) ?_ (by omega)
  · salu 3920
    refine RunsTo.next_at (pc := 3921) (by simp [sbpf, hpc]) (i3921 f)
      (exec_load_of_read _ _ _ _ _ _ (value := UInt64.ofNat (count buf)) rfl ?rd) ?_
    case rd =>
      simp only [sbpf, MemSz.bytes, hmem]
      exact env.read _ _ (n := 0) (by omega) env.head (by omega) rfl (by uint_omega)
    exact RunsTo.done ⟨by simp [sbpf, hpc], hfr, by uint_omega, by uint_omega, by uint_omega, hmem⟩
  rintro m1 ⟨hpc, hfr, hr1, hr4, hr10, hmem⟩
  by_cases h0 : count buf = 0
  · -- no accounts
    refine RunsTo.reaches (n := 5) ?_ (by omega)
    sjt 3922 3998
    salu 3998
    salu 3999
    salu 4000
    salu 4001
    have hk : min (count buf) 128 = 0 := by omega
    have hd : dataOff buf = 8 := by simp only [dataOff, h0]; rfl
    exact RunsTo.done ⟨by simp [sbpf], hfr, by rw [hd]; uint_omega, by rw [hd]; uint_omega,
      by uint_omega, by rw [hk]; uint_omega, by uint_omega, M.stack, rfl,
      fun _ _ h => absurd h (by omega), by rw [hk]; exact hmem⟩
  -- at least one account: up to loop A
  refine Reaches.bind (a := 9) (b := 28 * count buf + 9) (cut := AState M buf 3931 0) ?_ ?_ (by omega)
  · by_cases hlt : count buf < 128
    · refine RunsTo.reaches (n := 8) ?_ (by decide)
      sjf 3922
      salu 3923
      sjt 3924 3926
      salu 3926
      salu 3927
      salu 3928
      salu 3929
      sjf 3930
      have h8 : recOff buf 0 = 8 := rfl
      exact RunsTo.done ⟨by simp [sbpf], hfr, by uint_omega, by uint_omega, by uint_omega,
        by uint_omega, by uint_omega, by uint_omega, by uint_omega, M.stack, rfl, fun _ _ h => absurd h (by omega), hmem⟩
    · refine RunsTo.reaches (n := 9) ?_ (by decide)
      sjf 3922
      salu 3923
      sjf 3924
      salu 3925
      salu 3926
      salu 3927
      salu 3928
      salu 3929
      sjf 3930
      have h8 : recOff buf 0 = 8 := rfl
      exact RunsTo.done ⟨by simp [sbpf, hpc], hfr, by uint_omega, by uint_omega, by uint_omega,
        by uint_omega, by uint_omega, by uint_omega, by uint_omega, M.stack, rfl, fun _ _ h => absurd h (by omega), hmem⟩
  intro m2 hA
  obtain ⟨j, hj⟩ : ∃ j, 0 + (j + 1) = min (count buf) 128 := ⟨min (count buf) 128 - 1, by omega⟩
  refine (loopA f env j 0 m2 hj hA).bind (b := 28 * (count buf - min (count buf) 128) + 9) ?_ (by omega)
  rintro m3 ⟨hpc, hfr, hr2, hr1, hr5, hr0, hr4, hr3, hr10, hm⟩
  refine Reaches.bind (a := 1) (b := 28 * (count buf - min (count buf) 128) + 8)
    (cut := BState M buf 3968 (min (count buf) 128)) (RunsTo.reaches (n := 1) ?_ (by decide)) ?_ (by omega)
  · salu 3967
    exact RunsTo.done ⟨by simp [sbpf, hpc], hfr, by uint_omega, by uint_omega, by uint_omega,
      by uint_omega, by uint_omega, hm⟩
  intro m4 hB
  refine (loopB f env (count buf - min (count buf) 128) _ m4 (Nat.le_refl _) (by omega) hB).bind
    (b := 4) ?_ (by omega)
  rintro m5 ⟨hpc, hfr, hr2, hr1, hr4, hr3, hr10, hm⟩
  have hd : dataOff buf = recOff buf (count buf) := rfl
  refine RunsTo.reaches (n := 4) ?_ (by decide)
  salu 3968
  salu 3969
  sjt 3970 3996
  sjt 3996 4002
  exact RunsTo.done ⟨rfl, hfr, by uint_omega, by uint_omega, by uint_omega, by uint_omega,
    by uint_omega, hm⟩

end BytecodeProofs.Zappos01
