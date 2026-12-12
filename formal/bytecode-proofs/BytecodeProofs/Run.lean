-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Data
import BytecodeProofs.Trace

/-!
# Single steps for `Always`

The same steps as in `Step.lean` and `Store.lean`, for goals of the form
`Always p h C m e Q`. Macros: `ralu`, `ralus`, `rjf`, `rjt`, `rja`,
`rlddw`, `rcall`, `rret`. They expect the instruction lemma for pc `N` as
`iN` and the start pc as `hpc`.
-/

namespace BytecodeProofs
open Svm

section
variable {σ : Type} {p : Program} {h : SyscallHandler σ} {C : U32 → Prop} {m : Machine} {e : σ}
  {Q : Machine → σ → Prop} {pc : Nat}

theorem Always.next_at {m₁ : Machine} {i : Instr} (atPc : m.pc = pc) (fetch : p.instrAt pc = some i)
    (step : exec p m i = .next m₁) (tail : Always p h C m₁ e Q) : Always p h C m e Q :=
  Always.next (by rw [atPc]; exact fetch) step tail

/-- An instruction that faults ends the run. -/
theorem Always.fault_at {i : Instr} {x : Fault} (atPc : m.pc = pc) (fetch : p.instrAt pc = some i)
    (step : exec p m i = .fault x) : Always p h C m e Q := by
  rw [← atPc] at fetch
  intro ks o t
  cases t with
  | stop => exact ⟨by simp, by simp⟩
  | exit hi he => rw [fetch] at hi; cases hi; rw [step] at he; cases he
  | next hi he t => rw [fetch] at hi; cases hi; rw [step] at he; cases he
  | tried hi he => rw [fetch] at hi; cases hi; rw [step] at he; cases he
  | sys hi he => rw [fetch] at hi; cases hi; rw [step] at he; cases he

theorem Always.reg {i : Instr} {d : Reg} {w v : U64} (hpc : m.pc = pc) (hi : p.instrAt pc = some i)
    (he : exec p m i = .next ((m.setReg d w).advance)) (hv : w = v)
    (tail : Always p h C ((m.setReg d v).advance) e Q) : Always p h C m e Q :=
  Always.next_at hpc hi he (hv ▸ tail)

theorem Always.lddw {d : Reg} {lo : U32} {hi v : U64} (hpc : m.pc = pc)
    (hi' : p.instrAt pc = some (.lddw d lo)) (hw : p.text[pc + 1]? = some hi)
    (hv : zx32 lo ||| (zx32 (RawInstr.ofWord hi).imm <<< 32) = v)
    (tail : Always p h C ((m.setReg d v).advance 2) e Q) : Always p h C m e Q :=
  Always.next_at hpc hi' (exec_lddw_at hpc hw _ _) (hv ▸ tail)

/-- A load whose result is known from a read fact. -/
theorem Always.load {sz : MemSz} {dst base : Reg} {off : U16} {v : U64} (hpc : m.pc = pc)
    (hi : p.instrAt pc = some (.load sz dst base off))
    (hr : m.mem.read? p.memCfg (m.getReg base + sx16 off) sz.bytes = some v)
    (tail : Always p h C ((m.setReg dst v).advance) e Q) : Always p h C m e Q :=
  Always.next_at hpc hi (exec_load_of_read _ _ _ _ _ _ rfl (value := v) hr) tail

/-- A load from the stack. -/
theorem Always.stack_load (hg : p.memCfg.stackGaps = false) {M : Memory} {stk : ByteArray}
    {sz : MemSz} {dst base : Reg} {off : U16} {s : Nat} {v : U64} (hpc : m.pc = pc)
    (hi : p.instrAt pc = some (.load sz dst base off)) (hm : m.mem = onStack M stk)
    (hs : s + sz.bytes ≤ stk.size) (hz : stk.size ≤ 2 ^ 32)
    (ha : (m.getReg base + sx16 off).toNat = 0x200000000 + s) (hv : loadLE64 stk s sz.bytes = v)
    (tail : Always p h C ((m.setReg dst v).advance) e Q) : Always p h C m e Q := by
  have : 0 < sz.bytes := by cases sz <;> decide
  refine Always.load hpc hi ?_ tail
  rw [hm, ← hv]; exact stack_read _ hg _ _ hs (by omega) ha

/-- A load from account data or headers. -/
theorem Always.data_load {M : Memory} {b stk : ByteArray} {sz : MemSz} {dst base : Reg} {off : U16}
    {o : Nat} {v : U64} (hpc : m.pc = pc) (hi : p.instrAt pc = some (.load sz dst base off))
    (hm : m.mem = onStack M stk) (hw : RWin M b o sz.bytes) (ho : o < 2 ^ 32)
    (ha : (m.getReg base + sx16 off).toNat = 0x400000000 + o)
    (hv : UInt64.ofNat (loadLE b o sz.bytes) = v)
    (tail : Always p h C ((m.setReg dst v).advance) e Q) : Always p h C m e Q := by
  refine Always.load hpc hi ?_ tail
  rw [hm]; exact rwin_read _ stk hw ho ha hv.symm

/-- A store to the stack. -/
theorem Always.stack_store (hg : p.memCfg.stackGaps = false) {M : Memory} {stk : ByteArray}
    {sz : MemSz} {dst : Reg} {off : U16} {src : Operand} {s : Nat} (hpc : m.pc = pc)
    (hi : p.instrAt pc = some (.store sz dst off src)) (hm : m.mem = onStack M stk)
    (hs : s + sz.bytes ≤ stk.size) (hz : stk.size ≤ 2 ^ 32)
    (ha : (m.getReg dst + sx16 off).toNat = 0x200000000 + s)
    (tail : Always p h C
      ((m.setMem (onStack M (storeLE stk s (src.sx m).toNat sz.bytes))).advance) e Q) :
    Always p h C m e Q := by
  have : 0 < sz.bytes := by cases sz <;> decide
  refine Always.next_at hpc hi (exec_store_translated _ _ _ _ _ _ (loc := ⟨.stack, s⟩) ?_) ?_
  · rw [hm]; exact stack_translate _ hg _ _ _ hs (by omega) ha
  · rw [hm]; exact tail

/-- A store to an account. -/
theorem Always.win_store {M : Memory} {b stk : ByteArray} {sz : MemSz} {dst : Reg} {off : U16}
    {src : Operand} {o : Nat} (hpc : m.pc = pc)
    (hi : p.instrAt pc = some (.store sz dst off src)) (hm : m.mem = onStack M stk)
    (hw : Win M b o sz.bytes) (ho : o < 2 ^ 32)
    (ha : (m.getReg dst + sx16 off).toNat = 0x400000000 + o)
    (tail : Always p h C
      ((m.setMem (onStack (put M o (src.sx m).toNat sz.bytes) stk)).advance) e Q) :
    Always p h C m e Q := by
  refine Always.next_at hpc hi (exec_store_translated _ _ _ _ _ _ (loc := locOf M o) ?_) ?_
  · rw [hm]; exact win_translate _ stk hw ho true ha
  · rw [hm, onStack_store_put]; exact tail

/-- `stack_load`, with a name for the value. -/
theorem Always.stack_load' (hg : p.memCfg.stackGaps = false) {M : Memory} {stk : ByteArray}
    {sz : MemSz} {dst base : Reg} {off : U16} {s : Nat} (hpc : m.pc = pc)
    (hi : p.instrAt pc = some (.load sz dst base off)) (hm : m.mem = onStack M stk)
    (hs : s + sz.bytes ≤ stk.size) (hz : stk.size ≤ 2 ^ 32)
    (ha : (m.getReg base + sx16 off).toNat = 0x200000000 + s)
    (tail : ∀ v : U64, v.toNat = loadLE stk s sz.bytes →
      Always p h C ((m.setReg dst v).advance) e Q) : Always p h C m e Q :=
  Always.stack_load hg hpc hi hm hs hz ha rfl
    (tail _ (loadLE64_toNat _ _ _ (by cases sz <;> decide)))

/-- `data_load`, with a name for the value. -/
theorem Always.data_load' {M : Memory} {b stk : ByteArray} {sz : MemSz} {dst base : Reg}
    {off : U16} {o : Nat} (hpc : m.pc = pc) (hi : p.instrAt pc = some (.load sz dst base off))
    (hm : m.mem = onStack M stk) (hw : RWin M b o sz.bytes) (ho : o < 2 ^ 32)
    (ha : (m.getReg base + sx16 off).toNat = 0x400000000 + o)
    (tail : ∀ v : U64, v.toNat = loadLE b o sz.bytes →
      Always p h C ((m.setReg dst v).advance) e Q) : Always p h C m e Q := by
  refine Always.data_load hpc hi hm hw ho ha rfl (tail _ ?_)
  exact loadLE64_toNat b o _ (by cases sz <;> decide)

/-- `stack_store`, with the stored value in any equal form. -/
theorem Always.stack_store' (hg : p.memCfg.stackGaps = false) {M : Memory} {stk : ByteArray}
    {sz : MemSz} {dst : Reg} {off : U16} {src : Operand} {s : Nat} {v : U64} (hpc : m.pc = pc)
    (hi : p.instrAt pc = some (.store sz dst off src)) (hm : m.mem = onStack M stk)
    (hs : s + sz.bytes ≤ stk.size) (hz : stk.size ≤ 2 ^ 32)
    (ha : (m.getReg dst + sx16 off).toNat = 0x200000000 + s) (hv : src.sx m = v)
    (tail : Always p h C
      ((m.setMem (onStack M (storeLE stk s v.toNat sz.bytes))).advance) e Q) :
    Always p h C m e Q :=
  Always.stack_store hg hpc hi hm hs hz ha (hv ▸ tail)

/-- A conditional jump, both ways. -/
theorem Always.branch {c : Cond} {d : Reg} {src : Operand} {off : U16} {t : Nat} (hpc : m.pc = pc)
    (hi : p.instrAt pc = some (.jmp .w64 c d src off)) (ht : jumpTarget pc off = t)
    (yes : c.eval (m.getReg d) (src.sx m) = true → Always p h C (m.setPc t) e Q)
    (no : c.eval (m.getReg d) (src.sx m) = false → Always p h C m.advance e Q) :
    Always p h C m e Q := by
  cases hc : c.eval (m.getReg d) (src.sx m) with
  | true => exact Always.next_at hpc hi (exec_jmp_to hpc ht hc) (yes hc)
  | false => exact Always.next_at hpc hi (exec_jmp_false hc) (no hc)

/-- The frame a call at `pc` pushes. -/
def frameOf (m : Machine) (pc : Nat) : Frame :=
  ⟨m.getReg 6, m.getReg 7, m.getReg 8, m.getReg 9, m.getReg 10, pc⟩

/-- An internal call. If the call depth is exhausted the VM stops. -/
theorem Always.call {imm : U32} {t : Nat} (hv : p.version = .v3) (hpc : m.pc = pc)
    (hi : p.instrAt pc = some (.call 1 imm)) (ht : (pc : Int) + imm.toInt32.toInt + 1 = (t : Int))
    (hsz : t < p.text.size)
    (tail : Always p h C (((m.setFrames (frameOf m pc :: m.frames)).setReg 10
      (m.getReg 10 + 4096)).setPc t) e Q) : Always p h C m e Q := by
  by_cases hd : m.frames.length + 1 < maxCallDepth
  · exact Always.next_at hpc hi (exec_call_to hv hpc ht hsz hd) tail
  · have h1 : ¬ ((t : Int) < 0 ∨ (t : Int) ≥ (p.text.size : Int)) := by omega
    obtain ⟨x, hx⟩ : ∃ x, exec p m (.call 1 imm) = .fault x := by
      subst hpc
      simp only [exec, hv, SbpfVersion.staticSyscalls, SbpfVersion.geV3, ht, pushFrame]
      rw [ite_eq_right h1, ite_eq_left (show m.frames.length + 1 ≥ maxCallDepth by omega)]
      exact ⟨_, rfl⟩
    exact Always.fault_at hpc hi hx

theorem Always.ret {fr : Frame} {rest : List Frame} (hpc : m.pc = pc)
    (hi : p.instrAt pc = some .exit) (hf : m.frames = fr :: rest)
    (tail : Always p h C (((((((m.setReg 6 fr.r6).setReg 7 fr.r7).setReg 8 fr.r8).setReg 9
      fr.r9).setReg 10 fr.r10).setFrames rest).setPc (fr.pc + 1)) e Q) : Always p h C m e Q :=
  Always.next_at hpc hi (exec_ret hf) tail

end

theorem exec_arsh64 {p : Program} {m : Machine} {d : Reg} {src : Operand} :
    exec p m (.alu .w64 .arsh d src) =
      .next ((m.setReg d ((m.getReg d).toInt64 >>> (src.sx m % 64).toInt64).toUInt64).advance) := by
  simp [exec, aluEval, pure, Except.pure]

/-- Sign-extending the low half keeps the low half. -/
theorem sext_lsh (w : U64) :
    ((w <<< 32).toInt64 >>> (32 : U64).toInt64).toUInt64 <<< 32 = w <<< 32 := by
  apply UInt64.toBitVec_inj.mp
  have e : ((w <<< 32).toInt64 >>> (32 : U64).toInt64).toUInt64.toBitVec =
      (w.toBitVec <<< 32).sshiftRight 32 := by
    show (((w <<< 32).toInt64 >>> (32 : U64).toInt64)).toBitVec = _
    rw [Int64.toBitVec_shiftRight]
    rfl
  rw [UInt64.toBitVec_shiftLeft, e, UInt64.toBitVec_shiftLeft]
  show ((w.toBitVec <<< 32).sshiftRight 32) <<< 32 = w.toBitVec <<< 32
  ext i hi
  simp [BitVec.getElem_sshiftRight]
  by_cases h : i < 32
  · simp [h]
  · rw [dite_eq_left_of_eq_true (by simp; omega)]; simp [h]

theorem load_store_u64 {b : ByteArray} {s : Nat} (v : U64) (h : s + 8 ≤ b.size) :
    loadLE (storeLE b s v.toNat 8) s 8 = v.toNat :=
  loadLE_storeLE_self _ _ _ _ h (by have := v.toNat_lt; omega)

/-- Read through a chain of stores to other places. -/
macro "past_stores" : tactic => `(tactic|
  simp (disch := (first | omega | (simp only [storeLE_size]; omega))) only
    [loadLE_storeLE_disjoint, load_store_u64])

@[inherit_doc tacticPast_stores]
macro "past_stores " "at " h:ident : tactic => `(tactic|
  simp (disch := (first | omega | (simp only [storeLE_size]; omega))) only
    [loadLE_storeLE_disjoint, load_store_u64] at $h:ident)

/-! The memory macros expect `M`, `hmem : m.mem = onStack M _` for the last
named state, and `f`. -/

open Lean in
/-- `rsl N s v h`: load from stack offset `s` at pc `N`; `h : v.toNat = …`. -/
macro "rsl " n:num s:term:max v:ident h:ident : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let hpc := mkIdent `hpc
  let hmem := mkIdent `hmem
  let M := mkIdent `M
  let f := mkIdent `f
  let gaps := mkIdent `gaps
  `(tactic| (
    refine Always.stack_load' ($gaps $f) (M := $M) (s := $s) (pc := $n) (by simp [sbpf, $hpc:ident])
      ($i _) (by first | exact $hmem | rfl) (by simp -failIfUnchanged only [MemSz.bytes, storeLE_size]; omega)
      (by simp -failIfUnchanged only [storeLE_size]; omega) (by uint_omega) ?_
    intro $v:ident $h:ident
    simp -failIfUnchanged only [MemSz.bytes] at $h:ident))

open Lean in
/-- `rss N s`: store to stack offset `s` at pc `N`. -/
macro "rss " n:num s:term:max : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let hpc := mkIdent `hpc
  let hmem := mkIdent `hmem
  let M := mkIdent `M
  let f := mkIdent `f
  let gaps := mkIdent `gaps
  `(tactic| (
    refine Always.stack_store' ($gaps $f) (M := $M) (s := $s) (pc := $n) (by simp [sbpf, $hpc:ident])
      ($i _) (by first | exact $hmem | rfl) (by simp -failIfUnchanged only [MemSz.bytes, storeLE_size]; omega)
      (by simp -failIfUnchanged only [storeLE_size]; omega) (by uint_omega)
      (by simp only [sbpf, Operand.sx, ne_eq, Fin.reduceEq, not_false_eq_true]; rfl) ?_
    simp -failIfUnchanged only [MemSz.bytes]))

open Lean in
/-- `rdl N o w v h`: load from image offset `o` (window `w`) at pc `N`. -/
macro "rdl " n:num o:term:max w:term:max v:ident h:ident : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let hpc := mkIdent `hpc
  let hmem := mkIdent `hmem
  let M := mkIdent `M
  `(tactic| (
    refine Always.data_load' (M := $M) (o := $o) (pc := $n) (by simp [sbpf, $hpc:ident])
      ($i _) (by first | exact $hmem | rfl) $w (by omega) (by uint_omega) ?_
    intro $v:ident $h:ident
    simp -failIfUnchanged only [MemSz.bytes] at $h:ident))

open Lean in
/-- `rws N o w`: store to image offset `o` (writable window `w`) at pc `N`. -/
macro "rws " n:num o:term:max w:term:max : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let hpc := mkIdent `hpc
  let hmem := mkIdent `hmem
  let M := mkIdent `M
  `(tactic| (
    refine Always.win_store (M := $M) (o := $o) (pc := $n) (by simp [sbpf, $hpc:ident])
      ($i _) (by first | exact $hmem | rfl) $w (by omega) (by uint_omega) ?_
    simp -failIfUnchanged only [MemSz.bytes]))

open Lean in
/-- Execute the 64-bit ALU instruction at pc `N`. -/
macro "ralu " n:num : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let hpc := mkIdent `hpc
  `(tactic| refine Always.reg (pc := $n) (by simp [sbpf, $hpc:ident]) ($i _)
      (by alu_effect) (by simp only [sbpf, Operand.sx, ne_eq, Fin.reduceEq, not_false_eq_true]; rfl) ?_)

/-- Execute a run of ALU instructions. -/
syntax "ralus " num+ : tactic
macro_rules
  | `(tactic| ralus $ns:num*) => do
    let steps ← ns.mapM fun n => `(tactic| ralu $n)
    `(tactic| ($[$steps:tactic]*))

open Lean in
/-- The conditional jump at pc `N`, not taken. -/
macro "rjf " n:num : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let hpc := mkIdent `hpc
  `(tactic| refine Always.next_at (pc := $n) (by simp [sbpf, $hpc:ident]) ($i _)
      (exec_jmp_false (by uint_omega)) ?_)

open Lean in
/-- The conditional jump at pc `N`, taken to `T`. -/
macro "rjt " n:num t:num : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let hpc := mkIdent `hpc
  `(tactic| refine Always.next_at (pc := $n) (by simp [sbpf, $hpc:ident]) ($i _)
      (exec_jmp_to (pc := $n) (t := $t) (by simp [sbpf, $hpc:ident]) (by decide +kernel)
        (by uint_omega)) ?_)

open Lean in
/-- The unconditional jump at pc `N` to `T`. -/
macro "rja " n:num t:num : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let hpc := mkIdent `hpc
  `(tactic| refine Always.next_at (pc := $n) (by simp [sbpf, $hpc:ident]) ($i _)
      (exec_ja_to (pc := $n) (t := $t) (by simp [sbpf, $hpc:ident]) (by decide +kernel)) ?_)

open Lean in
/-- The two-slot immediate load of `v` at pc `N` (`K = N + 1`). -/
macro "rlddw " n:num k:num v:num : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let w := mkIdent (Name.mkSimple s!"w{k.getNat}")
  let hpc := mkIdent `hpc
  `(tactic| refine Always.lddw (v := $v) (pc := $n) (by simp [sbpf, $hpc:ident]) ($i _) ($w _)
      (by decide +kernel) ?_)

end BytecodeProofs
