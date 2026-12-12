-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Input

/-!
# Symbolic steps

Branch and arithmetic facts about symbolic register values. Every register
fact is kept as an equation on `toNat`, so that branch conditions become
linear arithmetic over `Nat` and `omega` decides them.
-/

namespace BytecodeProofs
open Svm

/-! Generic 64-bit ALU and jump effects. Steps use these instead of
unfolding `exec`, so the kernel checks a lemma instance, not a reduction. -/

theorem exec_add64 {p : Program} {m : Machine} {d : Reg} {src : Operand} :
    exec p m (.alu .w64 .add d src) = .next ((m.setReg d (m.getReg d + src.sx m)).advance) := by
  simp [exec, aluEval, pure, Except.pure]
theorem exec_mov64 {p : Program} {m : Machine} {d : Reg} {src : Operand} :
    exec p m (.alu .w64 .mov d src) = .next ((m.setReg d (src.sx m)).advance) := by
  simp [exec, aluEval, pure, Except.pure]
theorem exec_and64 {p : Program} {m : Machine} {d : Reg} {src : Operand} :
    exec p m (.alu .w64 .and d src) = .next ((m.setReg d (m.getReg d &&& src.sx m)).advance) := by
  simp [exec, aluEval, pure, Except.pure]
theorem exec_lsh64 {p : Program} {m : Machine} {d : Reg} {src : Operand} :
    exec p m (.alu .w64 .lsh d src) =
      .next ((m.setReg d (m.getReg d <<< (src.sx m % 64))).advance) := by
  simp [exec, aluEval, pure, Except.pure]
theorem exec_rsh64 {p : Program} {m : Machine} {d : Reg} {src : Operand} :
    exec p m (.alu .w64 .rsh d src) =
      .next ((m.setReg d (m.getReg d >>> (src.sx m % 64))).advance) := by
  simp [exec, aluEval, pure, Except.pure]
theorem exec_xor64 {p : Program} {m : Machine} {d : Reg} {src : Operand} :
    exec p m (.alu .w64 .xor d src) = .next ((m.setReg d (m.getReg d ^^^ src.sx m)).advance) := by
  simp [exec, aluEval, pure, Except.pure]
/-- `sub` with a register operand (the v2 operand swap applies to immediates only). -/
theorem exec_sub64_reg {p : Program} {m : Machine} {d s : Reg} :
    exec p m (.alu .w64 .sub d (.reg s)) =
      .next ((m.setReg d (m.getReg d - m.getReg s)).advance) := by
  simp [exec, aluEval, pure, Except.pure, Operand.isImm, Operand.sx]
theorem exec_ja {p : Program} {m : Machine} {off : U16} :
    exec p m (.ja off) = .next (m.setPc (jumpTarget m.pc off)) := rfl

theorem exec_jmp_false {p : Program} {m : Machine} {c : Cond} {d : Reg} {src : Operand} {off : U16}
    (h : c.eval (m.getReg d) (src.sx m) = false) :
    exec p m (.jmp .w64 c d src off) = .next m.advance := by
  simp [exec, h]

theorem exec_jmp_true {p : Program} {m : Machine} {c : Cond} {d : Reg} {src : Operand} {off : U16}
    (h : c.eval (m.getReg d) (src.sx m) = true) :
    exec p m (.jmp .w64 c d src off) = .next (m.setPc (jumpTarget m.pc off)) := by
  simp [exec, h]

/-! Taken jumps with a literal target. Leaving `jumpTarget` symbolic puts
`(pc + …) % 2^64` into the machine's pc, and the kernel then compares
`… + 1 + 1` with a literal by unary unfolding (gigabytes, deep recursion). -/

theorem exec_jmp_to {p : Program} {m : Machine} {c : Cond} {d : Reg} {src : Operand} {off : U16}
    {pc t : Nat} (atPc : m.pc = pc) (ht : jumpTarget pc off = t)
    (h : c.eval (m.getReg d) (src.sx m) = true) :
    exec p m (.jmp .w64 c d src off) = .next (m.setPc t) := by
  rw [exec_jmp_true h, atPc, ht]

theorem exec_ja_to {p : Program} {m : Machine} {off : U16} {pc t : Nat} (atPc : m.pc = pc)
    (ht : jumpTarget pc off = t) : exec p m (.ja off) = .next (m.setPc t) := by
  rw [exec_ja, atPc, ht]

/-- `and64 r, -8` rounds down to a multiple of 8. -/
theorem toNat_and_neg8 (x : U64) : (x &&& 0xfffffffffffffff8).toNat = x.toNat / 8 * 8 := by
  have hx := x.toNat_lt
  rw [UInt64.toNat_and]
  generalize x.toNat = a at hx ⊢
  let mask : Nat := 0xfffffffffffffff8
  have high : (a &&& mask) / 8 = a / 8 := calc
    _ = (a / 8) &&& (mask / 8) := Nat.and_div_two_pow (n := 3)
    _ = (a / 8) &&& (2 ^ 61 - 1) := by rw [show mask / 8 = 2 ^ 61 - 1 by decide]
    _ = _ := Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)
  have low : (a &&& mask) % 8 = 0 := calc
    _ = (a % 8) &&& (mask % 8) := Nat.and_mod_two_pow (n := 3)
    _ = 0 := by rw [show mask % 8 = 0 by decide, Nat.and_zero]
  change a &&& mask = _
  omega

/-- The same on `Nat`, as `simp` leaves it after `UInt64.toNat_and`. -/
theorem nat_and_neg8 (a : Nat) :
    a % 18446744073709551616 &&& 18446744073709551608 = a % 18446744073709551616 / 8 * 8 := by
  have := toNat_and_neg8 (UInt64.ofNat a)
  rw [UInt64.toNat_and] at this
  simpa using this

theorem stackGaps_v3 (p : Program) (h : p.version = .v3) : p.memCfg.stackGaps = false := by
  simp [Program.memCfg, Program.stackGaps, h, SbpfVersion.stackFrameGaps]

theorem stackGaps_v3' (p : Program) (h : p.version = .v3) : p.stackGaps = false := by
  simp [Program.stackGaps, h, SbpfVersion.stackFrameGaps]

/-- Turn a goal about 64-bit words into linear arithmetic over their
`toNat` values, then decide it. Register facts in the context must have the
form `(m.getReg r).toNat = e`. -/
macro "uint_omega" : tactic => `(tactic| (
  simp -failIfUnchanged [sbpf, Cond.eval, Cond.evalBy, Operand.sx] <;>
  simp -failIfUnchanged only [beq_iff_eq, bne_iff_ne, ne_eq,
    decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true, Bool.not_eq_false,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.reduceToNat,
    UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_and, toNat_and_neg8, nat_and_neg8,
    Nat.reducePow, Nat.not_lt, Nat.not_le] <;>
  omega))

/-! Step macros. They expect the program as `prog f`, the instruction
lemma for pc `N` as `iN`, and the segment's start pc as `hpc`. -/

open Lean in
/-- Execute the ALU instruction at pc `N`. -/
macro "salu " n:num : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let hpc := mkIdent `hpc
  `(tactic| refine RunsTo.next_at (pc := $n) (by simp [sbpf, $hpc:ident]) ($i _)
      (by first | rw [exec_add64] | rw [exec_mov64] | rw [exec_and64] | rw [exec_lsh64]
                | rw [exec_rsh64] | rw [exec_xor64] | rw [exec_sub64_reg]) ?_)

open Lean in
/-- A conditional jump at pc `N` that is not taken. -/
macro "sjf " n:num : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let hpc := mkIdent `hpc
  `(tactic| refine RunsTo.next_at (pc := $n) (by simp [sbpf, $hpc:ident]) ($i _)
      (exec_jmp_false (by uint_omega)) ?_)

open Lean in
/-- A conditional jump at pc `N` that is taken, to pc `T`. -/
macro "sjt " n:num t:num : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let hpc := mkIdent `hpc
  `(tactic| refine RunsTo.next_at (pc := $n) (by simp [sbpf, $hpc:ident]) ($i _)
      (exec_jmp_to (pc := $n) (t := $t) (by simp [sbpf, $hpc:ident]) (by decide +kernel)
        (by uint_omega)) ?_)

open Lean in
/-- An unconditional jump at pc `N` to pc `T`. -/
macro "sja " n:num t:num : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let hpc := mkIdent `hpc
  `(tactic| refine RunsTo.next_at (pc := $n) (by simp [sbpf, $hpc:ident]) ($i _)
      (exec_ja_to (pc := $n) (t := $t) (by simp [sbpf, $hpc:ident]) (by decide +kernel)) ?_)

open Lean in
/-- A load at pc `N` whose result `v` is given by the read fact `h`
(`∀ a, a.toNat = … → mem.read? cfg a k = some v`). -/
macro "sld " n:num v:term:max h:term:max : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let hpc := mkIdent `hpc
  `(tactic| refine RunsTo.next_at (pc := $n) (by simp [sbpf, $hpc:ident]) ($i _)
      (exec_load_of_read _ _ _ _ _ _ (value := $v) rfl
        (by simp only [sbpf, MemSz.bytes]; exact $h _ (by uint_omega))) ?_)

/-! ## Internal calls and returns -/

/-- A relative call (`call` with `src = 1`, sBPF v3) to pc `t`. -/
theorem exec_call_to {p : Program} {m : Machine} {imm : U32} {pc t : Nat} (hv : p.version = .v3)
    (atPc : m.pc = pc) (ht : (pc : Int) + imm.toInt32.toInt + 1 = (t : Int))
    (hsz : t < p.text.size) (hd : m.frames.length + 1 < maxCallDepth) :
    exec p m (.call 1 imm) = .next (((m.setFrames (Frame.mk (m.getReg 6) (m.getReg 7)
      (m.getReg 8) (m.getReg 9) (m.getReg 10) pc :: m.frames)).setReg 10
        (m.getReg 10 + 4096)).setPc t) := by
  have hb : UInt64.ofNat p.stackBump = 4096 := by
    simp only [Program.stackBump, stackGaps_v3' p hv, hv]; decide
  have h1 : ¬ ((t : Int) < 0 ∨ (t : Int) ≥ (p.text.size : Int)) := by omega
  have h2 : ¬ (m.frames.length + 1 ≥ maxCallDepth) := by omega
  subst atPc
  simp only [exec, hv, SbpfVersion.staticSyscalls, SbpfVersion.geV3, ht, pushFrame, hb]
  simp [h1, h2, pure, Except.pure] <;> omega

/-- `exit` from a called function. -/
theorem exec_ret {p : Program} {m : Machine} {fr : Frame} {rest : List Frame}
    (h : m.frames = fr :: rest) :
    exec p m .exit = .next (((((((m.setReg 6 fr.r6).setReg 7 fr.r7).setReg 8 fr.r8).setReg 9
      fr.r9).setReg 10 fr.r10).setFrames rest).setPc (fr.pc + 1)) := by
  simp only [exec, h]

/-! ## Bounded step counts -/

/-- `m` reaches a state satisfying `post` in at most `N` instructions, none
of them a syscall. -/
def Reaches (p : Program) (N : Nat) (m : Machine) (post : Machine → Prop) : Prop :=
  ∃ t, t ≤ N ∧ RunsTo p t m post

theorem _root_.Svm.RunsTo.reaches {p : Program} {n N : Nat} {m : Machine} {post : Machine → Prop}
    (h : RunsTo p n m post) (le : n ≤ N) : Reaches p N m post := ⟨n, le, h⟩

theorem Reaches.bind {p : Program} {a b N : Nat} {m : Machine} {cut post : Machine → Prop}
    (h : Reaches p a m cut) (next : ∀ mid, cut mid → Reaches p b mid post) (le : a + b ≤ N) :
    Reaches p N m post := by
  obtain ⟨t, ht, mid, path, hc⟩ := h
  obtain ⟨u, hu, last, rest, hp⟩ := next mid hc
  exact ⟨t + u, by omega, last, path.trans rest, hp⟩

/-- Append a returning path. -/
theorem Reaches.exits {p : Program} {a b N : Nat} {m : Machine} {cut post : Machine → Prop}
    (h : Reaches p a m cut)
    (next : ∀ mid, cut mid → ∃ u m', u ≤ b ∧ ExitsIn p u mid m' ∧ post m') (le : a + b ≤ N) :
    ∃ t m', t ≤ N ∧ ExitsIn p t m m' ∧ post m' := by
  obtain ⟨t, ht, mid, path, hc⟩ := h
  obtain ⟨u, m', hu, hx, hp⟩ := next mid hc
  exact ⟨t + u, m', by omega, path.then_exit hx, hp⟩

/-! ## Syscall sites are never reached -/

theorem steps_exits {p : Program} {n : Nat} {m m' : Machine} (hs : Machine.Steps p n m m') :
    ∀ {t : Nat} {e : Machine}, ExitsIn p t m e → ∃ t', ExitsIn p t' m' e := by
  induction hs with
  | refl => intro t e h; exact ⟨t, h⟩
  | next hi he _ ih =>
    intro t e h
    cases h with
    | exit hi' he' => rw [hi] at hi'; cases hi'; rw [he] at he'; cases he'
    | next hi' he' rest => rw [hi] at hi'; cases hi'; rw [he] at he'; cases he'; exact ih rest

/-- If the program exits from `m` without a syscall, no state on the way
has its pc at a syscall instruction (`call` with `src = 0` in v3). -/
theorem never_at_syscall {p : Program} {t : Nat} {m e : Machine} (hx : ExitsIn p t m e)
    (hv : p.version = .v3) {pc : Nat} {key : U32} (hi : p.instrAt pc = some (.call 0 key)) :
    ∀ n m', Machine.Steps p n m m' → m'.pc ≠ pc := by
  intro n m' hs hpc
  obtain ⟨t', hx'⟩ := steps_exits hs hx
  have key' : ∀ mm, exec p m' (.call 0 key) ≠ .next mm ∧ exec p m' (.call 0 key) ≠ .exit mm := by
    intro mm; simp only [exec, hv, SbpfVersion.staticSyscalls, SbpfVersion.geV3]
    by_cases h : p.isSyscall key <;> simp [h]
  cases hx' with
  | exit hi' he' => rw [hpc, hi] at hi'; cases hi'; exact (key' _).2 he'
  | next hi' he' _ => rw [hpc, hi] at hi'; cases hi'; exact (key' _).1 he'

end BytecodeProofs
