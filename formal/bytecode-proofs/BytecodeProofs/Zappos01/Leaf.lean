-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Zappos01.Helpers

/-!
# Compiler floating-point routines, as functions

`Rent::minimum_balance` multiplies by the sysvar's `exemption_threshold`, an
`f64`. sBPF has no float instructions, so the compiler links soft-float
routines: `u64 → f64` (pc 5010), `f64 * f64` (pc 5120) and `f64 → u64`
(pc 5074). They use registers, one slot of their own frame and the 128-bit
multiplication at pc 4251, and have no loops.

`ev` runs such code on ten registers and the slot alone. `leaf_spec` proves
that the machine, started anywhere with any stack and memory, returns what
`ev` returns. The proof needs two facts per instruction, which registers are
surely set and how far the exit is; `table` lists them, `table_ok` has the
kernel check them against the pinned bytes.

This is not a claim that the routines implement IEEE 754: it names their
results, so that they can be evaluated (`Rent.lean`).
-/

namespace BytecodeProofs.Zappos01
open Svm

/-! ## The evaluator -/

/-- Program counter, registers, the frame slot at `r10 - 0x1000`. -/
structure LState where
  pc : Nat
  r : Reg → U64
  w : U64

/-- The instruction at `pc` of the pinned file. -/
def codeAt (pc : Nat) : Option Instr := decode .v3 (RawInstr.ofWord (wordOf elfNat (232 + 376) pc))

def LState.val (s : LState) : Operand → U64
  | .reg r => s.r r
  | .imm i => sx32 i

def LState.set (s : LState) (d : Reg) (x : U64) (pc : Nat) : LState :=
  { s with pc, r := fun r => if r = d then x else s.r r }

/-- The 64-bit ALU operations that cannot fault. -/
def aluVal (op : AluOp) (d x : U64) : U64 :=
  match op with
  | .add => d + x | .sub => d - x | .mul => d * x | .or => d ||| x | .and => d &&& x
  | .lsh => d <<< (x % 64) | .rsh => d >>> (x % 64) | .xor => d ^^^ x | .mov => x
  | .arsh => (d.toInt64 >>> (x % 64).toInt64).toUInt64 | .div => 0 | .mod => 0

/-- One instruction. -/
def lstep (s : LState) : Instr → LState
  | .alu _ op d src => s.set d (aluVal op (s.r d) (s.val src)) (s.pc + 1)
  | .lddw d lo => s.set d (zx32 lo ||| (zx32 (RawInstr.ofWord (wordOf elfNat (232 + 376) (s.pc + 1))).imm <<< 32))
      (s.pc + 2)
  | .ja off => { s with pc := jumpTarget s.pc off }
  | .jmp _ c d src off =>
    { s with pc := if c.eval (s.r d) (s.val src) then jumpTarget s.pc off else s.pc + 1 }
  | .store _ _ _ src => { s with w := s.val src, pc := s.pc + 1 }
  | .load _ d _ _ => s.set d s.w (s.pc + 1)
  | .call _ _ =>
    let x := ((s.r 1).toNat + 2 ^ 64 * (s.r 2).toNat) * ((s.r 3).toNat + 2 ^ 64 * (s.r 4).toNat) % 2 ^ 128
    (s.set 0 (UInt64.ofNat (x % 2 ^ 64)) s.pc).set 1 (UInt64.ofNat (x / 2 ^ 64)) (s.pc + 1)
  | _ => s

/-- Run to the exit; the result is r0. -/
def ev : Nat → LState → U64
  | 0, _ => 0
  | n + 1, s =>
    match codeAt s.pc with
    | some .exit => s.r 0
    | some i => ev n (lstep s i)
    | none => 0

/-- The routine at `pc` applied to r1 and r2. -/
def leaf (pc : Nat) (a b : U64) : U64 :=
  ev 400 ⟨pc, fun r => if r = 1 then a else if r = 2 then b else 0, 0⟩

/-! ## The per-instruction facts -/

/-- For each pc from 5010 on, 24 bits: 12 bits of distance to the exit (0:
not used), then which of r0 to r9 (and, as bit 10, the slot) are set. -/
def table : Nat := 0x7ff0327ff0337ff0347ff0357ff0367ff0377ff0387ff0397ff0327ff0337ff0397ff03a7ff03b0000007ff03c7ff03d0000007ff03e7ff03f7ff0407ff0417ff0427ff0437ff0447ff0457ff0460000007ff0477ff0487ff0497ff04a7ff04b0000007ff04c7ff04d7ff04e7ff04f7ff0507ff0517ff0527ff0537ff0547ff0557ff0567ff0577ff0587ff0597ff05a7ff05b7ff05c7ff05d7ff05e7ff05f7ff0607ff0617ff0623ff0630000003ff0643ff0653ff0663ff0673ff0683ff0693ff06a3ff06a3ff06b3ff06c0000003ff06d3ff06e0000003ff06f3ff0703ff0713ff0723ff0733ff0743ff0753ff0763ff0770000003ff0783ff0793ff07a3ff07b3ff07c0000003ff07d3ff07e3ff07f3ff0803ff0813ff0823ff0833ff0843ff0853ff0863ff0873ff0883ff0893ff08a3ff08b3ff08c3ff08d3ff08e3ff08f3ff0903ff0913ff0923ff0930000003ff0943ff0953ff0963ff0973e70013ef0027ef0027ef0037ef0047ef0057ef0067ff0070000007ff0087ff0097ff00a7ff00b7ff00c7ff00d7ff00e7ff00f7ff0107ff0117ff0127ff0137ef0147ef0157ef0167ef0173ff0020000003ff0033ff0063ff0987ef0027ef0037ef0187ef0197ef01a7e701b3ff0023ff0033ff0040000003ff0053ff0063ff0990000003ff09a3ff0033ff0040000003ff0053ff09b3ff09c3ff09d7e70027e70037e70040000007e70057e701d7c701e7c701f3ff0023ff0030000003ff0043ff09e0000003ff09f3ff0a03df0a10000001df0a27ef0027ef0037ef0047ef0070000007e70087e70097e700a7e700b7e700c7e700d7e700e0000007e700f7e701c7e701d7c701e7c701f7c70207c70217c70227c70237c70247c70257c70267c30277c30287c30297df02a7df02b7df02c7df02d0000005df02e5df02f0000005df0305df0315df0321df0331df0a31df0a41df0a51df0a61df0a71df0a81df0a91df0aa0df0ab0df0ac0df0ad05f0ae05f0af0570b00570b10570b20000000470b30470b40000000470b50470b60070b70060b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700100700200700300000000700400700200700300700400700500700600700700700800000000700900700a00700b00700c00000000700d00700e00000000300f00201000300100200201f00201f00300000001f00401f00501f00601f00701f00801f00901f00a01f00b01f00c01f00d01e00e01e00f01e01001e01101e01201e01301e01400000001e01501e01600000001e01701e01801e01901e01a01e01b01e01c01e01d01e01e01e01f00000001e02001e02101e02201e02300e02400000000e02500e02600e02700e02800e02900e02a00e02b00e02c00e02d00e02e00e02f00e03000e03100e03200e03300e03400e03500e03600a03700a03800203900203a

/-- The set, and the distance to the exit. -/
def infoAt (pc : Nat) : Nat × Nat :=
  let x := table / 2 ^ (24 * (pc - 5010)) % 2 ^ 24
  (x / 2 ^ 12, x % 2 ^ 12)

/-- `pc` is in the table, its set is within `k`, and it is closer to the exit. -/
def goes (pc k rank : Nat) : Bool :=
  let (k', rank') := infoAt pc
  decide (5010 ≤ pc) && decide (pc < 5402) && k' &&& k == k' && decide (0 < rank') && decide (rank' < rank)

def has (k : Nat) (r : Reg) : Bool := k.testBit r.val && decide (r.val < 10)

def usesOk (k : Nat) : Operand → Bool
  | .reg r => has k r
  | .imm _ => true

/-- The instruction `i` at `pc` reads only registers in `k`, writes only r0 to
r9 and the slot, and its successors are in the table. -/
def okFor (pc k rank : Nat) : Instr → Bool
  | .alu w op d src =>
    w == .w64 && op != .div && op != .mod && (op != .sub || !src.isImm) && (op == .mov || has k d) &&
      usesOk k src && decide (d.val < 10) && goes (pc + 1) (k ||| 2 ^ d.val) rank
  | .lddw d _ => decide (d.val < 10) && goes (pc + 2) (k ||| 2 ^ d.val) rank
  | .ja off => goes (jumpTarget pc off) k rank
  | .jmp w _ d src off =>
    w == .w64 && has k d && usesOk k src && goes (jumpTarget pc off) k rank && goes (pc + 1) k rank
  | .store sz d off src =>
    sz == .q && d == 10 && off == 61440 && usesOk k src && goes (pc + 1) (k ||| 2 ^ 10) rank
  | .load sz d b off =>
    sz == .q && b == 10 && off == 61440 && k.testBit 10 && decide (d.val < 10) &&
      goes (pc + 1) (k ||| 2 ^ d.val) rank
  | .call x imm =>
    x == 1 && decide ((pc : Int) + imm.toInt32.toInt + 1 = 4251) && has k 1 && has k 2 && has k 3 &&
      has k 4 && goes (pc + 1) (k &&& 0x7c0 ||| 3) rank
  | .exit => has k 0
  | _ => false

def okAt (pc : Nat) : Bool :=
  (infoAt pc).2 == 0 || (codeAt pc).any (okFor pc (infoAt pc).1 (infoAt pc).2)

theorem table_ok : ((List.range 392).all fun i => okAt (5010 + i)) = true := by decide +kernel

attribute [irreducible] infoAt codeAt goes

/-! ## The machine runs in step with the evaluator -/

section
variable (f : FeatureSet) (invoke : Invoker) {F : Nat} {fr : Frame} {rest : List Frame} {M : Memory}
  {stk : ByteArray} {e : InvokeCtx} {Q : Machine → InvokeCtx → Prop}

/-- Machine and evaluator agree on the registers (and slot) in `k`. -/
structure Sim (k : Nat) (F : Nat) (fr : Frame) (rest : List Frame) (M : Memory) (stk : ByteArray)
    (s : LState) (m : Machine) : Prop where
  pc : m.pc = s.pc
  frames : m.frames = fr :: rest
  r10 : (m.getReg 10).toNat = 0x200000000 + (F + 4096)
  regs : ∀ r, has k r = true → m.getReg r = s.r r
  mem : ∃ stk', m.mem = onStack M stk' ∧ Below F stk stk' ∧
    (k.testBit 10 = true → loadLE stk' F 8 = s.w.toNat)

theorem has_lt {k : Nat} {r : Reg} (h : has k r = true) : r.val < 10 := by
  simp only [has, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2

theorem has_ne10 {k : Nat} {r : Reg} (h : has k r = true) : r ≠ 10 := by
  intro e; subst e; exact absurd (has_lt h) (by decide)

/-- What `goes` gives: the next pc is in the table and needs no more than `k`. -/
theorem goes_out {pc k rank : Nat} (h : goes pc k rank = true) :
    5010 ≤ pc ∧ pc < 5402 ∧ 0 < (infoAt pc).2 ∧ (infoAt pc).2 < rank ∧
      ∀ i, (infoAt pc).1.testBit i = true → k.testBit i = true := by
  unfold goes at h
  generalize infoAt pc = x at h ⊢
  obtain ⟨k', r'⟩ := x
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h4, h5, fun i hi => ?_⟩
  simp only at hi
  rw [← h3, Nat.testBit_and] at hi
  simp only [Bool.and_eq_true] at hi
  exact hi.2

theorem Sim.weaken {k k' : Nat} {s : LState} {m : Machine} (h : Sim k F fr rest M stk s m)
    (w : ∀ i, k'.testBit i = true → k.testBit i = true) : Sim k' F fr rest M stk s m := by
  obtain ⟨stk', h1, h2, h3⟩ := h.mem
  refine ⟨h.pc, h.frames, h.r10, fun r hr => h.regs r ?_, stk', h1, h2, fun hi => h3 (w _ hi)⟩
  simp only [has, Bool.and_eq_true] at hr ⊢
  exact ⟨w _ hr.1, hr.2⟩

theorem Sim.setPc {k : Nat} {s : LState} {m : Machine} (h : Sim k F fr rest M stk s m) (pc : Nat) :
    Sim k F fr rest M stk { s with pc } (m.setPc pc) :=
  ⟨rfl, h.frames, h.r10, h.regs, h.mem⟩

theorem Sim.set {k : Nat} {s : LState} {m : Machine} (h : Sim k F fr rest M stk s m) {d : Reg}
    (hd : d.val < 10) (v : U64) (pc : Nat) :
    Sim (k ||| 2 ^ d.val) F fr rest M stk (s.set d v pc) ((m.setReg d v).setPc pc) := by
  have hd10 : d ≠ 10 := by intro e; subst e; exact absurd hd (by decide)
  obtain ⟨stk', h1, h2, h3⟩ := h.mem
  refine ⟨rfl, h.frames, ?_, ?_, stk', h1, h2, ?_⟩
  · show ((m.setReg d v).getReg 10).toNat = _
    rw [Machine.getReg_setReg_ne m v hd10]; exact h.r10
  · intro r hr
    show (m.setReg d v).getReg r = if r = d then v else s.r r
    by_cases e : r = d
    · subst e; rw [ite_eq_left rfl, Machine.getReg_setReg_same]
    · rw [ite_eq_right e, Machine.getReg_setReg_ne m v (Ne.symm e)]
      refine h.regs r ?_
      simp only [has, Nat.testBit_or, Nat.testBit_two_pow, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hr ⊢
      exact ⟨hr.1.resolve_right (fun x => e (Fin.ext x.symm)), hr.2⟩
  · intro hi
    refine h3 ?_
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hi
    exact hi.resolve_right (by omega)

theorem Sim.val {k : Nat} {s : LState} {m : Machine} (h : Sim k F fr rest M stk s m)
    {o : Operand} (ho : usesOk k o = true) : o.sx m = s.val o := by
  cases o with
  | imm => rfl
  | reg r => exact h.regs r ho

theorem aluEval_val {op : AluOp} {imm : Bool} (h1 : op ≠ .div) (h2 : op ≠ .mod)
    (h3 : op ≠ .sub ∨ imm = false) (d x : U64) :
    aluEval .v3 .w64 op imm d x = .ok (aluVal op d x) := by
  cases op <;> simp_all [aluEval, aluVal, pure, Except.pure]

theorem aluVal_mov (d d' x : U64) : aluVal .mov d x = aluVal .mov d' x := rfl

theorem codeAt_eq (f : FeatureSet) {pc : Nat} (h : pc < 5402) :
    (prog f).instrAt pc = codeAt pc := by
  unfold codeAt; exact prog_instrAt f pc (by omega)

/-- The exit of the routine. -/
theorem Sim.exit {k : Nat} {s : LState} {m : Machine} (h : Sim k F fr rest M stk s m)
    (h0 : has k 0 = true) (hi : codeAt s.pc = some .exit) (hlt : s.pc < 5402)
    (t : ∀ m', Returned F fr rest M stk m' → m'.getReg 0 = s.r 0 → Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  refine Always.ret h.pc ((codeAt_eq f hlt).trans hi) h.frames (t _ ?_ ?_)
  · obtain ⟨stk', h1, h2, -⟩ := h.mem
    exact ⟨rfl, rfl, by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf],
      stk', h1, h2⟩
  · rw [← h.regs 0 h0]; simp [sbpf]

/-- One instruction that is not the exit. -/
theorem Sim.step {k rank : Nat} {s : LState} {m : Machine} {i : Instr}
    (h : Sim k F fr rest M stk s m) (hF : F + 8192 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32)
    (hlt : s.pc < 5402) (ok : okFor s.pc k rank i = true)
    (hi : codeAt s.pc = some i) (hne : i ≠ .exit)
    (t : ∀ k' m', Sim k' F fr rest M stk (lstep s i) m' → goes (lstep s i).pc k' rank = true →
      Runs f invoke m' e Q) : Runs f invoke m e Q := by
  have fetch := (codeAt_eq f hlt).trans hi
  cases i with
  | alu w op d src =>
    unfold okFor at ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq,
      Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, o1⟩, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩ := ok
    have hv : aluVal op (m.getReg d) (src.sx m) = aluVal op (s.r d) (s.val src) := by
      rw [h.val o5]
      rcases o4 with o4 | o4
      · subst o4; rfl
      · rw [h.regs d o4]
    refine Always.next_at h.pc fetch ?_ (t _ _ (h.set o6 _ (s.pc + 1)) o7)
    simp only [exec, prog_version, aluEval_val o1 o2 o3, hv]
    rw [← h.pc]; rfl
  | lddw d lo =>
    unfold okFor at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    refine Always.next_at h.pc fetch ?_ (t _ _ (h.set ok.1 _ (s.pc + 2)) ok.2)
    rw [exec_lddw_at h.pc (prog_text f (s.pc + 1) (by omega)), ← h.pc]; rfl
  | ja off =>
    refine Always.next_at h.pc fetch ?_ (t _ _ (h.setPc _) ok)
    simp only [exec, h.pc]
  | jmp w c d src off =>
    unfold okFor at ok
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨rfl, o1⟩, o2⟩, o3⟩, o4⟩ := ok
    have hv : c.eval (m.getReg d) (src.sx m) = c.eval (s.r d) (s.val src) := by
      rw [h.val o2, h.regs d o1]
    refine Always.branch h.pc fetch rfl (fun y => ?_) (fun n => ?_)
    · rw [hv] at y
      have e : lstep s (.jmp .w64 c d src off) = { s with pc := jumpTarget s.pc off } := by
        simp only [lstep, y, ite_true]
      exact t _ _ (by rw [e]; exact h.setPc _) (by rw [e]; exact o3)
    · rw [hv] at n
      have e : lstep s (.jmp .w64 c d src off) = { s with pc := s.pc + 1 } := by
        simp [lstep, n]
      have hp := h.setPc (s.pc + 1)
      refine t _ _ (by rw [e]; rw [← h.pc] at hp ⊢; exact hp) (by rw [e]; exact o4)
  | store sz d off src =>
    unfold okFor at ok
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, o1⟩, o2⟩ := ok
    obtain ⟨stk', h1, h2, -⟩ := h.mem
    have hsz := h2.1
    have hr10 := h.r10
    refine Always.stack_store (gaps f) (s := F) h.pc fetch h1 (by show F + 8 ≤ _; omega) (by omega)
      (by uint_omega) (t _ _ ⟨by show m.pc + 1 = _; rw [h.pc]; rfl, h.frames, h.r10, ?_, _, rfl,
        h2.store _ _ (Nat.le_refl F), fun _ => ?_⟩ o2)
    · intro r hr
      refine h.regs r ?_
      have := has_lt hr
      simp only [has, Nat.testBit_or, Nat.testBit_two_pow, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hr ⊢
      exact ⟨hr.1.resolve_right (by omega), hr.2⟩
    · rw [h.val o1]
      exact load_store_u64 _ (by omega)
  | load sz d b off =>
    unfold okFor at ok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, o1⟩, o2⟩, o3⟩ := ok
    obtain ⟨stk', h1, h2, h3⟩ := h.mem
    have hsz := h2.1
    have hr10 := h.r10
    refine Always.stack_load' (gaps f) (s := F) h.pc fetch h1 (by show F + 8 ≤ _; omega) (by omega)
      (by uint_omega) (fun v hv => ?_)
    have e : v = s.w := UInt64.toNat_inj.mp (hv.trans (h3 o1))
    subst e
    have hp := h.set o2 s.w (s.pc + 1)
    have ha : (m.setReg d s.w).setPc (s.pc + 1) = (m.setReg d s.w).advance := by rw [← h.pc]; rfl
    exact t _ _ (ha ▸ hp) o3
  | call x imm =>
    unfold okFor at ok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨rfl, o1⟩, a1⟩, a2⟩, a3⟩, a4⟩, o2⟩ := ok
    obtain ⟨stk', h1, h2, h3⟩ := h.mem
    have hsz := h2.1
    have hr10 := h.r10
    refine Always.call (prog_version f) h.pc fetch (t := 4251) o1 (text_size f (by decide)) ?_
    have st := called_of_call (t := 4251) (pc := s.pc) h.frames h1 (F := F + 4096)
      (by rw [hr10]) (by omega)
    refine Always.of_reaches (mul_spec f st (by omega) (by omega)) ?_
    rintro m' ⟨rt, hx⟩
    obtain ⟨stk2, g1, g2⟩ := rt.mem
    have gr : ∀ r : Reg, r ≠ 10 → (((m.setFrames (frameOf m s.pc :: m.frames)).setReg 10
        (m.getReg 10 + 4096)).setPc 4251).getReg r = m.getReg r := fun r hr =>
      Machine.getReg_setReg_ne (m.setFrames (frameOf m s.pc :: m.frames)) _ (Ne.symm hr)
    rw [gr 1 (by decide), gr 2 (by decide), gr 3 (by decide), gr 4 (by decide), h.regs 1 a1, h.regs 2 a2, h.regs 3 a3, h.regs 4 a4] at hx
    have l0 := (m'.getReg 0).toNat_lt
    have l1 := (m'.getReg 1).toNat_lt
    refine t (k &&& 0x7c0 ||| 3) m' ⟨rt.pc, rt.frames, ?_, ?_, stk2, g1,
      h2.trans (g2.mono (by omega)), fun hi => ?_⟩ o2
    · rw [rt.r10]; exact hr10
    · intro r hr
      have hlt := has_lt hr
      simp only [has, Nat.testBit_or, Nat.testBit_and, Bool.and_eq_true, Bool.or_eq_true] at hr
      have keep : ∀ j : Reg, 6 ≤ j.val → j.val < 10 → k.testBit j.val = true → m.getReg j = s.r j :=
        fun j _ h2 h3 => h.regs j (by simp [has, h2, h3])
      have hset : (lstep s (.call 1 imm)).r r = if r = 1 then (lstep s (.call 1 imm)).r 1 else
          if r = 0 then (lstep s (.call 1 imm)).r 0 else s.r r := by
        simp only [lstep, LState.set]
        by_cases e1 : r = 1
        · simp [e1]
        · by_cases e0 : r = 0
          · simp [e0]
          · simp [e0, e1]
      rw [hset]
      obtain ⟨r, h16⟩ := r
      simp only at hlt hr keep
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by
        omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine UInt64.toNat_inj.mp ?_
        show _ = (UInt64.ofNat (_ % 2 ^ 64)).toNat
        rw [← hx, UInt64.toNat_ofNat_of_lt' (Nat.mod_lt _ (by decide)), Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt l0]
        rfl
      · refine UInt64.toNat_inj.mp ?_
        show _ = (UInt64.ofNat (_ / 2 ^ 64)).toNat
        have e : ((m'.getReg 0).toNat + 2 ^ 64 * (m'.getReg 1).toNat) / 2 ^ 64 = (m'.getReg 1).toNat := by
          omega
        rw [← hx, e, UInt64.ofNat_toNat]
        rfl
      · exact absurd hr.1 (by simp [show Nat.testBit 1984 2 = false by decide, show Nat.testBit 3 2 = false by decide])
      · exact absurd hr.1 (by simp [show Nat.testBit 1984 3 = false by decide, show Nat.testBit 3 3 = false by decide])
      · exact absurd hr.1 (by simp [show Nat.testBit 1984 4 = false by decide, show Nat.testBit 3 4 = false by decide])
      · exact absurd hr.1 (by simp [show Nat.testBit 1984 5 = false by decide, show Nat.testBit 3 5 = false by decide])
      · exact rt.r6.trans (keep 6 (by decide) (by decide) (hr.1.resolve_right (by decide)).1)
      · exact rt.r7.trans (keep 7 (by decide) (by decide) (hr.1.resolve_right (by decide)).1)
      · exact rt.r8.trans (keep 8 (by decide) (by decide) (hr.1.resolve_right (by decide)).1)
      · exact rt.r9.trans (keep 9 (by decide) (by decide) (hr.1.resolve_right (by decide)).1)
    · have hk : k.testBit 10 = true := by
        simp only [Nat.testBit_or, Nat.testBit_and, Bool.and_eq_true, Bool.or_eq_true] at hi
        exact (hi.resolve_right (by decide)).1
      rw [g2.2 F 8 (by omega)]; exact h3 hk
  | exit => exact absurd rfl hne
  | _ => exact absurd (show false = true from ok) Bool.false_ne_true

/-- By induction on the distance to the exit. -/
theorem Sim.run (hF : F + 8192 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32) :
    ∀ (n : Nat) (s : LState) (m : Machine), Sim (infoAt s.pc).1 F fr rest M stk s m →
      5010 ≤ s.pc → s.pc < 5402 → 0 < (infoAt s.pc).2 → (infoAt s.pc).2 ≤ n →
      (∀ m', Returned F fr rest M stk m' → m'.getReg 0 = ev n s → Runs f invoke m' e Q) →
      Runs f invoke m e Q := by
  intro n
  induction n with
  | zero => intro s m _ _ _ h1 h2 _; omega
  | succ n ih =>
    intro s m h lo hi pos le t
    have ok : okAt s.pc = true := by
      have := List.all_eq_true.mp table_ok (s.pc - 5010) (List.mem_range.mpr (by omega))
      rwa [show 5010 + (s.pc - 5010) = s.pc by omega] at this
    unfold okAt at ok
    simp only [Bool.or_eq_true, beq_iff_eq] at ok
    replace ok := ok.resolve_left (by omega)
    cases hc : codeAt s.pc with
    | none => rw [hc] at ok; exact absurd ok Bool.false_ne_true
    | some i =>
      rw [hc] at ok
      replace ok : okFor s.pc (infoAt s.pc).1 (infoAt s.pc).2 i = true := ok
      by_cases he : i = .exit
      · subst he
        refine h.exit f invoke ok hc hi fun m' r v => t m' r ?_
        rw [v]; simp only [ev, hc]
      · refine h.step f invoke hF hz hi ok hc he fun k' m' h' g => ?_
        obtain ⟨g1, g2, g3, g4, g5⟩ := goes_out g
        refine ih _ m' (h'.weaken g5) g1 g2 g3 (by omega) fun m'' r v => t m'' r ?_
        rw [v]
        have : ev (n + 1) s = ev n (lstep s i) := by
          rw [ev, hc]
          cases i <;> first | rfl | exact absurd rfl he
        rw [this]

/-- The routine at `pc` returns `leaf pc r1 r2`. -/
theorem leaf_spec {pc : Nat} (start : goes pc 6 401 = true) {m : Machine}
    (st : Called pc F fr rest M stk m) (hF : F + 8192 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32)
    (t : ∀ m', Returned F fr rest M stk m' → m'.getReg 0 = leaf pc (m.getReg 1) (m.getReg 2) →
      Runs f invoke m' e Q) : Runs f invoke m e Q := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := goes_out start
  have s0 : Sim 6 F fr rest M stk
      ⟨pc, fun r => if r = 1 then m.getReg 1 else if r = 2 then m.getReg 2 else 0, 0⟩ m := by
    refine ⟨st.pc, st.frames, st.r10, fun r hr => ?_, stk, st.mem, Below.refl F stk,
      fun h => absurd h (by decide)⟩
    by_cases e1 : r = 1
    · subst e1; rfl
    · by_cases e2 : r = 2
      · subst e2; rfl
      · exfalso; revert r; decide
  exact Sim.run f invoke hF hz 400 _ m (s0.weaken g5) g1 g2 g3 (by simp only; omega) t

/-- The same for a routine that does not read r2. -/
theorem leaf_spec1 {pc : Nat} (start : goes pc 2 401 = true) {m : Machine}
    (st : Called pc F fr rest M stk m) (hF : F + 8192 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32)
    (t : ∀ m', Returned F fr rest M stk m' → m'.getReg 0 = leaf pc (m.getReg 1) 0 →
      Runs f invoke m' e Q) : Runs f invoke m e Q := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := goes_out start
  have s0 : Sim 2 F fr rest M stk
      ⟨pc, fun r => if r = 1 then m.getReg 1 else if r = 2 then 0 else 0, 0⟩ m := by
    refine ⟨st.pc, st.frames, st.r10, fun r hr => ?_, stk, st.mem, Below.refl F stk,
      fun h => absurd h (by decide)⟩
    by_cases e1 : r = 1
    · subst e1; rfl
    · exfalso; revert r; decide
  exact Sim.run f invoke hF hz 400 _ m (s0.weaken g5) g1 g2 g3 (by simp only; omega) t

end

theorem start_5010 : goes 5010 2 401 = true := by decide +kernel
theorem start_5074 : goes 5074 2 401 = true := by decide +kernel
theorem start_5120 : goes 5120 6 401 = true := by decide +kernel

end BytecodeProofs.Zappos01
