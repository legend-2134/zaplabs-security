-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Step

/-!
# Stores to account records and to the stack

`put M o v k` is `M` with `k` bytes written at image offset `o`.
`Win.put` says the windows of the input survive it, over the image with the
same bytes written. Stack stores are tracked as `onStack M stk`.
-/

namespace BytecodeProofs
open Svm

/-! ## Account stores -/

/-- `M` with the low `k` bytes of `v` written at image offset `o`. -/
def put (M : Memory) (o v k : Nat) : Memory :=
  M.setBytes (locOf M o).region (storeLE (M.bytes (locOf M o).region) (locOf M o).off v k)

theorem onStack_store_put (M : Memory) (stk : ByteArray) (o k : Nat) (v : U64) :
    (onStack M stk).store (locOf M o) k v = onStack (put M o v.toNat k) stk := rfl

theorem put_inputIdx (M : Memory) (p v k j : Nat) : (put M p v k).inputIdx j = M.inputIdx j := by
  simp only [put, locOf, Memory.setBytes, Memory.inputIdx]
  rw [findIdx?_modify]
  · simp
  · intro x; rfl

theorem get!_storeLE {a b : ByteArray} {i j : Nat} (v k x y : Nat) (hx : x + k ≤ a.size)
    (hy : y + k ≤ b.size) (hi : x ≤ i) (hk : i < x + k) (e : i - x = j - y) (hj : y ≤ j) :
    (storeLE a x v k).get! i = (storeLE b y v k).get! j := by
  induction k generalizing a b x y v with
  | zero => omega
  | succ k ih =>
    have sa : ∀ w, (a.set! x w).size = a.size := by simp
    have sb : ∀ w, (b.set! y w).size = b.size := by simp
    simp only [storeLE]
    by_cases h : i = x
    · have h' : j = y := by omega
      subst h h'
      rw [getByte_storeLE_outside _ _ _ _ _ (by omega), getByte_storeLE_outside _ _ _ _ _ (by omega),
        get!_set! _ _ _ _ (by omega), get!_set! _ _ _ _ (by omega)]
      simp
    · exact ih _ _ _ (by rw [sa]; omega) (by rw [sb]; omega) (by omega) (by omega) (by omega)
        (by omega)

/-- Windows survive a store made through a window. -/
theorem Win.put {M : Memory} {b : ByteArray} {o k p w : Nat} (h : Win M b o k) (hp : Win M b p w)
    (pos : 0 < w) (hb : p + w ≤ b.size) (v : Nat) :
    Win (BytecodeProofs.put M p v w) (storeLE b p v w) o k := by
  obtain ⟨reg, slot, wr, va, fit, bytes⟩ := h
  obtain ⟨rp, sp, _, vp, fp, bp⟩ := hp
  have hin : (BytecodeProofs.put M p v w).input = M.input.modify (M.inputIdx p)
      (fun x => { x with data := storeLE rp.data (p - rp.vaddrOffset) v w }) := by
    simp only [BytecodeProofs.put, locOf, Memory.setBytes, Memory.bytes, sp,
      Option.map_some, Option.getD_some]
  by_cases same : M.inputIdx p = M.inputIdx o
  · have : rp = reg := by rw [same, slot] at sp; exact (Option.some.inj sp).symm
    subst this
    refine ⟨{ rp with data := storeLE rp.data (p - rp.vaddrOffset) v w }, ?_, wr, va, ?_, ?_⟩
    · rw [put_inputIdx, hin, Array.getElem?_modify, same, ite_eq_left rfl, slot]; rfl
    · simp only [storeLE_size]; exact fit
    · intro j h1 h2
      refine ⟨by simp only [put_inputIdx]; exact (bytes j h1 h2).1, ?_⟩
      have va' : rp.vaddrOffset ≤ o := va
      by_cases hj : p ≤ j ∧ j < p + w
      · exact get!_storeLE _ _ _ _ (by omega) hb (by show _ ≤ j - rp.vaddrOffset; omega)
          (by show j - rp.vaddrOffset < _; omega)
          (by show j - rp.vaddrOffset - _ = _; omega) hj.1
      · show (storeLE rp.data (p - rp.vaddrOffset) v w).get! (j - rp.vaddrOffset) = _
        rw [getByte_storeLE_outside _ _ _ _ _ (by omega),
          getByte_storeLE_outside _ _ _ _ _ (by omega)]
        exact (bytes j h1 h2).2
  · refine ⟨reg, ?_, wr, va, fit, ?_⟩
    · rw [put_inputIdx, hin, Array.getElem?_modify, ite_eq_right same]; exact slot
    · intro j h1 h2
      refine ⟨by simp only [put_inputIdx]; exact (bytes j h1 h2).1, ?_⟩
      have hj : ¬ (p ≤ j ∧ j < p + w) := fun ⟨a, c⟩ =>
        same ((bp j a c).1.symm.trans (bytes j h1 h2).1)
      rw [getByte_storeLE_outside _ _ _ _ _ (by omega)]; exact (bytes j h1 h2).2

/-- Writing a byte back unchanged does nothing. -/
theorem storeLE_byte_same (b : ByteArray) (o : Nat) (h : o < b.size) :
    storeLE b o (loadLE b o 1) 1 = b := by
  apply bytes_eq_of_loadLE (by simp)
  intro i hi
  by_cases e : i = o
  · subst e; rw [loadLE_storeLE _ _ _ _ (by omega), Nat.mod_eq_of_lt (loadLE_lt _ _ 1)]
  · rw [loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega)]

theorem put_byte_same {M : Memory} {b : ByteArray} {o : Nat} (h : Win M b o 1) :
    put M o (loadLE b o 1) 1 = M := by
  obtain ⟨reg, slot, _, va, fit, bytes⟩ := h
  have e : loadLE b o 1 = loadLE reg.data (o - reg.vaddrOffset) 1 := by
    simp only [loadLE]; rw [(bytes o (by omega) (by omega)).2]
  simp only [put, locOf, Memory.setBytes, Memory.bytes, slot, Option.map_some, Option.getD_some, e]
  rw [storeLE_byte_same _ _ (by omega)]
  have : M.input.modify (M.inputIdx o) (fun x => { x with data := reg.data }) = M.input := by
    apply Array.ext (by simp)
    intro i h1 h2
    rw [Array.getElem_modify]
    split
    · rename_i hi
      subst hi
      rw [Array.getElem?_eq_getElem h2] at slot
      rw [Option.some.inj slot]
    · rfl
  rw [this]

/-! ## Stack loads and stores as steps -/

/-- Same size, same bytes below `F`. -/
def Below (F : Nat) (stk stk' : ByteArray) : Prop :=
  stk'.size = stk.size ∧ ∀ s k, s + k ≤ F → loadLE stk' s k = loadLE stk s k

theorem Below.refl (F : Nat) (s : ByteArray) : Below F s s := ⟨rfl, fun _ _ _ => rfl⟩

theorem Below.trans {F : Nat} {a b c : ByteArray} (h : Below F a b) (g : Below F b c) :
    Below F a c := ⟨g.1.trans h.1, fun s k hk => (g.2 s k hk).trans (h.2 s k hk)⟩

theorem Below.mono {F G : Nat} {a b : ByteArray} (h : Below G a b) (le : F ≤ G) : Below F a b :=
  ⟨h.1, fun s k hk => h.2 s k (by omega)⟩

theorem Below.store {F : Nat} {a b : ByteArray} (h : Below F a b) {s : Nat} (v k : Nat)
    (hs : F ≤ s) : Below F a (storeLE b s v k) :=
  ⟨by simp [h.1], fun r j hr => by
    rw [loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega)]; exact h.2 r j hr⟩

/-- A stack slot read as a register value. -/
def slot (stk : ByteArray) (s : Nat) : U64 := loadLE64 stk s 8

theorem slot_toNat (stk : ByteArray) (s : Nat) : (slot stk s).toNat = loadLE stk s 8 :=
  loadLE64_toNat stk s 8 (by decide)

theorem slot_store_same (stk : ByteArray) (s : Nat) (v : U64) (h : s + 8 ≤ stk.size) :
    slot (storeLE stk s v.toNat 8) s = v := by
  apply UInt64.toNat_inj.mp
  rw [slot_toNat, loadLE_storeLE_self _ _ _ _ h (by have := v.toNat_lt; omega)]

theorem slot_store_ne (stk : ByteArray) (s r v : Nat) (h : r + 8 ≤ s ∨ s + 8 ≤ r) :
    slot (storeLE stk s v 8) r = slot stk r := by
  simp only [slot, loadLE64_eq_ofNat, loadLE_storeLE_disjoint _ _ _ _ _ _ h]

theorem Below.slot {F : Nat} {a b : ByteArray} (h : Below F a b) {s : Nat} (hs : s + 8 ≤ F) :
    BytecodeProofs.slot b s = BytecodeProofs.slot a s := by
  simp only [BytecodeProofs.slot, loadLE64_eq_ofNat, h.2 s 8 hs]

theorem Reaches.done {p : Program} {N : Nat} {m : Machine} {post : Machine → Prop} (h : post m) :
    Reaches p N m post := ⟨0, Nat.zero_le _, .done h⟩

theorem Reaches.next_at {p : Program} {N pc : Nat} {m m₁ : Machine} {i : Instr}
    {post : Machine → Prop} (atPc : m.pc = pc) (fetch : p.instrAt pc = some i)
    (step : exec p m i = .next m₁) (tail : Reaches p N m₁ post) : Reaches p (N + 1) m post := by
  obtain ⟨t, ht, h⟩ := tail
  exact ⟨t + 1, by omega, .next_at atPc fetch step h⟩

theorem step_stack_store {p : Program} (hg : p.memCfg.stackGaps = false) {N pc : Nat} {m : Machine}
    {M : Memory} {stk : ByteArray} {dst : Reg} {off : U16} {src : Operand} {s : Nat}
    {post : Machine → Prop} (hpc : m.pc = pc)
    (hi : p.instrAt pc = some (.store .q dst off src)) (hm : m.mem = onStack M stk)
    (hs : s + 8 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32)
    (ha : (m.getReg dst + sx16 off).toNat = 0x200000000 + s)
    (next : Reaches p N ((m.setMem (onStack M (storeLE stk s (src.sx m).toNat 8))).advance) post) :
    Reaches p (N + 1) m post := by
  refine Reaches.next_at hpc hi (exec_store_translated _ _ _ _ _ _ (loc := ⟨.stack, s⟩) ?_) ?_
  · rw [hm]; exact stack_translate _ hg _ _ _ hs (by omega) ha
  · rw [hm]; exact next

theorem step_stack_load {p : Program} (hg : p.memCfg.stackGaps = false) {N pc : Nat} {m : Machine}
    {M : Memory} {stk : ByteArray} {dst base : Reg} {off : U16} {s : Nat} {v : U64}
    {post : Machine → Prop} (hpc : m.pc = pc)
    (hi : p.instrAt pc = some (.load .q dst base off)) (hm : m.mem = onStack M stk)
    (hs : s + 8 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32)
    (ha : (m.getReg base + sx16 off).toNat = 0x200000000 + s) (hv : slot stk s = v)
    (next : Reaches p N ((m.setReg dst v).advance) post) : Reaches p (N + 1) m post := by
  refine Reaches.next_at hpc hi (exec_load_of_read _ _ _ _ _ _ rfl (value := v) ?_) next
  rw [hm, ← hv]; exact stack_read _ hg _ _ hs (by omega) ha

/-! ## Account loads and stores as steps -/

theorem step_win_load {p : Program} {N pc : Nat} {m : Machine} {M : Memory} {b stk : ByteArray}
    {sz : MemSz} {dst base : Reg} {off : U16} {o : Nat} {post : Machine → Prop} (hpc : m.pc = pc)
    (hi : p.instrAt pc = some (.load sz dst base off)) (hm : m.mem = onStack M stk)
    (hw : Win M b o sz.bytes) (ho : o < 2 ^ 32)
    (ha : (m.getReg base + sx16 off).toNat = 0x400000000 + o)
    (next : Reaches p N ((m.setReg dst (UInt64.ofNat (loadLE b o sz.bytes))).advance) post) :
    Reaches p (N + 1) m post := by
  refine Reaches.next_at hpc hi (exec_load_of_read _ _ _ _ _ _ rfl ?_) next
  rw [hm]; exact win_read _ stk hw ho ha rfl

theorem step_win_store {p : Program} {N pc : Nat} {m : Machine} {M : Memory} {b stk : ByteArray}
    {sz : MemSz} {dst : Reg} {off : U16} {src : Operand} {o : Nat} {post : Machine → Prop}
    (hpc : m.pc = pc) (hi : p.instrAt pc = some (.store sz dst off src))
    (hm : m.mem = onStack M stk) (hw : Win M b o sz.bytes) (ho : o < 2 ^ 32)
    (ha : (m.getReg dst + sx16 off).toNat = 0x400000000 + o)
    (next : Reaches p N
      ((m.setMem (onStack (put M o (src.sx m).toNat sz.bytes) stk)).advance) post) :
    Reaches p (N + 1) m post := by
  refine Reaches.next_at hpc hi (exec_store_translated _ _ _ _ _ _ (loc := locOf M o) ?_) ?_
  · rw [hm]; exact win_translate _ stk hw ho true ha
  · rw [hm, onStack_store_put]; exact next

/-! ## More 64-bit ALU effects -/

theorem exec_or64 {p : Program} {m : Machine} {d : Reg} {src : Operand} :
    exec p m (.alu .w64 .or d src) = .next ((m.setReg d (m.getReg d ||| src.sx m)).advance) := by
  simp [exec, aluEval, pure, Except.pure]
theorem exec_mul64 {p : Program} {m : Machine} {d : Reg} {src : Operand} :
    exec p m (.alu .w64 .mul d src) = .next ((m.setReg d (m.getReg d * src.sx m)).advance) := by
  simp [exec, aluEval, pure, Except.pure]
theorem exec_div64 {p : Program} {m : Machine} {d : Reg} {src : Operand} (h : src.sx m ≠ 0) :
    exec p m (.alu .w64 .div d src) = .next ((m.setReg d (m.getReg d / src.sx m)).advance) := by
  simp [exec, aluEval, pure, Except.pure, h]

/-- A step that sets one register, with the new value in any equal form. -/
theorem step_reg {p : Program} {N pc : Nat} {m : Machine} {i : Instr} {d : Reg} {w v : U64}
    {post : Machine → Prop} (hpc : m.pc = pc) (hi : p.instrAt pc = some i)
    (he : exec p m i = .next ((m.setReg d w).advance)) (hv : w = v)
    (next : Reaches p N ((m.setReg d v).advance) post) : Reaches p (N + 1) m post :=
  Reaches.next_at hpc hi he (hv ▸ next)

/-- The effect of a 64-bit ALU instruction other than `div`. -/
macro "alu_effect" : tactic => `(tactic|
  with_reducible first
  | exact exec_mov64
  | exact exec_add64
  | exact exec_and64
  | exact exec_lsh64
  | exact exec_rsh64
  | exact exec_or64
  | exact exec_mul64
  | exact exec_xor64
  | exact exec_sub64_reg)

open Lean in
/-- Execute the ALU instruction at pc `N` (all operations but `div`). The
new value is simplified at once: left alone it mentions the whole previous
machine, and a chain of such values doubles at every step. -/
macro "xalu " n:num : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let hpc := mkIdent `hpc
  `(tactic| refine step_reg (pc := $n) (by simp [sbpf, $hpc:ident]) ($i _)
      (by alu_effect) (by simp only [sbpf, Operand.sx, ne_eq, Fin.reduceEq, not_false_eq_true]; rfl) ?_)

theorem Machine.setReg_getReg (m : Machine) (r : Reg) : m.setReg r (m.getReg r) = m := by
  simp [Machine.setReg, Machine.getReg]

/-- A conditional jump over one `mov`: `jCC a, b, +1; mov r, x`. Both ways
end at `pc + 2`, with `r` kept or replaced. The compiler uses this for
carry flags, saturating subtraction and `min`. -/
theorem step_select {p : Program} {N pc : Nat} {m : Machine} {c : Cond} {a r : Reg}
    {b x : Operand} {v : U64} {post : Machine → Prop} (hpc : m.pc = pc)
    (hj : p.instrAt pc = some (.jmp .w64 c a b 1))
    (hi : p.instrAt (pc + 1) = some (.alu .w64 .mov r x)) (hb : pc + 2 < 2 ^ 63)
    (hv : (if c.eval (m.getReg a) (b.sx m) then m.getReg r else x.sx m) = v)
    (next : Reaches p N ((m.setReg r v).setPc (pc + 2)) post) : Reaches p (N + 2) m post := by
  by_cases h : c.eval (m.getReg a) (b.sx m) = true
  · have ht : jumpTarget pc 1 = pc + 2 := by
      simp only [jumpTarget, show sx16 1 = 1 from by decide, UInt64.toNat_add,
        UInt64.toNat_ofNat', UInt64.reduceToNat]
      omega
    rw [ite_eq_left h] at hv
    subst hv
    rw [Machine.setReg_getReg] at next
    obtain ⟨t, le, run⟩ := next
    exact ⟨t + 1, by omega, .next_at hpc hj (exec_jmp_to hpc ht h) run⟩
  · rw [ite_eq_right h] at hv
    subst hv
    refine Reaches.next_at hpc hj (exec_jmp_false (by simpa using h)) ?_
    refine Reaches.next_at (pc := pc + 1) (by simp [sbpf, hpc]) hi exec_mov64 ?_
    have : ((m.advance.setReg r (x.sx m.advance)).advance) =
        (m.setReg r (x.sx m)).setPc (pc + 2) := by
      subst hpc
      have : x.sx m.advance = x.sx m := by cases x <;> rfl
      rw [this]; rfl
    rw [this]; exact next

open Lean in
/-- `step_select` at pc `N` (`K = N + 1`), simplified. -/
macro "xsel " n:num k:num : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let j := mkIdent (Name.mkSimple s!"i{k.getNat}")
  let hpc := mkIdent `hpc
  `(tactic| refine step_select (pc := $n) (by simp [sbpf, $hpc:ident]) ($i _) ($j _) (by decide)
      (by simp only [sbpf, Operand.sx, ne_eq, Fin.reduceEq, not_false_eq_true]; rfl) ?_)

/-- A carry or borrow flag. -/
def flag (c : Prop) [Decidable c] : U64 := if c then 1 else 0

theorem flag_toNat (c : Prop) [Decidable c] : (flag c).toNat = if c then 1 else 0 := by
  unfold flag; split <;> rfl

/-- Saturating subtraction as the compiler writes it. -/
def satSub (a b : U64) : U64 := if a < a - b then 0 else a - b

theorem satSub_toNat (a b : U64) : (satSub a b).toNat = a.toNat - b.toNat := by
  have := a.toNat_lt; have := b.toNat_lt
  unfold satSub
  split
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub] at h
    show 0 = _; omega
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub] at h
    rw [UInt64.toNat_sub]; omega

open Lean in
/-- `step_select` at pc `N` (`K = N + 1`) whose result is `flag c`. The
register must hold 1 before. -/
macro "xflag " n:num k:num c:term:max " using " h:term:max : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let j := mkIdent (Name.mkSimple s!"i{k.getNat}")
  let hpc := mkIdent `hpc
  `(tactic| refine step_select (v := flag $c) (pc := $n) (by simp [sbpf, $hpc:ident]) ($i _) ($j _)
      (by decide) (by simp [sbpf, Operand.sx, Cond.eval, Cond.evalBy, flag, $h:term]) ?_)

open Lean in
/-- `jne flag, 0, +1; mov r, a - b`: the second half of `satSub a b`. -/
macro "xsat " n:num k:num a:term:max b:term:max " using " h:term:max : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let j := mkIdent (Name.mkSimple s!"i{k.getNat}")
  let hpc := mkIdent `hpc
  `(tactic| refine step_select (v := satSub $a $b) (pc := $n) (by simp [sbpf, $hpc:ident]) ($i _)
      ($j _) (by decide)
      (by simp only [sbpf, Operand.sx, ne_eq, Fin.reduceEq, not_false_eq_true, satSub, flag,
            Cond.eval, Cond.evalBy]
          by_cases h : $a < $a - $b <;> simp [h, $h:term]) ?_)

open Lean in
/-- A conditional jump at pc `N` that is not taken. -/
macro "xjf " n:num : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let hpc := mkIdent `hpc
  `(tactic| refine Reaches.next_at (pc := $n) (by simp [sbpf, $hpc:ident]) ($i _)
      (exec_jmp_false (by uint_omega)) ?_)

open Lean in
/-- A conditional jump at pc `N` that is taken, to pc `T`. -/
macro "xjt " n:num t:num : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let hpc := mkIdent `hpc
  `(tactic| refine Reaches.next_at (pc := $n) (by simp [sbpf, $hpc:ident]) ($i _)
      (exec_jmp_to (pc := $n) (t := $t) (by simp [sbpf, $hpc:ident]) (by decide +kernel)
        (by uint_omega)) ?_)

open Lean in
/-- An unconditional jump at pc `N` to pc `T`. -/
macro "xja " n:num t:num : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let hpc := mkIdent `hpc
  `(tactic| refine Reaches.next_at (pc := $n) (by simp [sbpf, $hpc:ident]) ($i _)
      (exec_ja_to (pc := $n) (t := $t) (by simp [sbpf, $hpc:ident]) (by decide +kernel)) ?_)

theorem step_lddw {p : Program} {N pc : Nat} {m : Machine} {d : Reg} {lo : U32} {hi v : U64}
    {post : Machine → Prop} (hpc : m.pc = pc) (hi' : p.instrAt pc = some (.lddw d lo))
    (hw : p.text[pc + 1]? = some hi)
    (hv : zx32 lo ||| (zx32 (RawInstr.ofWord hi).imm <<< 32) = v)
    (next : Reaches p N ((m.setReg d v).advance 2) post) : Reaches p (N + 1) m post :=
  Reaches.next_at hpc hi' (exec_lddw_at hpc hw _ _) (hv ▸ next)

open Lean in
/-- Execute the two-slot immediate load of `v` at pc `N` (`K = N + 1`). -/
macro "xlddw " n:num k:num v:num : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let w := mkIdent (Name.mkSimple s!"w{k.getNat}")
  let hpc := mkIdent `hpc
  `(tactic| refine step_lddw (v := $v) (pc := $n) (by simp [sbpf, $hpc:ident]) ($i _) ($w _)
      (by decide +kernel) ?_)

open Lean in
/-- Execute the register `div` at pc `N`, given that the divisor is not 0. -/
macro "xdiv " n:num h:term:max : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let hpc := mkIdent `hpc
  `(tactic| refine step_reg (pc := $n) (by simp [sbpf, $hpc:ident]) ($i _)
      (exec_div64 (by simp only [sbpf, Operand.sx, ne_eq, Fin.reduceEq, not_false_eq_true]; exact $h)) (by simp only [sbpf, Operand.sx, ne_eq, Fin.reduceEq, not_false_eq_true]; rfl) ?_)

/-- Execute a run of ALU instructions. -/
syntax "xalus " num+ : tactic
macro_rules
  | `(tactic| xalus $ns:num*) => do
    let steps ← ns.mapM fun n => `(tactic| xalu $n)
    `(tactic| ($[$steps:tactic]*))

end BytecodeProofs
