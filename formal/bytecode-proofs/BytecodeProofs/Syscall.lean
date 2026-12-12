-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Data
import BytecodeProofs.Trace
import Svm.Proof.SyscallHandler
import Svm.Proof.Lib.Sysvars

/-!
# What four syscalls do when they succeed

`sol_memcmp_`, `sol_try_find_program_address`, `sol_get_rent_sysvar` and
`sol_memset_`, from lean-svm's definitions, for outputs on the stack
(`sol_memset_`: in account data). Failure is not described: a failed
syscall ends the run.
-/

namespace BytecodeProofs
open Svm Svm.Sys

/-! ## Byte strings as numbers -/

theorem loadLE_split (b : ByteArray) (o j : Nat) : ∀ k,
    loadLE b o (j + k) = loadLE b o j + 256 ^ j * loadLE b (o + j) k := by
  induction j generalizing o with
  | zero => intro k; simp [loadLE]
  | succ j ih =>
    intro k
    rw [show j + 1 + k = (j + k) + 1 by omega]
    simp only [loadLE]
    rw [ih, Nat.mul_add, Nat.pow_succ, show o + (j + 1) = o + 1 + j by omega, ← Nat.mul_assoc,
      Nat.mul_comm 256 (256 ^ j)]
    omega

/-- Equal numbers, equal bytes. -/
theorem loadLE_inj {a b : ByteArray} {k : Nat} : ∀ {x y : Nat}, loadLE a x k = loadLE b y k →
    ∀ j, j < k → a.get! (x + j) = b.get! (y + j) := by
  induction k with
  | zero => intro _ _ _ j h; omega
  | succ k ih =>
    intro x y h j hj
    simp only [loadLE] at h
    have h1 := (a.get! x).toNat_lt
    have h2 := (b.get! y).toNat_lt
    cases j with
    | zero => exact UInt8.toNat_inj.mp (by simp only [Nat.add_zero]; omega)
    | succ j =>
      have := ih (x := x + 1) (y := y + 1) (by omega) j (by omega)
      rwa [show x + (j + 1) = x + 1 + j by omega, show y + (j + 1) = y + 1 + j by omega]

/-- `a'` is `a` with at most the bytes `[s, s+k)` changed. -/
structure Splice (s k : Nat) (a a' : ByteArray) : Prop where
  size : a'.size = a.size
  same : ∀ o n, o + n ≤ s ∨ s + k ≤ o → loadLE a' o n = loadLE a o n

theorem Splice.slot {s k : Nat} {a a' : ByteArray} (h : Splice s k a a') {r : Nat}
    (hr : r + 8 ≤ s ∨ s + k ≤ r) : BytecodeProofs.slot a' r = BytecodeProofs.slot a r := by
  simp only [BytecodeProofs.slot, loadLE64_eq_ofNat, h.same r 8 hr]

theorem Splice.below {s k F : Nat} {a a' : ByteArray} (h : Splice s k a a') (hF : F ≤ s) :
    Below F a a' := ⟨h.size, fun o n hn => h.same o n (by omega)⟩

theorem copy_eq (w dst : ByteArray) (o : Nat) :
    w.copySlice 0 dst o w.size = dst.extract 0 o ++ (w ++ dst.extract (o + w.size) dst.size) := by
  apply ByteArray.ext
  rw [ByteArray.data_append, ByteArray.data_append, ByteArray.data_extract, ByteArray.data_extract]
  show dst.data.extract 0 o ++ w.data.extract 0 (0 + w.size)
      ++ dst.data.extract (o + min w.size (w.data.size - 0)) dst.data.size = _
  have e : w.data.size = w.size := rfl
  have e' : dst.data.size = dst.size := rfl
  simp only [Nat.zero_add, Nat.sub_zero, e, e', Nat.min_self]
  rw [← e, Array.extract_size, Array.append_assoc]

/-- Copying `w` over `dst` at `o`. -/
theorem copy_get! (w dst : ByteArray) (o i : Nat) (h : o + w.size ≤ dst.size) :
    (w.copySlice 0 dst o w.size).get! i =
      if o ≤ i ∧ i < o + w.size then w.get! (i - o) else dst.get! i := by
  have e : (w.copySlice 0 dst o w.size) = dst.extract 0 o ++ w ++ dst.extract (o + w.size) dst.size := by
    rw [copy_eq, ByteArray.append_assoc]
  have s1 : (dst.extract 0 o).size = o := by simp [ByteArray.size_extract]; omega
  have s2 : (dst.extract 0 o ++ w).size = o + w.size := by rw [ByteArray.size_append, s1]
  have total : (dst.extract 0 o ++ w ++ dst.extract (o + w.size) dst.size).size = dst.size := by
    rw [ByteArray.size_append, s2]; simp [ByteArray.size_extract]; omega
  rw [e]
  by_cases c1 : i < o
  · rw [ite_eq_right (by omega), getByte_eq, getElem!_pos _ i (by omega),
      ByteArray.getElem_append_left (by omega), ByteArray.getElem_append_left (by omega),
      ByteArray.getElem_extract, getByte_eq, getElem!_pos dst i (by omega)]
    simp
  · by_cases c2 : i < o + w.size
    · rw [ite_eq_left ⟨by omega, c2⟩, getByte_eq, getElem!_pos _ i (by omega),
        ByteArray.getElem_append_left (by omega), ByteArray.getElem_append_right (by omega),
        getByte_eq, getElem!_pos w (i - o) (by omega)]
      simp [s1]
    · rw [ite_eq_right (by omega)]
      by_cases c3 : i < dst.size
      · rw [getByte_eq, getElem!_pos _ i (by omega), ByteArray.getElem_append_right (by omega),
          ByteArray.getElem_extract, getByte_eq, getElem!_pos dst i (by omega)]
        congr 1; omega
      · rw [getByte_eq, getByte_eq, getElem!_neg _ i (by omega), getElem!_neg dst i (by omega)]

theorem copy_size (w dst : ByteArray) (o : Nat) (h : o + w.size ≤ dst.size) :
    (w.copySlice 0 dst o w.size).size = dst.size := by
  rw [copy_eq]
  simp only [ByteArray.size_append, ByteArray.size_extract]; omega

theorem copy_splice (w dst : ByteArray) (o : Nat) (h : o + w.size ≤ dst.size) :
    Splice o w.size dst (w.copySlice 0 dst o w.size) := by
  refine ⟨copy_size w dst o h, fun r n hr => ?_⟩
  apply loadLE_congr
  intro j hj
  rw [copy_get! _ _ _ _ h, ite_eq_right (by omega)]

theorem copy_load (w dst : ByteArray) (o : Nat) (h : o + w.size ≤ dst.size) {r n : Nat}
    (hr : r + n ≤ w.size) : loadLE (w.copySlice 0 dst o w.size) (o + r) n = loadLE w r n := by
  apply loadLE_congr
  intro j hj
  rw [copy_get! _ _ _ _ h, ite_eq_left (by omega), show o + r + j - o = r + j by omega]

theorem le_load (n v : Nat) (h : v < 256 ^ n) : loadLE (Bytes.le n v) 0 n = v := by
  have e : (Bytes.zeros n).size = n := Array.size_replicate
  show loadLE (storeLE (Bytes.zeros n) 0 v n) 0 n = v
  exact loadLE_storeLE_self _ _ _ _ (by omega) h

/-! ## Readable ranges -/

/-- The `k` bytes at address `a` are readable in one piece and spell `x`. -/
def Holds (cfg : MemCfg) (mem : Memory) (a k x : Nat) : Prop :=
  ∃ l, mem.translate cfg (UInt64.ofNat a) k false = some l ∧
    l.off + k ≤ (mem.bytes l.region).size ∧ loadLE (mem.bytes l.region) l.off k = x

theorem stack_holds (cfg : MemCfg) (hg : cfg.stackGaps = false) (M : Memory) (stk : ByteArray)
    {s k : Nat} (hk : s + k ≤ stk.size) (hs : s < 2 ^ 32) :
    Holds cfg (onStack M stk) (0x200000000 + s) k (loadLE stk s k) :=
  ⟨_, stack_translate cfg hg M stk false hk hs (by rw [UInt64.toNat_ofNat']; omega), hk, rfl⟩

/-- Stack addresses never make an account grow. -/
theorem grow_stack (cfg : MemCfg) (mem : Memory) (s k : Nat) (hs : s < 2 ^ 32) :
    mem.growForWrite cfg (UInt64.ofNat (0x200000000 + s)) k = mem := by
  have h := (addr_parts (UInt64.ofNat (0x200000000 + s)) 2 s
    (by rw [UInt64.toNat_ofNat']; omega) hs).1
  have : UInt64.ofNat (0x200000000 + s) >>> 32 ≠ 4 := by
    intro e; rw [e] at h; exact absurd h (by decide)
  unfold Memory.growForWrite
  rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr this)]

/-! ## Running a syscall body -/

theorem translateMut_one (dst al sz : Nat) :
    translateMut [{ vaddr := dst, align := al, sz, isSlice := false }] = (do
      touchSt dst sz
      let l ← st dst al sz
      pure [some l]) := by
  unfold translateMut
  simp

/-- Write `w` to the stack at `s` through a translated output pointer. -/
theorem Post.stack_out {cfg : MemCfg} (hg : cfg.stackGaps = false) {S : SysState} {M : Memory}
    {stk : ByteArray} (hc : S.memCfg = cfg) (hm : S.vm.mem = onStack M stk) {s al sz : Nat}
    (hk : s + sz ≤ stk.size) (hs : s < 2 ^ 32) {Q : List (Option Loc) → SysState → Prop}
    (h : ∀ S', S'.vm = S.vm → S'.ctx = S.ctx → S'.memCfg = cfg → Q [some ⟨.stack, s⟩] S') :
    Post (translateMut [{ vaddr := 0x200000000 + s, align := al, sz, isSlice := false }]) S Q := by
  have self : withMachine S (S.vm.toMachine.setMem S.vm.mem) = S := rfl
  rw [translateMut_one]
  refine Post.bind (Post.of_touchSt ?_)
  rw [grow_stack _ _ _ _ hs, self]
  refine Post.bind (Post.of_st fun l hl => ?_)
  rw [grow_stack _ _ _ _ hs] at hl ⊢
  rw [self]
  rw [hc, hm, stack_translate cfg hg M stk true hk hs (by rw [UInt64.toNat_ofNat']; omega)] at hl
  cases hl
  exact Post.pure (h S rfl rfl hc)

theorem Post.slice_out {cfg : MemCfg} (hg : cfg.stackGaps = false) {S : SysState} {M : Memory}
    {stk : ByteArray} (hc : S.memCfg = cfg) (hm : S.vm.mem = onStack M stk) {s sz : Nat}
    (h0 : sz ≠ 0) (hk : s + sz ≤ stk.size) (hs : s < 2 ^ 32)
    {Q : Option Loc → SysState → Prop} {al : Nat}
    (h : ∀ S', S'.vm = S.vm → S'.ctx = S.ctx → S'.memCfg = cfg → Q (some ⟨.stack, s⟩) S') :
    Post (sliceSt (0x200000000 + s) al sz) S Q := by
  have self : withMachine S (S.vm.toMachine.setMem S.vm.mem) = S := rfl
  refine Post.of_sliceSt h0 fun l hl => ?_
  rw [grow_stack _ _ _ _ hs] at hl ⊢
  rw [self]
  rw [hc, hm, stack_translate cfg hg M stk true hk hs (by rw [UInt64.toNat_ofNat']; omega)] at hl
  cases hl
  exact h S rfl rfl hc

theorem Post.holds_ld {cfg : MemCfg} {S : SysState} {a al k x : Nat} (h : Holds cfg S.vm.mem a k x)
    (hc : S.memCfg = cfg) {Q : Loc → SysState → Prop}
    (n : ∀ l, l.off + k ≤ (S.vm.mem.bytes l.region).size →
      loadLE (S.vm.mem.bytes l.region) l.off k = x → Q l S) : Post (ld a al k) S Q := by
  refine Post.of_ld fun l hl => ?_
  obtain ⟨l', h1, h2, h3⟩ := h
  rw [hc, h1] at hl; cases hl
  exact n l h2 h3

theorem Post.holds_slice {cfg : MemCfg} {S : SysState} {a al k x : Nat}
    (h : Holds cfg S.vm.mem a k x) (h0 : k ≠ 0) (hc : S.memCfg = cfg)
    {Q : Option Loc → SysState → Prop}
    (n : ∀ l, l.off + k ≤ (S.vm.mem.bytes l.region).size →
      loadLE (S.vm.mem.bytes l.region) l.off k = x → Q (some l) S) : Post (sliceLd a al k) S Q := by
  unfold Sys.sliceLd
  refine Post.ite (fun _ => Post.bind Post.throw) (fun _ => ?_)
  refine Post.ite (fun e => absurd e h0) (fun _ => ?_)
  exact Post.bind (Post.holds_ld h hc fun l a b => Post.pure (n l a b))

/-- Forget how a state was built, keeping what matters about it. -/
theorem Post.fresh {α : Type} {x : SysM α} {S : SysState} {Q : α → SysState → Prop}
    {m : Machine} {ctx : InvokeCtx} {cfg : MemCfg} (hm : S.vm.toMachine = m) (hx : S.ctx = ctx)
    (hc : S.memCfg = cfg) (h : ∀ S0 : SysState, S0.vm.toMachine = m → S0.ctx = ctx →
      S0.memCfg = cfg → Post x S0 Q) : Post x S Q := h S hm hx hc

/-! ## `sol_memcmp_` on 32 bytes -/

theorem find_diff (a b : ByteArray) (k : Nat) :
    (∀ i, (List.range k).find? (fun i => a.get! i ≠ b.get! i) = some i →
      i < k ∧ a.get! i ≠ b.get! i) ∧
    ((List.range k).find? (fun i => a.get! i ≠ b.get! i) = none → ∀ i, i < k → a.get! i = b.get! i) := by
  constructor
  · intro i h
    have h1 := List.mem_of_find?_eq_some h
    have h2 := List.find?_some h
    exact ⟨List.mem_range.mp h1, by simpa using h2⟩
  · intro h i hi
    have := List.find?_eq_none.mp h i (List.mem_range.mpr hi)
    simpa using this

theorem memcmp_post {cfg : MemCfg} (hg : cfg.stackGaps = false) {S : SysState} {M : Memory}
    {stk : ByteArray} (hc : S.memCfg = cfg) (hm : S.vm.mem = onStack M stk) {a b s x y z : Nat}
    (ha : Holds cfg (onStack M stk) a 32 x) (hb : Holds cfg (onStack M stk) b 32 y)
    (hk : s + 4 ≤ stk.size) (hs : s < 2 ^ 32) :
    Post (Sys.memcmp a b 32 (0x200000000 + s) z) S fun _ S' => S'.ctx = S.ctx ∧
      ∃ stk', Splice s 4 stk stk' ∧ (loadLE stk' s 4 = 0 ↔ x = y) ∧
        S'.vm.toMachine = (S.vm.toMachine.setReg 0 0).setMem (onStack M stk') := by
  unfold Sys.memcmp
  refine Post.bind (Post.of_setR0 ?_)
  refine Post.bind (Post.of_chargeMemOp fun cu => ?_)
  refine Post.fresh (m := S.vm.toMachine.setReg 0 0) (ctx := S.ctx) (cfg := cfg) rfl rfl hc
    fun S0 k0 c0 hc => ?_
  have hm : S0.vm.mem = onStack M stk := by rw [← hm]; show S0.vm.toMachine.mem = _; rw [k0]; rfl
  refine Post.bind (Post.holds_slice (cfg := cfg) (x := x) (by exact hm ▸ ha) (by decide) hc
    fun l0 f0 e0 => ?_)
  refine Post.bind (Post.holds_slice (cfg := cfg) (x := y) (by exact hm ▸ hb) (by decide) hc
    fun l1 f1 e1 => ?_)
  refine Post.bind (Post.stack_out hg (M := M) (stk := stk) hc hm hk hs fun S1 v1 c1 k1 => ?_)
  dsimp only
  unfold Sys.readSlice
  refine Post.bind (Post.of_readBytes ?_)
  refine Post.bind (Post.of_readBytes ?_)
  refine Post.of_writeBytes ?_
  simp only [withMachine]
  rw [c1, c0]
  refine And.intro rfl ?_
  have m1 : S1.vm.mem = onStack M stk := by rw [v1]; exact hm
  have hm0 : ∀ l : Loc, (S1.vm.mem.bytes l.region) = ((onStack M stk).bytes l.region) := by
    intro l; rw [m1]
  have f0 : l0.off + 32 ≤ ((onStack M stk).bytes l0.region).size := by rw [← hm]; exact f0
  have f1 : l1.off + 32 ≤ ((onStack M stk).bytes l1.region).size := by rw [← hm]; exact f1
  have e0 : loadLE ((onStack M stk).bytes l0.region) l0.off 32 = x := by rw [← hm]; exact e0
  have e1 : loadLE ((onStack M stk).bytes l1.region) l1.off 32 = y := by rw [← hm]; exact e1
  rw [hm0, hm0, m1]
  have g0 : ∀ i, i < 32 → (((onStack M stk).bytes l0.region).extract l0.off (l0.off + 32)).get! i =
      ((onStack M stk).bytes l0.region).get! (l0.off + i) := fun i hi =>
    getByte_extract _ _ _ _ (by rw [ByteArray.size_extract]; omega)
  have g1 : ∀ i, i < 32 → (((onStack M stk).bytes l1.region).extract l1.off (l1.off + 32)).get! i =
      ((onStack M stk).bytes l1.region).get! (l1.off + i) := fun i hi =>
    getByte_extract _ _ _ _ (by rw [ByteArray.size_extract]; omega)
  generalize hA : ((onStack M stk).bytes l0.region).extract l0.off (l0.off + 32) = A at *
  generalize hB : ((onStack M stk).bytes l1.region).extract l1.off (l1.off + 32) = B at *
  generalize hD : (if some l0 = some l1 then (0 : Int) else _ : Int) = D
  have key : (D % 2 ^ 32).toNat = 0 ↔ x = y := by
    subst hD
    by_cases c : some l0 = some l1
    · cases c
      simp only [ite_true]
      exact ⟨fun _ => e0.symm.trans e1, fun _ => by decide⟩
    · rw [ite_eq_right c]
      obtain ⟨d1, d2⟩ := find_diff A B 32
      cases hf : (List.range 32).find? (fun i => A.get! i ≠ B.get! i) with
      | none =>
        refine ⟨fun _ => ?_, fun _ => by simp⟩
        rw [← e0, ← e1]
        apply loadLE_congr
        intro j hj
        rw [← g0 j hj, ← g1 j hj]; exact d2 hf j hj
      | some i =>
        obtain ⟨hi, hne⟩ := d1 i hf
        have n1 := (A.get! i).toNat_lt
        have n2 := (B.get! i).toNat_lt
        have n3 : (A.get! i).toNat ≠ (B.get! i).toNat := fun h => hne (UInt8.toNat_inj.mp h)
        refine ⟨fun h => ?_, fun h => ?_⟩
        · exfalso; simp only at h; omega
        · exfalso; apply hne
          rw [g0 i hi, g1 i hi]
          exact loadLE_inj (by rw [e0, e1]; exact h) i hi
  have hsz : (Bytes.le 4 (D % 2 ^ 32).toNat).size = 4 := Bytes.le_size _ _
  refine ⟨(Bytes.le 4 (D % 2 ^ 32).toNat).copySlice 0 stk s (Bytes.le 4 (D % 2 ^ 32).toNat).size, ?_, ?_, ?_⟩
  · have := copy_splice (Bytes.le 4 (D % 2 ^ 32).toNat) stk s (by omega)
    rwa [hsz] at this
  · rw [← key]
    have h := copy_load (Bytes.le 4 (D % 2 ^ 32).toNat) stk s (by omega) (r := 0) (n := 4) (by omega)
    rw [Nat.add_zero] at h
    rw [h, le_load 4 _ (by omega)]
  · show S1.vm.toMachine.setMem _ = _
    rw [v1, k0]; rfl

/-! ## SHA-256 gives 32 bytes -/

theorem forIn_list_inv {α β : Type} (P : β → Prop) (l : List α) (f : α → β → Id (ForInStep β))
    (hf : ∀ a b, P b → ∃ b', f a b = .yield b' ∧ P b') : ∀ b, P b → P (forIn (m := Id) l b f) := by
  induction l with
  | nil => intro b h; exact h
  | cons a l ih =>
    intro b h
    obtain ⟨b', e, h'⟩ := hf a b h
    rw [List.forIn_cons, e]
    exact ih b' h'

theorem sha256_size (msg : ByteArray) : (Crypto.Sha256.hash msg).size = 32 := by
  unfold Crypto.Sha256.hash Crypto.Sha2.hash
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range']
  have st8 : ∀ (l : List Nat) (b : ByteArray) (st : Array UInt32), st.size = 8 →
      (forIn (m := Id) l st fun i r => do
        let r := Crypto.Sha2.compress Crypto.Sha256.params r b (16 * Crypto.Sha2.Word.bytes UInt32 * i)
        pure PUnit.unit
        pure (ForInStep.yield r)).size = 8 := by
    intro l b st h
    exact forIn_list_inv (fun st : Array UInt32 => st.size = 8) l _ (fun a b _ => ⟨_, rfl, rfl⟩) st h
  have inner : ∀ (x : UInt32) (l : List Nat) (o : ByteArray),
      (forIn (m := Id) l o fun j r => do
        let r := r.push (UInt8.ofNat (Crypto.Sha2.Word.toNat x >>> (8 * (Crypto.Sha2.Word.bytes UInt32 - 1 - j))))
        pure PUnit.unit
        pure (ForInStep.yield r)).size = o.size + l.length := by
    intro x l
    induction l with
    | nil => intro o; rfl
    | cons j l ih =>
      intro o
      rw [List.forIn_cons]
      refine (ih _).trans ?_
      simp [ByteArray.size_push]; omega
  have outer : ∀ (l : List UInt32) (o : ByteArray),
      (forIn (m := Id) l o fun x r => do
        let r ← forIn (m := Id) (List.range' 0 4 1) r fun j r => do
          let r := r.push (UInt8.ofNat (Crypto.Sha2.Word.toNat x >>> (8 * (Crypto.Sha2.Word.bytes UInt32 - 1 - j))))
          pure PUnit.unit
          pure (ForInStep.yield r)
        pure PUnit.unit
        pure (ForInStep.yield r)).size = o.size + 4 * l.length := by
    intro l
    induction l with
    | nil => intro o; rfl
    | cons x l ih =>
      intro o
      rw [List.forIn_cons]
      refine (ih _).trans ?_
      have h := inner x (List.range' 0 4 1) o
      simp only [List.length_range', List.length_cons] at h ⊢
      refine (congrArg (· + 4 * l.length) h).trans ?_
      omega
  have outer' : ∀ (st : Array UInt32) (o : ByteArray), st.size = 8 →
      (forIn (m := Id) st o fun x r => do
        let r ← forIn (m := Id) (List.range' 0 4 1) r fun j r => do
          let r := r.push (UInt8.ofNat (Crypto.Sha2.Word.toNat x >>> (8 * (Crypto.Sha2.Word.bytes UInt32 - 1 - j))))
          pure PUnit.unit
          pure (ForInStep.yield r)
        pure PUnit.unit
        pure (ForInStep.yield r)).size = o.size + 32 := by
    intro st o h
    rw [← Array.forIn_toList]
    refine (outer _ _).trans ?_
    rw [Array.length_toList, h]
  exact outer' _ ByteArray.empty (st8 _ _ _ rfl)

/-! ## `sol_try_find_program_address` with one seed -/

/-- `addr` is the program address of `seeds` under `pid`: the one with the
highest bump that is off the curve, as `find_program_address` defines it. -/
def IsPda (pid : ByteArray) (seeds : Array ByteArray) (addr : ByteArray) : Prop :=
  ∃ i, i < 255 ∧ derivePda pid seeds (some (UInt8.ofNat (255 - i))) = some addr ∧
    ∀ j, j < i → derivePda pid seeds (some (UInt8.ofNat (255 - j))) = none

theorem IsPda.unique {pid : ByteArray} {seeds : Array ByteArray} {a b : ByteArray}
    (h : IsPda pid seeds a) (g : IsPda pid seeds b) : a = b := by
  obtain ⟨i, _, e1, n1⟩ := h
  obtain ⟨j, _, e2, n2⟩ := g
  rcases Nat.lt_trichotomy i j with h | h | h
  · rw [n2 i h] at e1; cases e1
  · subst h; rw [e1] at e2; exact Option.some.inj e2
  · rw [n1 j h] at e2; cases e2

theorem IsPda.size {pid : ByteArray} {seeds : Array ByteArray} {a : ByteArray}
    (h : IsPda pid seeds a) : a.size = 32 := by
  obtain ⟨i, _, e, _⟩ := h
  unfold derivePda at e
  by_cases h1 : seeds.size + (if (some (UInt8.ofNat (255 - i))).isSome then 1 else 0) > pdaSeedsMax
  · rw [ite_eq_left h1] at e; cases e
  · rw [ite_eq_right h1] at e
    dsimp only at e
    by_cases h2 : Crypto.Ed25519.isOnCurve (Crypto.Sha256.hash
        (seeds.foldl (· ++ ·) ByteArray.empty ++ ByteArray.mk #[UInt8.ofNat (255 - i)] ++ pid ++
          pdaMarker)) = true
    · rw [ite_eq_left h2] at e; cases e
    · rw [ite_eq_right h2] at e; rw [← Option.some.inj e]; exact sha256_size _

theorem desc_read (raw : ByteArray) :
    SliceDesc.codec.readAt SliceDesc.size raw 0 = ⟨loadLE raw 0 8, loadLE raw 8 8⟩ := by
  rw [Bincode.Codec.readAt_fixed (c := SliceDesc.codec) (by unfold SliceDesc.codec; codec_fixed)
    (by decide)]
  split <;> simp only [Bytes.loadLE_append_zeros, Nat.reduceAdd]

/-- A `forIn` over a range whose body may return early. -/
theorem Post.forIn_range {β : Type} {n : Nat} {f : Nat → β → SysM (ForInStep β)} {init : β}
    {S : SysState} (I : Nat → β → SysState → Prop) {Q : β → SysState → Prop}
    (h0 : I 0 init S)
    (hf : ∀ i b S, i < n → I i b S → Post (f i b) S fun r S' =>
      match r with
      | .yield b' => I (i + 1) b' S'
      | .done b' => Q b' S')
    (hn : ∀ b S, I n b S → Q b S) : Post (forIn [0:n] init f) S Q := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have key : ∀ k i b S, i + k = n → I i b S → Post (forIn (List.range' i k 1) b f) S Q := by
    intro k
    induction k with
    | zero => intro i b S hi hb; simp at hi; subst hi; exact Post.pure (hn _ _ hb)
    | succ k ih =>
      intro i b S hi hb
      rw [List.range'_succ, List.forIn_cons]
      refine Post.bind ?_
      intro r S' hr
      have := hf i b S (by omega) hb r S' hr
      cases r with
      | done b' => exact Post.pure this
      | yield b' => exact ih (i + 1) b' S' (by omega) this
  have := key n 0 init S (by omega) h0
  simpa [Std.Legacy.Range.size] using this

theorem Splice.widen {s k s' k' : Nat} {a b : ByteArray} (h : Splice s k a b) (h1 : s' ≤ s)
    (h2 : s + k ≤ s' + k') : Splice s' k' a b := ⟨h.size, fun o n hn => h.same o n (by omega)⟩

theorem Splice.trans {s k : Nat} {a b c : ByteArray} (h : Splice s k a b) (g : Splice s k b c) :
    Splice s k a c := ⟨g.size.trans h.size, fun o n hn => (g.same o n hn).trans (h.same o n hn)⟩

/-- A loop whose body changes nothing changes nothing. -/
theorem Post.forIn_idle {α : Type} {l : Array α} {f : α → PUnit → SysM (ForInStep PUnit)}
    {S : SysState} {Q : PUnit → SysState → Prop}
    (hf : ∀ x u, Post (f x u) S fun _ S' => S' = S) (h : Q ⟨⟩ S) :
    Post (forIn l PUnit.unit f) S Q := by
  rw [← Array.forIn_toList]
  induction l.toList with
  | nil => exact Post.pure h
  | cons x l ih =>
    rw [List.forIn_cons]
    refine Post.bind fun r S' e => ?_
    have := hf x ⟨⟩ r S' e
    subst this
    cases r with
    | done b => exact Post.pure h
    | yield b => exact ih

/-- One output, then a slice output: both on the stack, next to each other. -/
theorem Post.stack_pair {cfg : MemCfg} (hg : cfg.stackGaps = false) {S : SysState} {M : Memory}
    {stk : ByteArray} (hc : S.memCfg = cfg) (hm : S.vm.mem = onStack M stk) {t : Nat}
    (hk : t + 33 ≤ stk.size) (hs : t + 33 ≤ 2 ^ 32) {Q : List (Option Loc) → SysState → Prop}
    (h : Q [some ⟨.stack, t⟩, some ⟨.stack, t + 1⟩] S) :
    Post (translateMut [{ vaddr := 0x200000000 + t, align := 1, sz := 1, isSlice := false },
      { vaddr := 0x200000000 + (t + 1), align := 1, sz := 32, isSlice := true }]) S Q := by
  have self : withMachine S (S.vm.toMachine.setMem S.vm.mem) = S := rfl
  have touch : ∀ {s sz : Nat} {R : Unit → SysState → Prop}, s < 2 ^ 32 → R () S →
      Post (touchSt (0x200000000 + s) sz) S R := by
    intro s sz R hs hR
    refine Post.of_touchSt ?_
    rw [grow_stack _ _ _ _ hs, self]; exact hR
  have write : ∀ {s al sz : Nat} {R : Loc → SysState → Prop}, s + sz ≤ stk.size → s < 2 ^ 32 →
      R ⟨.stack, s⟩ S → Post (st (0x200000000 + s) al sz) S R := by
    intro s al sz R hk hs hR
    refine Post.of_st fun l hl => ?_
    rw [grow_stack _ _ _ _ hs] at hl ⊢
    rw [self]
    rw [hc, hm, stack_translate cfg hg M stk true hk hs (by rw [UInt64.toNat_ofNat']; omega)] at hl
    cases hl; exact hR
  have writeSl : ∀ {s al sz : Nat} {R : Option Loc → SysState → Prop}, sz ≠ 0 → s + sz ≤ stk.size →
      s < 2 ^ 32 → R (some ⟨.stack, s⟩) S → Post (sliceSt (0x200000000 + s) al sz) S R := by
    intro s al sz R h0 hk hs hR
    refine Post.of_sliceSt h0 fun l hl => ?_
    rw [grow_stack _ _ _ _ hs] at hl ⊢
    rw [self]
    rw [hc, hm, stack_translate cfg hg M stk true hk hs (by rw [UInt64.toNat_ofNat']; omega)] at hl
    cases hl; exact hR
  unfold translateMut
  simp only [List.forIn_cons, List.forIn_nil]
  refine Post.bind (Post.bind ?_)
  refine Post.ite (fun _ => ?_) (fun h => absurd rfl h)
  refine Post.bind (touch (by omega) (Post.pure ?_))
  dsimp only
  refine Post.bind ?_
  refine Post.ite (fun _ => ?_) (fun h => absurd rfl h)
  refine Post.bind (touch (by omega) (Post.pure ?_))
  refine Post.pure ?_
  refine Post.bind (Post.bind ?_)
  refine Post.ite (fun h => absurd h (by decide)) (fun _ => ?_)
  refine Post.bind ?_
  rw [map_eq_pure_bind]
  refine Post.bind (write (by omega) (by omega) (Post.pure (Post.pure ?_)))
  dsimp only
  refine Post.bind ?_
  refine Post.ite (fun _ => ?_) (fun h => absurd trivial h)
  refine Post.bind (writeSl (by decide) (by omega) (by omega) (Post.pure ?_))
  refine Post.pure ?_
  refine Post.bind (Post.forIn_idle (fun x _ => ?_) ?_)
  · refine Post.bind (Post.forIn_idle (fun y _ => ?_) (Post.pure rfl))
    split
    · exact Post.ite (fun _ => Post.bind Post.throw) (fun _ => Post.pure rfl)
    · exact Post.pure rfl
  · exact Post.pure h

theorem tryFind_post {cfg : MemCfg} (hg : cfg.stackGaps = false) {S : SysState} {M : Memory}
    {stk : ByteArray} (hc : S.memCfg = cfg) (hm : S.vm.mem = onStack M stk)
    {a q t sp sl sv pid : Nat} (hd : Holds cfg (onStack M stk) a 16 (sp + 256 ^ 8 * sl))
    (hsp : sp < 256 ^ 8) (hl : sl ≠ 0)
    (hv : Holds cfg (onStack M stk) sp sl sv) (hq : Holds cfg (onStack M stk) q 32 pid)
    (hk : t + 33 ≤ stk.size) (hs : t + 33 ≤ 2 ^ 32) :
    Post (Sys.tryFindProgramAddress a 1 q (0x200000000 + (t + 1)) (0x200000000 + t)) S
      fun _ S' => S'.ctx = S.ctx ∧
        (S'.vm.toMachine = S.vm.toMachine.setReg 0 1 ∨
        ∃ pidB seedB addr stk', pidB.size = 32 ∧ loadLE pidB 0 32 = pid ∧ seedB.size = sl ∧
          loadLE seedB 0 sl = sv ∧ IsPda pidB #[seedB] addr ∧ Splice t 33 stk stk' ∧
          loadLE stk' (t + 1) 32 = loadLE addr 0 32 ∧
          S'.vm.toMachine = (S.vm.toMachine.setMem (onStack M stk')).setReg 0 0) := by
  unfold Sys.tryFindProgramAddress
  refine Post.bind (Post.of_charge fun cu => ?_)
  refine Post.fresh (m := S.vm.toMachine) (ctx := S.ctx) (cfg := cfg) rfl rfl hc
    fun S0 k0 c0 hc => ?_
  have hm : S0.vm.mem = onStack M stk := by rw [← hm]; show S0.vm.toMachine.mem = _; rw [k0]
  have inputs : ∀ Q : Array ByteArray × ByteArray → SysState → Prop,
      (∀ pidB seedB, pidB.size = 32 → loadLE pidB 0 32 = pid → seedB.size = sl →
        loadLE seedB 0 sl = sv → Q (#[seedB], pidB) S0) →
      Post (Sys.translatePdaInputs a 1 q) S0 Q := by
    intro Q hQ
    unfold Sys.translatePdaInputs Sys.readSliceDescs
    refine Post.bind ?_
    refine Post.bind (Post.holds_slice (cfg := cfg) (k := 16) (by rw [hm]; exact hd) (by decide) hc
      fun l0 f0 e0 => ?_)
    rw [hm] at f0 e0
    dsimp only
    rw [ite_eq_right (by decide : ¬ 1 > pdaSeedsMax)]
    refine Post.bind (Post.pure ?_)
    refine Post.pure ?_
    rw [hm]
    have hraw : (((onStack M stk).bytes l0.region).extract l0.off (l0.off + 1 * SliceDesc.size)).size = 16 := by
      rw [ByteArray.size_extract]; simp only [SliceDesc.size]; omega
    have r0 := loadLE_extract ((onStack M stk).bytes l0.region) l0.off (l0.off + 1 * SliceDesc.size) 0 8
      (by omega)
    have r1 := loadLE_extract ((onStack M stk).bytes l0.region) l0.off (l0.off + 1 * SliceDesc.size) 8 8
      (by omega)
    have sp8 := loadLE_split ((onStack M stk).bytes l0.region) l0.off 8 8
    have b0 := loadLE_lt ((onStack M stk).bytes l0.region) l0.off 8
    generalize ((onStack M stk).bytes l0.region).extract l0.off (l0.off + 1 * SliceDesc.size) = raw at *
    have e16 : loadLE ((onStack M stk).bytes l0.region) l0.off 8 +
        256 ^ 8 * loadLE ((onStack M stk).bytes l0.region) (l0.off + 8) 8 = sp + 256 ^ 8 * sl :=
      sp8.symm.trans e0
    have q0 : loadLE ((onStack M stk).bytes l0.region) l0.off 8 = sp := by
      clear r0 r1 sp8 e0 hd hv hq
      generalize loadLE ((onStack M stk).bytes l0.region) l0.off 8 = u at *
      generalize loadLE ((onStack M stk).bytes l0.region) (l0.off + 8) 8 = w at *
      omega
    have q1 : loadLE ((onStack M stk).bytes l0.region) (l0.off + 8) 8 = sl := by
      clear r0 r1 sp8 e0 hd hv hq
      generalize loadLE ((onStack M stk).bytes l0.region) l0.off 8 = u at *
      generalize loadLE ((onStack M stk).bytes l0.region) (l0.off + 8) 8 = w at *
      omega
    have desc : (Array.range 1).map (fun i => SliceDesc.codec.readAt SliceDesc.size raw (i * SliceDesc.size)) =
        #[⟨sp, sl⟩] := by
      have e : (Array.range 1) = #[0] := rfl
      rw [e]
      simp only [List.map_toArray, List.map_cons, List.map_nil, Nat.zero_mul, desc_read]
      rw [r0, r1, Nat.add_zero, q0, q1]
    rw [desc]
    simp only [List.forIn_toArray, List.forIn_cons, List.forIn_nil]
    obtain ⟨Z, hZ⟩ : ∃ Z, Sys.readDescBytes { vaddr := sp, len := sl } = Z := ⟨_, rfl⟩
    have rd : ∀ R : ByteArray → SysState → Prop,
        (∀ seedB, seedB.size = sl → loadLE seedB 0 sl = sv → R seedB S0) → Post Z S0 R := by
      intro R hR
      rw [← hZ]
      unfold Sys.readDescBytes
      refine Post.bind (Post.holds_slice (cfg := cfg) (k := sl) (by rw [hm]; exact hv) hl hc
        fun l1 f1 e1 => ?_)
      unfold Sys.readSlice
      refine Post.of_readBytes ?_
      have z : ((S0.vm.mem.bytes l1.region).extract l1.off (l1.off + sl)).size = sl := by
        rw [ByteArray.size_extract]; omega
      refine hR _ z ?_
      rw [loadLE_extract _ _ _ _ _ (by show 0 + sl ≤ ((S0.vm.mem.bytes l1.region).extract l1.off (l1.off + sl)).size; omega), Nat.add_zero]
      exact e1
    rw [hZ]
    refine Post.bind (Post.bind ?_)
    refine Post.ite (fun _ => Post.bind Post.throw) (fun _ => ?_)
    refine Post.bind (rd _ fun seedB s1 s2 => ?_)
    refine Post.pure ?_
    refine Post.pure ?_
    refine Post.bind (Post.holds_ld (cfg := cfg) (k := 32) (by rw [hm]; exact hq) hc fun l2 f2 e2 => ?_)
    refine Post.bind (Post.of_readBytes ?_)
    have z : ((S0.vm.mem.bytes l2.region).extract l2.off (l2.off + 32)).size = 32 := by
      rw [ByteArray.size_extract]; omega
    refine Post.pure (hQ _ _ z ?_ s1 s2)
    rw [loadLE_extract _ _ _ _ _ (by omega), Nat.add_zero]; exact e2
  refine Post.bind (inputs _ fun pidB seedB p1 p2 p3 p4 => ?_)
  dsimp only
  refine Post.bind ?_
  refine Post.forIn_range (fun i b S1 => b = (none, ()) ∧ S1.vm.toMachine = S.vm.toMachine ∧
    S1.ctx = S.ctx ∧ S1.memCfg = cfg ∧
    ∀ j, j < i → derivePda pidB #[seedB] (some (UInt8.ofNat (255 - j))) = none) ?_ ?_ ?_
  · exact ⟨rfl, k0, c0, hc, fun j h => absurd h (Nat.not_lt_zero j)⟩
  · rintro i b S1 hi ⟨rfl, k1, c1, hc1, none_below⟩
    have hm1 : S1.vm.mem = onStack M stk := by rw [← hm, ← k0] at *; exact congrArg Machine.mem k1
    cases hd : derivePda pidB #[seedB] (some (UInt8.ofNat (255 - i))) with
    | none =>
      dsimp only
      refine Post.bind (Post.of_charge fun cu => Post.pure ?_)
      refine ⟨rfl, k1, c1, hc1, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j i with h | h
      · exact none_below j h
      · rw [show j = i by omega]; exact hd
    | some addr =>
      have pda : IsPda pidB #[seedB] addr := ⟨i, hi, hd, none_below⟩
      have az := pda.size
      dsimp only
      refine Post.bind (Post.stack_pair hg hc1 hm1 hk hs ?_)
      dsimp only [writeSlice]
      refine Post.bind (Post.of_writeBytes ?_)
      refine Post.bind (Post.of_writeBytes ?_)
      refine Post.bind (Post.of_setR0 ?_)
      refine Post.pure ?_
      dsimp only
      refine Post.pure ?_
      have m1 : S1.vm.mem.bytes .stack = stk := by rw [hm1]; rfl
      obtain ⟨A, hA⟩ : ∃ A, addr.copySlice 0 stk (t + 1) addr.size = A := ⟨_, rfl⟩
      obtain ⟨B, hB⟩ : ∃ B, (ByteArray.mk #[UInt8.ofNat (255 - i)]).copySlice 0 A t
        (ByteArray.mk #[UInt8.ofNat (255 - i)]).size = B := ⟨_, rfl⟩
      have b1 : (ByteArray.mk #[UInt8.ofNat (255 - i)]).size = 1 := rfl
      have sA := copy_splice addr stk (t + 1) (by omega)
      have lA := copy_load addr stk (t + 1) (by omega) (r := 0) (n := 32) (by omega)
      rw [hA, az] at sA
      rw [hA, Nat.add_zero] at lA
      have sB := copy_splice (ByteArray.mk #[UInt8.ofNat (255 - i)]) A t (by rw [sA.size, b1]; omega)
      rw [hB, b1] at sB
      refine ⟨c1, Or.inr ⟨pidB, seedB, addr, B, p1, p2, p3, p4, pda,
        (sA.widen (by omega) (by omega)).trans (sB.widen (by omega) (by omega)), ?_, ?_⟩⟩
      · rw [sB.same _ _ (by omega), lA]
      · rw [m1, hA]
        show (S1.vm.toMachine.setMem _ |>.setMem _ |>.setReg 0 _) = _
        rw [k1, show S.vm.mem = onStack M stk from by rw [← k1]; exact hm1]
        rw [← hB]; rfl
  · rintro b S1 ⟨rfl, k1, c1, hc1, _⟩
    dsimp only
    refine Post.of_setR0 ?_
    refine ⟨c1, Or.inl ?_⟩
    show S1.vm.toMachine.setReg 0 _ = _
    rw [k1]; rfl

/-! ## `sol_get_rent_sysvar` -/

/-- The 24 bytes the syscall writes. -/
def rentBytes (r : RentSysvar) : ByteArray := r.encode ++ Bytes.zeros 7

theorem rentBytes_size (r : RentSysvar) : (rentBytes r).size = 24 := by
  have z : ∀ n, (Bytes.zeros n).size = n := fun n => Array.size_replicate
  rw [rentBytes, RentSysvar.encode_eq]
  simp [ByteArray.size_append, Bytes.le_size, z]

theorem le_mod (n v : Nat) : loadLE (Bytes.le n v) 0 n = v % 256 ^ n := by
  have e : (Bytes.zeros n).size = n := Array.size_replicate
  show loadLE (storeLE (Bytes.zeros n) 0 v n) 0 n = _
  exact loadLE_storeLE _ _ _ _ (by omega)

theorem getRent_post {cfg : MemCfg} (hg : cfg.stackGaps = false) {S : SysState} {M : Memory}
    {stk : ByteArray} (hc : S.memCfg = cfg) (hm : S.vm.mem = onStack M stk) {s a b c d : Nat}
    (hk : s + 24 ≤ stk.size) (hs : s < 2 ^ 32) :
    Post (Sys.getRent (0x200000000 + s) a b c d) S fun _ S' => S'.ctx = S.ctx ∧
      ∃ r stk', S.ctx.sysvars.rent = some r ∧ Splice s 24 stk stk' ∧
        (∀ o k, o + k ≤ 24 → loadLE stk' (s + o) k = loadLE (rentBytes r) o k) ∧
        S'.vm.toMachine = (S.vm.toMachine.setMem (onStack M stk')).setReg 0 0 := by
  unfold Sys.getRent Sys.sysvarOut
  refine Post.bind ?_
  refine Post.bind (Post.of_charge fun cu => ?_)
  refine Post.fresh (m := S.vm.toMachine) (ctx := S.ctx) (cfg := cfg) rfl rfl hc
    fun S0 k0 c0 hc => ?_
  have hm : S0.vm.mem = onStack M stk := by rw [← hm]; show S0.vm.toMachine.mem = _; rw [k0]
  refine Post.bind (Post.of_getCtx ?_)
  refine Post.ite (fun _ => Post.bind Post.throw) (fun _ => ?_)
  refine Post.ite (fun _ => Post.bind Post.throw) (fun _ => ?_)
  refine Post.bind (Post.stack_out hg (M := M) (stk := stk) hc hm hk hs fun S1 v1 c1 k1 => ?_)
  refine Post.pure ?_
  refine Post.bind (Post.of_getCtx ?_)
  cases hr : S1.ctx.sysvars.rent with
  | none => exact Post.throw
  | some r =>
    dsimp only [writeSlice]
    have z := rentBytes_size r
    have eW : r.encode ++ Bytes.zeros 7 = rentBytes r := rfl
    rw [eW]
    obtain ⟨W, hW⟩ : ∃ W, rentBytes r = W := ⟨_, rfl⟩
    rw [hW] at z ⊢
    refine Post.bind (Post.of_writeBytes ?_)
    refine Post.of_setR0 ?_
    have m1 : S1.vm.mem = onStack M stk := by rw [v1]; exact hm
    simp only [withMachine]
    rw [c1, c0]
    refine And.intro rfl ⟨r, W.copySlice 0 stk s W.size, ?_, ?_, ?_, ?_⟩
    · rw [← c0, ← c1]; exact hr
    · have t := copy_splice W stk s (by omega)
      exact ⟨t.size, fun o n h => t.same o n (by omega)⟩
    · intro o k h
      rw [hW]
      exact copy_load W stk s (by omega) (by omega)
    · show (S1.vm.toMachine.setMem _ |>.setReg 0 _) = _
      rw [v1, k0, show S.vm.mem = onStack M stk from by rw [← hm]; exact (congrArg Machine.mem k0).symm]; rfl

/-! ## `sol_memset_` on account data -/

/-- `M` with the `k` bytes at image offset `o` set to zero. -/
def wipe (M : Memory) (o k : Nat) : Memory :=
  M.setBytes (locOf M o).region ((Bytes.zeros k).copySlice 0 (M.bytes (locOf M o).region) (locOf M o).off k)

/-- The image with the `k` bytes at `o` set to zero. -/
def wipeImg (b : ByteArray) (o k : Nat) : ByteArray := (Bytes.zeros k).copySlice 0 b o k

theorem grow_input (cfg : MemCfg) (mem : Memory) {reg : InputRegion} {o k : Nat}
    (hr : mem.input[mem.inputIdx o]? = some reg) (fit : o + k ≤ reg.vaddrOffset + reg.data.size)
    (v : reg.vaddrOffset ≤ o) (ho : o < 2 ^ 32) :
    mem.growForWrite cfg (UInt64.ofNat (0x400000000 + o)) k = mem := by
  have h := (addr_parts (UInt64.ofNat (0x400000000 + o)) 4 o
    (by rw [UInt64.toNat_ofNat']; omega) ho).2
  unfold Memory.growForWrite
  split
  · rfl
  · dsimp only
    rw [h, hr]
    dsimp only
    rw [ite_eq_left (by omega)]

theorem rwin_holds (cfg : MemCfg) {M : Memory} {b : ByteArray} (stk : ByteArray) {o k : Nat}
    (h : RWin M b o k) (ho : o < 2 ^ 32) :
    Holds cfg (onStack M stk) (0x400000000 + o) k (loadLE b o k) :=
  ⟨_, rwin_translate cfg stk h ho (by rw [UInt64.toNat_ofNat']; omega), (locOf_bytes h stk).1,
    (locOf_bytes h stk).2⟩

theorem RWin.wipe {M : Memory} {b : ByteArray} {o k p w : Nat} (h : RWin M b o k)
    (hp : RWin M b p w) (hb : p + w ≤ b.size) :
    RWin (BytecodeProofs.wipe M p w) (wipeImg b p w) o k := by
  obtain ⟨rp, sp, vp, fp, bp⟩ := id hp
  have e : M.bytes (locOf M p).region = rp.data := by
    simp only [locOf, Memory.bytes, sp, Option.map_some, Option.getD_some]
  have eo : (locOf M p).off = p - rp.vaddrOffset := by
    simp only [locOf, sp, Option.map_some, Option.getD_some]
  have z : (Bytes.zeros w).size = w := Array.size_replicate
  unfold BytecodeProofs.wipe wipeImg
  rw [e, eo]
  generalize Bytes.zeros w = Z at z ⊢
  subst z
  have g1 := fun i => copy_get! Z rp.data (p - rp.vaddrOffset) i (by omega)
  have g2 := fun i => copy_get! Z b p i (by omega)
  refine h.patch hp sp (copy_size _ _ _ (by omega)) ?_ ?_ ?_
  · intro j h1 h2
    rw [g1, g2, ite_eq_left (by omega), ite_eq_left (by omega)]
    congr 1; omega
  · intro i hi; rw [g1, ite_eq_right (by omega)]
  · intro i hi; rw [g2, ite_eq_right (by omega)]

theorem memset_data {S : SysState} {M : Memory} {stk b : ByteArray}
    (hm : S.vm.mem = onStack M stk) {o k x y : Nat} (pos : k ≠ 0)
    (hw : RWin M b o k) (ho : o < 2 ^ 32) :
    Post (Sys.memset (0x400000000 + o) 0 k x y) S fun _ S' => S'.ctx = S.ctx ∧ WritableAt M o ∧
      S'.vm.toMachine = (S.vm.toMachine.setReg 0 0).setMem (onStack (wipe M o k) stk) := by
  intro a S' e
  obtain ⟨c, h⟩ := memset_post _ _ _ _ _ _ a S' e
  refine ⟨c, ?_⟩
  rcases h with ⟨h, _⟩ | ⟨l, hl, h⟩
  · exact absurd h pos
  obtain ⟨reg, slot, v, fit, _⟩ := id hw
  have g : S.vm.mem.growForWrite S.memCfg (UInt64.ofNat (0x400000000 + o)) k = S.vm.mem :=
    grow_input _ _ (reg := reg) (by rw [hm]; exact slot) fit v ho
  rw [g, g, hm] at hl
  obtain ⟨rfl, w⟩ := rwin_translate_write _ stk hw ho (by rw [UInt64.toNat_ofNat']; omega) hl
  refine ⟨w, ?_⟩
  rw [h, g, g, hm]
  have z : (ByteArray.mk (Array.replicate k (UInt8.ofNat (0 % 256)))) = Bytes.zeros k := rfl
  have zs : (Bytes.zeros k).size = k := Array.size_replicate
  rw [z, zs]; rfl

end BytecodeProofs
