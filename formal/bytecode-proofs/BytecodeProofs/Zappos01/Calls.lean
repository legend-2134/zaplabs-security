-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Syscall
import BytecodeProofs.Run
import BytecodeProofs.Zappos01.Mul

/-!
# ZAPPOS01 runs under lean-svm's real syscall handler

`Runs` is `Always` for the handler the runtime model itself installs, with
the five syscalls `SettleSolToOwner` uses. The CPI syscalls are not among
them, so every `Runs` statement also says: no CPI.
-/

namespace BytecodeProofs.Zappos01
open Svm Svm.Sys

/-- `sol_memcmp_`, `sol_try_find_program_address`, `sol_get_rent_sysvar`,
`sol_memset_` and `abort`. -/
def allowedKeys : List U32 := [1608310321, 1213221432, 3211888886, 930151202, 3069975057]

/-- The names behind `allowedKeys`, under every feature set. -/
theorem key_names (f : FeatureSet) :
    syscallByKey f false (UInt32.ofNat (1608310321 : U32).toNat) = some "sol_memcmp_" ∧
    syscallByKey f false (UInt32.ofNat (1213221432 : U32).toNat) = some "sol_try_find_program_address" ∧
    syscallByKey f false (UInt32.ofNat (3211888886 : U32).toNat) = some "sol_get_rent_sysvar" ∧
    syscallByKey f false (UInt32.ofNat (930151202 : U32).toNat) = some "sol_memset_" ∧
    syscallByKey f false (UInt32.ofNat (3069975057 : U32).toNat) = some "abort" ∧
    syscallByKey f false (UInt32.ofNat (2720767109 : U32).toNat) = some "sol_invoke_signed_c" := by
  unfold syscallByKey registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

section
variable (f : FeatureSet) (invoke : Invoker)

/-- Every run from `m` makes only the syscalls in `allowedKeys`, and if the
program returns, `Q` holds. -/
abbrev Runs (m : Machine) (e : InvokeCtx) (Q : Machine → InvokeCtx → Prop) : Prop :=
  Always (prog f) (syscallHandler f (prog f).memCfg invoke) (· ∈ allowedKeys) m e Q

/-- One syscall: its effect `R`, then the rest. -/
theorem run_syscall {m : Machine} {e : InvokeCtx} {Q : Machine → InvokeCtx → Prop} {pc : Nat}
    {key : U32} {name : String} {sc : Syscall} (hpc : m.pc = pc)
    (hi : (prog f).instrAt pc = some (.call 0 key))
    (hn : syscallByKey f false (UInt32.ofNat key.toNat) = some name)
    (ht : Sys.byName? invoke name = some sc) (c : key ∈ allowedKeys)
    {R : Unit → SysState → Prop}
    (post : ∀ S : SysState, S.vm.toMachine = m.advance → S.ctx = e → S.memCfg = (prog f).memCfg →
      Post (sc (m.getReg 1).toNat (m.getReg 2).toNat (m.getReg 3).toNat (m.getReg 4).toNat
        (m.getReg 5).toNat) S R)
    (k : ∀ S : SysState, R () S → Runs f invoke S.vm.toMachine S.ctx Q) : Runs f invoke m e Q := by
  have known : (prog f).isSyscall key = true := by
    unfold syscallByKey at hn
    have h1 := List.mem_of_find?_eq_some hn
    have h2 := List.find?_some hn
    show ((registeredSyscalls f false).map symbolKey).contains (UInt32.ofNat key.toNat) = true
    rw [List.contains_iff_mem]
    exact List.mem_map.mpr ⟨name, h1, eq_of_beq h2⟩
  refine Always.of_syscall (by rw [hpc]; exact hi) (exec_syscall (version f) known) c ?_
  intro cu s e' hh
  obtain ⟨h1, h2, h3⟩ := syscallHandler_ok' hn ht hh
  rw [h2, h3]
  refine k _ (post { vm := { m.advance with cu }, ctx := e, memCfg := (prog f).memCfg } rfl rfl rfl () _ ?_)
  exact Prod.ext h1 rfl

/-- The machine after a syscall that returned `v`, at `pc`, with memory `mem`. -/
structure Sysret (pc : Nat) (m : Machine) (v : U64) (mem : Memory) (m' : Machine) : Prop where
  pc : m'.pc = pc
  frames : m'.frames = m.frames
  r0 : m'.getReg 0 = v
  regs : ∀ r : Reg, r ≠ 0 → m'.getReg r = m.getReg r
  mem : m'.mem = mem

theorem sysret_of {m m' : Machine} {v : U64} {mem : Memory} {pc nx : Nat} (hpc : m.pc = pc)
    (h : m' = (m.advance.setReg 0 v).setMem mem) (hn : pc + 1 = nx := by rfl) :
    Sysret nx m v mem m' := by
  subst h
  refine ⟨by simp [sbpf, hpc, hn], by simp [sbpf], by simp [sbpf], fun r hr => ?_, by simp [sbpf]⟩
  show (m.advance.setReg 0 v).getReg r = m.getReg r
  rw [Machine.getReg_setReg_ne _ _ (Ne.symm hr)]; rfl

theorem run_memcmp {m : Machine} {e : InvokeCtx} {Q : Machine → InvokeCtx → Prop} {M : Memory}
    {stk : ByteArray} {s x y : Nat} (hpc : m.pc = 4237) (hm : m.mem = onStack M stk)
    (h1 : Holds (prog f).memCfg (onStack M stk) (m.getReg 1).toNat 32 x)
    (h2 : Holds (prog f).memCfg (onStack M stk) (m.getReg 2).toNat 32 y)
    (h3 : (m.getReg 3).toNat = 32) (h4 : (m.getReg 4).toNat = 0x200000000 + s)
    (hk : s + 4 ≤ stk.size) (hs : s < 2 ^ 32)
    (k : ∀ m' stk', Splice s 4 stk stk' → (loadLE stk' s 4 = 0 ↔ x = y) →
      Sysret 4238 m 0 (onStack M stk') m' → Runs f invoke m' e Q) : Runs f invoke m e Q := by
  refine run_syscall f invoke hpc (i4237 f) (key_names f).1 (sc := Sys.memcmp) rfl (by decide)
    (R := fun _ S' => S'.ctx = e ∧ ∃ stk', Splice s 4 stk stk' ∧ (loadLE stk' s 4 = 0 ↔ x = y) ∧
      S'.vm.toMachine = (m.advance.setReg 0 0).setMem (onStack M stk')) ?_ ?_
  · intro S e1 e2 e3
    rw [h3, h4]
    have p := memcmp_post (gaps f) (S := S) (M := M) (stk := stk) e3 (by rw [e1]; exact hm) h1 h2 hk hs
      (z := (m.getReg 5).toNat)
    rw [e1, e2] at p; exact p
  · rintro S ⟨e1, stk', a, b, c⟩
    rw [e1]; exact k _ stk' a b (sysret_of hpc c)

theorem run_find_pda {m : Machine} {e : InvokeCtx} {Q : Machine → InvokeCtx → Prop} {M : Memory}
    {stk : ByteArray} {t sp sl sv pid : Nat} (hpc : m.pc = 3824) (hm : m.mem = onStack M stk)
    (h1 : Holds (prog f).memCfg (onStack M stk) (m.getReg 1).toNat 16 (sp + 256 ^ 8 * sl))
    (h2 : (m.getReg 2).toNat = 1) (hsp : sp < 256 ^ 8) (hl : sl ≠ 0)
    (hv : Holds (prog f).memCfg (onStack M stk) sp sl sv)
    (h3 : Holds (prog f).memCfg (onStack M stk) (m.getReg 3).toNat 32 pid)
    (h4 : (m.getReg 4).toNat = 0x200000000 + (t + 1)) (h5 : (m.getReg 5).toNat = 0x200000000 + t)
    (hk : t + 33 ≤ stk.size) (hs : t + 33 ≤ 2 ^ 32)
    (none : ∀ m', Sysret 3825 m 1 (onStack M stk) m' → Runs f invoke m' e Q)
    (some : ∀ m' stk' pidB seedB addr, pidB.size = 32 → loadLE pidB 0 32 = pid → seedB.size = sl →
      loadLE seedB 0 sl = sv → IsPda pidB #[seedB] addr → Splice t 33 stk stk' →
      loadLE stk' (t + 1) 32 = loadLE addr 0 32 → Sysret 3825 m 0 (onStack M stk') m' →
      Runs f invoke m' e Q) : Runs f invoke m e Q := by
  refine run_syscall f invoke hpc (i3824 f) (key_names f).2.1 (sc := Sys.tryFindProgramAddress) rfl
    (by decide) (R := fun _ S' => S'.ctx = e ∧ (S'.vm.toMachine = m.advance.setReg 0 1 ∨
        ∃ pidB seedB addr stk', pidB.size = 32 ∧ loadLE pidB 0 32 = pid ∧ seedB.size = sl ∧
          loadLE seedB 0 sl = sv ∧ IsPda pidB #[seedB] addr ∧ Splice t 33 stk stk' ∧
          loadLE stk' (t + 1) 32 = loadLE addr 0 32 ∧
          S'.vm.toMachine = (m.advance.setMem (onStack M stk')).setReg 0 0)) ?_ ?_
  · intro S e1 e2 e3
    rw [h2, h4, h5]
    have p := tryFind_post (gaps f) (S := S) (M := M) (stk := stk) e3 (by rw [e1]; exact hm) h1 hsp hl hv
      h3 hk hs
    rw [e1, e2] at p; exact p
  · rintro S ⟨e1, h⟩
    rw [e1]
    rcases h with h | ⟨pidB, seedB, addr, stk', a1, a2, a3, a4, a5, a6, a7, h⟩
    · exact none _ (sysret_of hpc (by rw [h, ← hm]; rfl))
    · exact some _ stk' pidB seedB addr a1 a2 a3 a4 a5 a6 a7 (sysret_of hpc (by rw [h]; rfl))

theorem run_rent {m : Machine} {e : InvokeCtx} {Q : Machine → InvokeCtx → Prop} {M : Memory}
    {stk : ByteArray} {s : Nat} (hpc : m.pc = 4200) (hm : m.mem = onStack M stk)
    (h1 : (m.getReg 1).toNat = 0x200000000 + s) (hk : s + 24 ≤ stk.size) (hs : s < 2 ^ 32)
    (k : ∀ m' r stk', e.sysvars.rent = some r → Splice s 24 stk stk' →
      (∀ o n, o + n ≤ 24 → loadLE stk' (s + o) n = loadLE (rentBytes r) o n) →
      Sysret 4201 m 0 (onStack M stk') m' → Runs f invoke m' e Q) : Runs f invoke m e Q := by
  refine run_syscall f invoke hpc (i4200 f) (key_names f).2.2.1 (sc := Sys.getRent) rfl (by decide)
    (R := fun _ S' => S'.ctx = e ∧ ∃ r stk', e.sysvars.rent = some r ∧ Splice s 24 stk stk' ∧
        (∀ o n, o + n ≤ 24 → loadLE stk' (s + o) n = loadLE (rentBytes r) o n) ∧
        S'.vm.toMachine = (m.advance.setMem (onStack M stk')).setReg 0 0) ?_ ?_
  · intro S e1 e2 e3
    rw [h1]
    have p := getRent_post (gaps f) (S := S) (M := M) (stk := stk) e3 (by rw [e1]; exact hm) hk hs
      (a := (m.getReg 2).toNat) (b := (m.getReg 3).toNat) (c := (m.getReg 4).toNat)
      (d := (m.getReg 5).toNat)
    rw [e1, e2] at p; exact p
  · rintro S ⟨e1, r, stk', a, b, c, h⟩
    rw [e1]; exact k _ r stk' a b c (sysret_of hpc (by rw [h]; rfl))

theorem run_memset {m : Machine} {e : InvokeCtx} {Q : Machine → InvokeCtx → Prop} {M : Memory}
    {stk b : ByteArray} {o n : Nat} (hpc : m.pc = 4248) (hm : m.mem = onStack M stk)
    (h1 : (m.getReg 1).toNat = 0x400000000 + o) (h2 : (m.getReg 2).toNat = 0)
    (h3 : (m.getReg 3).toNat = n) (pos : n ≠ 0) (hw : RWin M b o n) (ho : o < 2 ^ 32)
    (k : ∀ m', WritableAt M o → Sysret 4249 m 0 (onStack (wipe M o n) stk) m' →
      Runs f invoke m' e Q) : Runs f invoke m e Q := by
  refine run_syscall f invoke hpc (i4248 f) (key_names f).2.2.2.1 (sc := Sys.memset) rfl (by decide)
    (R := fun _ S' => S'.ctx = e ∧ WritableAt M o ∧
      S'.vm.toMachine = (m.advance.setReg 0 0).setMem (onStack (wipe M o n) stk)) ?_ ?_
  · intro S e1 e2 _
    rw [h1, h2, h3]
    have p := memset_data (S := S) (M := M) (stk := stk) (b := b) (by rw [e1]; exact hm) pos hw ho
      (x := (m.getReg 4).toNat) (y := (m.getReg 5).toNat)
    rw [e1, e2] at p; exact p
  · rintro S ⟨e1, w, h⟩
    rw [e1]; exact k _ w (sysret_of hpc h)

/-- `abort` (pc 4132) never returns. -/
theorem run_abort {m : Machine} {e : InvokeCtx} {Q : Machine → InvokeCtx → Prop}
    (hpc : m.pc = 4132) : Runs f invoke m e Q := by
  refine run_syscall f invoke hpc (i4132 f) (key_names f).2.2.2.2.1 (sc := Sys.abort) rfl (by decide)
    (R := fun _ _ => False) ?_ ?_
  · intro S _ _ _; exact Post.throw
  · intro S h; exact h.elim

end

/-! ## Arguments that callees can rely on -/

/-- The `k` bytes at address `a` spell `x`, whatever callees above stack
offset `F` do to their own frames. -/
def Src (cfg : MemCfg) (M : Memory) (stk : ByteArray) (F a k x : Nat) : Prop :=
  ∀ stk', Below F stk stk' → Holds cfg (onStack M stk') a k x

/-- Equal 8-byte words, equal 32-byte strings. -/
theorem words32 {a b : ByteArray} {x y : Nat} (h0 : loadLE a x 8 = loadLE b y 8)
    (h1 : loadLE a (x + 8) 8 = loadLE b (y + 8) 8) (h2 : loadLE a (x + 16) 8 = loadLE b (y + 16) 8)
    (h3 : loadLE a (x + 24) 8 = loadLE b (y + 24) 8) : loadLE a x 32 = loadLE b y 32 := by
  apply loadLE_congr
  intro j hj
  by_cases c0 : j < 8
  · exact loadLE_inj h0 j c0
  by_cases c1 : j < 16
  · have := loadLE_inj h1 (j - 8) (by omega)
    rwa [show x + 8 + (j - 8) = x + j by omega, show y + 8 + (j - 8) = y + j by omega] at this
  by_cases c2 : j < 24
  · have := loadLE_inj h2 (j - 16) (by omega)
    rwa [show x + 16 + (j - 16) = x + j by omega, show y + 16 + (j - 16) = y + j by omega] at this
  · have := loadLE_inj h3 (j - 24) (by omega)
    rwa [show x + 24 + (j - 24) = x + j by omega, show y + 24 + (j - 24) = y + j by omega] at this

theorem Src.stack {cfg : MemCfg} (hg : cfg.stackGaps = false) {M : Memory} {stk : ByteArray}
    {F s k : Nat} (h : s + k ≤ F) (hF : F ≤ stk.size) (hs : s < 2 ^ 32) :
    Src cfg M stk F (0x200000000 + s) k (loadLE stk s k) := by
  intro stk' b
  rw [← b.2 s k h]
  exact stack_holds cfg hg M stk' (by rw [b.1]; omega) hs

theorem Src.data {cfg : MemCfg} {M : Memory} {b stk : ByteArray} {F o k : Nat}
    (h : RWin M b o k) (ho : o < 2 ^ 32) : Src cfg M stk F (0x400000000 + o) k (loadLE b o k) :=
  fun stk' _ => rwin_holds cfg stk' h ho

theorem Src.below {cfg : MemCfg} {M : Memory} {stk stk' : ByteArray} {F G a k x : Nat}
    (h : Src cfg M stk F a k x) (b : Below F stk stk') (le : F ≤ G) : Src cfg M stk' G a k x :=
  fun s c => h s (b.trans (c.mono le))

/-- The program's constants are mapped. -/
def Constants (M : Memory) : Prop := M.rodata = loaded.image.extract 0 loaded.rodataSz

theorem Src.const {f : FeatureSet} {M : Memory} {stk : ByteArray} {F a k x : Nat} (h : Constants M)
    (hk : a + k ≤ 376) (pos : 0 < k) (hx : elfNat / 256 ^ (232 + a) % 256 ^ k = x) :
    Src (prog f).memCfg M stk F a k x := by
  intro stk' _
  have e : M.rodata = (natByteArray 44120 elfNat).extract 232 (232 + 376) := by
    rw [h, image_eq]
    show ByteArray.extract _ 0 376 = _
    rw [ByteArray.extract_extract, show 232 + 0 = 232 from rfl,
      show min (232 + 376) (232 + 376 + 43224) = 232 + 376 from rfl]
  have z : M.rodata.size = 376 := by
    rw [e, ByteArray.size_extract, natByteArray_size]; decide
  obtain ⟨h1, h2⟩ := addr_parts (UInt64.ofNat a) 0 a (by rw [UInt64.toNat_ofNat']; omega) (by omega)
  refine ⟨⟨.rodata, a⟩, ?_, ?_, ?_⟩
  · have lo : (prog f).memCfg.lowerRodata = true := rfl
    simp only [Memory.translate, h1, h2, lo]
    simp [onStack, z]; omega
  · show a + k ≤ M.rodata.size; omega
  · show loadLE M.rodata a k = x
    rw [e, loadLE_extract_natByteArray _ _ _ _ _ _ (by decide) (by omega), hx]

/-- `stk'` is `stk` except for `[G, G+w)` and the callee frames from `F` up. -/
structure Kept (G w F : Nat) (stk stk' : ByteArray) : Prop where
  size : stk'.size = stk.size
  same : ∀ s k, s + k ≤ F → (s + k ≤ G ∨ G + w ≤ s) → loadLE stk' s k = loadLE stk s k

theorem Kept.of_below {G w F : Nat} {a b : ByteArray} (h : Below F a b) : Kept G w F a b :=
  ⟨h.1, fun s k hk _ => h.2 s k hk⟩

theorem Kept.refl (G w F : Nat) (a : ByteArray) : Kept G w F a a := .of_below (Below.refl _ _)

theorem Kept.trans {G w F : Nat} {a b c : ByteArray} (h : Kept G w F a b) (g : Kept G w F b c) :
    Kept G w F a c :=
  ⟨g.size.trans h.size, fun s k hk hs => (g.same s k hk hs).trans (h.same s k hk hs)⟩

theorem Kept.store {G w F : Nat} {a b : ByteArray} (h : Kept G w F a b) {s : Nat} (v k : Nat)
    (hs : F ≤ s ∨ G ≤ s ∧ s + k ≤ G + w) : Kept G w F a (storeLE b s v k) :=
  ⟨by simp [h.size], fun r j hr hj => by
    rw [loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega)]; exact h.same r j hr hj⟩

/-- Seen from the owner of the buffer, nothing below it changed. -/
theorem Kept.below {G w F : Nat} {a b : ByteArray} (h : Kept G w F a b) (le : G ≤ F) : Below G a b :=
  ⟨h.size, fun s k hk => h.same s k (by omega) (Or.inl hk)⟩

theorem Src.kept {cfg : MemCfg} {M : Memory} {stk stk' : ByteArray} {G w F a k x : Nat}
    (h : Src cfg M stk G a k x) (b : Kept G w F stk stk') (le : G ≤ F) : Src cfg M stk' F a k x :=
  h.below (b.below le) le

/-- Back in the caller with memory `mem`: saved registers restored. -/
structure Back (fr : Frame) (rest : List Frame) (mem : Memory) (m : Machine) : Prop where
  pc : m.pc = fr.pc + 1
  frames : m.frames = rest
  r6 : m.getReg 6 = fr.r6
  r7 : m.getReg 7 = fr.r7
  r8 : m.getReg 8 = fr.r8
  r9 : m.getReg 9 = fr.r9
  r10 : m.getReg 10 = fr.r10
  mem : m.mem = mem

/-- Frames and the frame pointer after `Always.call`. -/
theorem called_of_call {m : Machine} {M : Memory} {stk : ByteArray} {pc t F : Nat}
    {rest : List Frame} (hf : m.frames = rest) (hm : m.mem = onStack M stk)
    (h10 : (m.getReg 10).toNat = 0x200000000 + F) (hF : F < 2 ^ 32) :
    Called t F (frameOf m pc) rest M stk (((m.setFrames (frameOf m pc :: m.frames)).setReg 10
      (m.getReg 10 + 4096)).setPc t) := by
  refine ⟨by simp [sbpf], by simp [sbpf, hf], ?_, by simp [sbpf, hm]⟩
  simp only [sbpf]
  rw [UInt64.toNat_add, h10]
  simp only [UInt64.reduceToNat]; omega

open Lean in
/-- The internal call at pc `N` to pc `T`. -/
macro "rcall " n:num t:num : tactic => do
  let i := mkIdent (Name.mkSimple s!"i{n.getNat}")
  let hpc := mkIdent `hpc
  let f := mkIdent `f
  let ts := mkIdent `text_size
  let vr := mkIdent `version
  `(tactic| refine Always.call (pc := $n) (t := $t) ($vr $f) (by simp [sbpf, $hpc:ident]) ($i $f)
      (by decide) ($ts $f (by decide)) ?_)

/-! ## Account records, as the checks read them -/

/-- Address, owning program and data length of the record at `r`. -/
abbrev keyAt (b : ByteArray) (r : Nat) : Nat := loadLE b (r + 8) 32
abbrev ownerAt (b : ByteArray) (r : Nat) : Nat := loadLE b (r + 40) 32
abbrev lenAt (b : ByteArray) (r : Nat) : Nat := u64At b (r + 80)

/-- `caller` is one of the three keeper keys in the config data at `d`, and
not the all-zero key (an unset slot). -/
def Keeper (b : ByteArray) (d caller : Nat) : Prop :=
  caller ≠ 0 ∧ (caller = loadLE b (d + 40) 32 ∨ caller = loadLE b (d + 72) 32 ∨
    caller = loadLE b (d + 104) 32)

instance (b : ByteArray) (d c : Nat) : Decidable (Keeper b d c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `key` is the program address of the seed `"cfg"` under the program id
`pid` (both as 32-byte numbers). -/
def CfgPda (pid key : Nat) : Prop :=
  ∃ pidB seedB addr, pidB.size = 32 ∧ loadLE pidB 0 32 = pid ∧ seedB.size = 3 ∧
    loadLE seedB 0 3 = 0x676663 ∧ IsPda pidB #[seedB] addr ∧ loadLE addr 0 32 = key

end BytecodeProofs.Zappos01
