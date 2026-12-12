-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Step

/-!
# Runs with syscalls

`Reaches` covers code without syscalls. `Always` covers runs with them, for
a given syscall handler: it speaks about every run from a state, finished
or not, so nothing has to be assumed about compute units or about a syscall
succeeding.
-/

namespace BytecodeProofs
open Svm

section
variable {σ : Type} {p : Program} {h : SyscallHandler σ}

/-- A run from `m`, up to any point. The list holds the keys of the syscalls
it made, in order, including one it stopped at. The last argument is the
final state if the program returned, and `none` if the run was cut off. -/
inductive Trace (p : Program) (h : SyscallHandler σ) :
    Machine → σ → List U32 → Option (Machine × σ) → Prop where
  | stop (m : Machine) (e : σ) : Trace p h m e [] none
  | exit {m m' : Machine} {e : σ} {i : Instr} :
      p.instrAt m.pc = some i → exec p m i = .exit m' → Trace p h m e [] (some (m', e))
  | next {m m₁ : Machine} {e : σ} {i : Instr} {ks : List U32} {o : Option (Machine × σ)} :
      p.instrAt m.pc = some i → exec p m i = .next m₁ → Trace p h m₁ e ks o → Trace p h m e ks o
  | tried {m m₁ : Machine} {e : σ} {i : Instr} {key : U32} :
      p.instrAt m.pc = some i → exec p m i = .syscall key m₁ → Trace p h m e [key] none
  | sys {m m₁ : Machine} {e e' : σ} {i : Instr} {key : U32} {cu : Nat} {s : VmState}
      {ks : List U32} {o : Option (Machine × σ)} :
      p.instrAt m.pc = some i → exec p m i = .syscall key m₁ →
      h key { m₁ with cu } e = .exit s e' → Trace p h s.toMachine e' ks o →
      Trace p h m e (key :: ks) o

/-- The keys of all syscalls on every run from `m` satisfy `C`, and if the
program returns, the final state satisfies `Q`. -/
def Always (p : Program) (h : SyscallHandler σ) (C : U32 → Prop) (m : Machine) (e : σ)
    (Q : Machine → σ → Prop) : Prop :=
  ∀ ks o, Trace p h m e ks o → (∀ k ∈ ks, C k) ∧ ∀ m' e', o = some (m', e') → Q m' e'

theorem step_fetch {s : VmState} {cu : Nat} {i : Instr} (hcu : s.cu = cu + 1)
    (fetch : p.instrAt s.pc = some i) : step p s = (exec p s.toMachine i).withCu s.toMachine cu := by
  unfold Program.instrAt at fetch
  unfold step
  rw [hcu]
  dsimp only
  cases hw : p.text[s.pc]? with
  | none => rw [hw] at fetch; cases fetch
  | some w =>
    rw [hw] at fetch
    have fetch : decode p.version (RawInstr.ofWord w) = some i := fetch
    simp only [fetch]

/-- Every run `Svm.run` completes is a `Trace`. -/
theorem runFuel_trace : ∀ (fuel : Nat) (s s' : VmState) (e e' : σ),
    runFuel p h fuel s e = .exit s' e' → ∃ ks, Trace p h s.toMachine e ks (some (s'.toMachine, e')) := by
  intro fuel
  induction fuel with
  | zero => intro s s' e e' hr; simp [runFuel] at hr
  | succ fuel ih =>
    intro s s' e e' hr
    cases hcu : s.cu with
    | zero => simp [runFuel, step, hcu] at hr
    | succ cu =>
      cases hi : p.instrAt s.pc with
      | none =>
        have : ∃ f s1, step p s = .fault f s1 := by
          unfold Program.instrAt at hi
          unfold step; rw [hcu]; dsimp only
          cases hw : p.text[s.pc]? with
          | none => exact ⟨_, _, rfl⟩
          | some w =>
            rw [hw] at hi
            have hi : decode p.version (RawInstr.ofWord w) = none := hi
            simp only [hi]; exact ⟨_, _, rfl⟩
        obtain ⟨f, s1, hs⟩ := this
        simp [runFuel, hs] at hr
      | some i =>
        rw [runFuel, step_fetch hcu hi] at hr
        cases he : exec p s.toMachine i with
        | next m1 =>
          rw [he] at hr
          obtain ⟨ks, t⟩ := ih _ _ _ _ hr
          exact ⟨ks, .next hi he t⟩
        | exit m1 =>
          rw [he] at hr
          simp only [ExecResult.withCu] at hr
          cases hr
          exact ⟨[], .exit hi he⟩
        | fault f => rw [he] at hr; simp [ExecResult.withCu] at hr
        | syscall key m1 =>
          rw [he] at hr
          simp only [ExecResult.withCu] at hr
          cases hh : h key { m1 with cu } e with
          | mk status s2 e2 =>
            rw [hh] at hr
            cases status with
            | error x => simp at hr
            | ok u =>
              obtain ⟨ks, t⟩ := ih _ _ _ _ hr
              exact ⟨key :: ks, .sys hi he hh t⟩

theorem run_trace {s s' : VmState} {e e' : σ} (hr : Svm.run p h s e = .exit s' e') :
    ∃ ks, Trace p h s.toMachine e ks (some (s'.toMachine, e')) := runFuel_trace _ _ _ _ _ hr

namespace Always
variable {C : U32 → Prop} {m : Machine} {e : σ} {Q : Machine → σ → Prop}

theorem mono {Q' : Machine → σ → Prop} (a : Always p h C m e Q) (i : ∀ m e, Q m e → Q' m e) :
    Always p h C m e Q' := fun ks o t => ⟨(a ks o t).1, fun m' e' x => i _ _ ((a ks o t).2 m' e' x)⟩

/-- One ordinary instruction. -/
theorem next {m₁ : Machine} {i : Instr} (fetch : p.instrAt m.pc = some i)
    (st : exec p m i = .next m₁) (a : Always p h C m₁ e Q) : Always p h C m e Q := by
  intro ks o t
  cases t with
  | stop => exact ⟨by simp, by simp⟩
  | exit hi he => rw [fetch] at hi; cases hi; rw [st] at he; cases he
  | next hi he t => rw [fetch] at hi; cases hi; rw [st] at he; cases he; exact a _ _ t
  | tried hi he => rw [fetch] at hi; cases hi; rw [st] at he; cases he
  | sys hi he => rw [fetch] at hi; cases hi; rw [st] at he; cases he

theorem of_steps {n : Nat} {m' : Machine} (s : Machine.Steps p n m m') :
    Always p h C m' e Q → Always p h C m e Q := by
  induction s with
  | refl => exact id
  | next hi he _ ih => exact fun a => next hi he (ih a)

/-- Code without syscalls, then the rest. -/
theorem of_reaches {N : Nat} {cut : Machine → Prop} (r : Reaches p N m cut)
    (k : ∀ mid, cut mid → Always p h C mid e Q) : Always p h C m e Q := by
  obtain ⟨_, _, mid, path, hc⟩ := r
  exact of_steps path (k mid hc)

theorem of_exit {m' : Machine} {i : Instr} (fetch : p.instrAt m.pc = some i)
    (st : exec p m i = .exit m') (q : Q m' e) : Always p h C m e Q := by
  intro ks o t
  cases t with
  | stop => exact ⟨by simp, by simp⟩
  | exit hi he =>
    rw [fetch] at hi; cases hi; rw [st] at he; cases he
    exact ⟨by simp, fun m' e' x => by cases x; exact q⟩
  | next hi he => rw [fetch] at hi; cases hi; rw [st] at he; cases he
  | tried hi he => rw [fetch] at hi; cases hi; rw [st] at he; cases he
  | sys hi he => rw [fetch] at hi; cases hi; rw [st] at he; cases he

/-- Code that returns from the program without a syscall. -/
theorem of_exitsIn {n : Nat} {m' : Machine} (x : ExitsIn p n m m') :
    Q m' e → Always p h C m e Q := by
  induction x with
  | exit hi he => exact of_exit hi he
  | next hi he _ ih => exact fun q => next hi he (ih q)

/-- A syscall: the rest has to hold for whatever the handler may leave when
it succeeds. -/
theorem of_syscall {m₁ : Machine} {i : Instr} {key : U32} (fetch : p.instrAt m.pc = some i)
    (st : exec p m i = .syscall key m₁) (c : C key)
    (k : ∀ cu s e', h key { m₁ with cu } e = .exit s e' → Always p h C s.toMachine e' Q) :
    Always p h C m e Q := by
  intro ks o t
  cases t with
  | stop => exact ⟨by simp, by simp⟩
  | exit hi he => rw [fetch] at hi; cases hi; rw [st] at he; cases he
  | next hi he => rw [fetch] at hi; cases hi; rw [st] at he; cases he
  | tried hi he =>
    rw [fetch] at hi; cases hi; rw [st] at he; cases he
    exact ⟨by simpa using c, by simp⟩
  | sys hi he hh t =>
    rw [fetch] at hi; cases hi; rw [st] at he; cases he
    obtain ⟨a, b⟩ := k _ _ _ hh _ _ t
    refine ⟨fun x hx => ?_, b⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact c
    · exact a x hx

/-- What `Always` says about `Svm.run`. -/
theorem run {s s' : VmState} {e' : σ} (a : Always p h C s.toMachine e Q)
    (hr : Svm.run p h s e = .exit s' e') : Q s'.toMachine e' := by
  obtain ⟨ks, t⟩ := run_trace hr
  exact (a _ _ t).2 _ _ rfl

end Always
end

/-- A syscall instruction. -/
theorem exec_syscall {p : Program} {m : Machine} {key : U32} (hv : p.version = .v3)
    (hk : p.isSyscall key = true) : exec p m (.call 0 key) = .syscall key m.advance := by
  simp [exec, hv, SbpfVersion.staticSyscalls, SbpfVersion.geV3, hk]

end BytecodeProofs
