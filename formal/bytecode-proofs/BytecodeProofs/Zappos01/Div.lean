-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Zappos01.Mul
import BytecodeProofs.Zappos01.Handlers

/-!
# `__udivti3` (pc 4326) and its worker `__udivmodti4` (pc 4336)

`(r1, r2) / (r3, r4)` as 128-bit words, returned in `(r0, r1)`.
`div_spec` covers every 128-bit numerator and every divisor `d` with
`0 < d < 2^32`; the fee formula divides by 10000. On that domain the
worker has no loop: it counts leading zeros and then takes one of three
paths (quotient 0 or 1, one 64-bit division, or three 32-bit digits).
-/

namespace BytecodeProofs.Zappos01
open Svm

/-- Inside the worker. `F` is the wrapper's frame; the worker's own frame
starts at `F + 4096`, and its first slot holds the divisor's high word, 0. -/
structure Dv (F : Nat) (fr : Frame) (rest : List Frame) (M : Memory) (stk : ByteArray)
    (l h d : U64) (pc : Nat) (m : Machine) : Prop where
  pc : m.pc = pc
  frames : m.frames = fr :: rest
  r10 : (m.getReg 10).toNat = 0x200000000 + (F + 8192)
  r1 : (m.getReg 1).toNat = 0x200000000 + F
  r2 : m.getReg 2 = l
  r4 : m.getReg 4 = d
  r9 : m.getReg 9 = h
  mem : ∃ s, m.mem = onStack M s ∧ Below F stk s ∧ slot s (F + 4096) = 0

section
variable (f : FeatureSet) {F : Nat} {fr : Frame} {rest : List Frame} {M : Memory}
  {stk : ByteArray} {l h d : U64}

/-- pc 4336 to 4363: masks, and the divisor with its top bit smeared down. -/
theorem div_a {m : Machine} (hpc : m.pc = 4336) (hfr : m.frames = fr :: rest)
    (hr10 : (m.getReg 10).toNat = 0x200000000 + (F + 8192))
    (hr1 : (m.getReg 1).toNat = 0x200000000 + F) (hmem : m.mem = onStack M stk)
    (h5 : m.getReg 5 = 0) (hF : F + 8192 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32) :
    Reaches (prog f) 25 m fun m' =>
      Dv F fr rest M stk (m.getReg 2) (m.getReg 3) (m.getReg 4) 4364 m' ∧
      m'.getReg 3 = 0x5555555555555555 ∧ m'.getReg 0 = 0x3333333333333333 ∧
      m'.getReg 8 = 0x0f0f0f0f0f0f0f0f ∧ m'.getReg 6 = U128.smear (m.getReg 4) := by
  have h5' : (m.getReg 5).toNat = 0 := by rw [h5]; rfl
  xalu 4336
  xlddw 4337 4338 0x5555555555555555
  xlddw 4339 4340 0x3333333333333333
  xlddw 4341 4342 0x0f0f0f0f0f0f0f0f
  refine step_stack_store (gaps f) (s := F + 4096) (pc := 4343) (M := M) (stk := stk)
    (by simp [sbpf, hpc]) (i4343 f) (by simp [sbpf, hmem]) (by omega) hz (by uint_omega) ?_
  xjf 4344
  xalus 4345 4346 4347 4348 4349 4350 4351 4352 4353 4354 4355 4356 4357 4358 4359 4360 4361 4362 4363
  apply Reaches.done
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    case mem =>
      refine ⟨storeLE stk (F + 4096) (m.getReg 5).toNat 8, by simp [sbpf, Operand.sx],
        (Below.refl F stk).store _ _ (by omega), ?_⟩
      rw [slot_store_same _ _ _ (by omega), h5]
    all_goals simp [sbpf, Operand.sx, hpc, hfr, hr10, hr1]
  all_goals simp [sbpf, U128.smear]

set_option hygiene false in
/-- `Dv` after a block that only computes: the named facts of the block's
start state still hold. -/
macro "dv_frame" : tactic => `(tactic| (
  constructor
  case mem => exact ⟨s, by simp only [sbpf]; exact hmem, hb, hs⟩
  all_goals simp [sbpf, hpc, hfr, hr10, hr1, hr2, hr4, hr9]))

/-- pc 4364 to 4381: `r3 = clz d`. -/
theorem div_b0 {m : Machine} {k5 k3 kf : U64} (st : Dv F fr rest M stk l h d 4364 m)
    (h3 : m.getReg 3 = k5) (h0 : m.getReg 0 = k3)
    (h8 : m.getReg 8 = kf) (h6 : m.getReg 6 = U128.smear d) :
    Reaches (prog f) 17 m fun m' => Dv F fr rest M stk l h d 4382 m' ∧
      m'.getReg 3 = U128.zerosWith k5 k3 kf 0x0101010101010101 (U128.smear d) := by
  obtain ⟨k1, hk⟩ : ∃ k : U64, 0x0101010101010101 = k := ⟨_, rfl⟩
  rw [hk]
  obtain ⟨hpc, hfr, hr10, hr1, hr2, hr4, hr9, s, hmem, hb, hs⟩ := st
  xalus 4364 4365 4366 4367 4368 4369 4370 4371 4372 4373 4374 4375 4376 4377
  refine step_lddw (v := k1) (pc := 4378) (by simp [sbpf, hpc]) (i4378 f) (w4379 f)
    (by rw [← hk]; decide +kernel) ?_
  xalus 4380 4381
  apply Reaches.done
  refine ⟨by dv_frame, ?_⟩
  simp [sbpf, h3, h0, h8, h6, U128.zerosWith]

/-- pc 4364 to 4382: `r3 = clz d + 64`. -/
theorem div_b {m : Machine} (st : Dv F fr rest M stk l h d 4364 m)
    (h3 : m.getReg 3 = 0x5555555555555555) (h0 : m.getReg 0 = 0x3333333333333333)
    (h8 : m.getReg 8 = 0x0f0f0f0f0f0f0f0f) (h6 : m.getReg 6 = U128.smear d) :
    Reaches (prog f) 18 m fun m' => Dv F fr rest M stk l h d 4383 m' ∧
      m'.getReg 3 = U128.clz d + 64 := by
  refine (div_b0 f st h3 h0 h8 h6).bind (b := 1) ?_ (by decide)
  rintro m1 ⟨⟨hpc, hfr, hr10, hr1, hr2, hr4, hr9, s, hmem, hb, hs⟩, e⟩
  have e : m1.getReg 3 = U128.clz d := e
  generalize U128.clz d = n at *
  xalu 4382
  apply Reaches.done
  refine ⟨by dv_frame, ?_⟩
  simp [sbpf, e]

/-- What pc 4511 gets in r7: the leading-zero count of the numerator. -/
def NumClz (l h n : U64) : Prop :=
  (h ≠ 0 ∧ n = U128.clz h) ∨ (h = 0 ∧ l ≠ 0 ∧ n = U128.clz l + 64) ∨ (h = 0 ∧ l = 0 ∧ n = 128)

/-- pc 4393 to 4411. -/
theorem div_l1 {m : Machine} (st : Dv F fr rest M stk l h d 4393 m) :
    Reaches (prog f) 19 m fun m' => Dv F fr rest M stk l h d 4412 m' ∧
      m'.getReg 3 = m.getReg 3 ∧ m'.getReg 6 = m.getReg 6 ∧ m'.getReg 0 = m.getReg 0 ∧
      m'.getReg 5 = m.getReg 5 ∧ m'.getReg 8 = U128.smear l := by
  obtain ⟨hpc, hfr, hr10, hr1, hr2, hr4, hr9, s, hmem, hb, hs⟩ := st
  xalus 4393 4394 4395 4396 4397 4398 4399 4400 4401 4402 4403 4404 4405 4406 4407 4408 4409 4410 4411
  apply Reaches.done
  refine ⟨by dv_frame, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [sbpf, hr2, U128.smear]

/-- pc 4412 to 4429. -/
theorem div_l2a {m : Machine} {k5 k3 kf : U64} (st : Dv F fr rest M stk l h d 4412 m)
    (h6 : m.getReg 6 = k5) (h0 : m.getReg 0 = k3)
    (h5 : m.getReg 5 = kf) (h8 : m.getReg 8 = U128.smear l) :
    Reaches (prog f) 17 m fun m' => Dv F fr rest M stk l h d 4430 m' ∧
      m'.getReg 3 = m.getReg 3 ∧ m'.getReg 7 = U128.zerosWith k5 k3 kf 0x0101010101010101 (U128.smear l) := by
  obtain ⟨k1, hk⟩ : ∃ k : U64, 0x0101010101010101 = k := ⟨_, rfl⟩
  rw [hk]
  obtain ⟨hpc, hfr, hr10, hr1, hr2, hr4, hr9, s, hmem, hb, hs⟩ := st
  xalus 4412 4413 4414 4415 4416 4417 4418 4419 4420 4421 4422 4423 4424 4425
  refine step_lddw (v := k1) (pc := 4426) (by simp [sbpf, hpc]) (i4426 f) (w4427 f)
    (by rw [← hk]; decide +kernel) ?_
  xalus 4428 4429
  apply Reaches.done
  refine ⟨by dv_frame, by simp [sbpf], ?_⟩
  simp [sbpf, h6, h0, h5, h8, U128.zerosWith]

/-- pc 4412 to 4431. -/
theorem div_l2 {m : Machine} (st : Dv F fr rest M stk l h d 4412 m)
    (h6 : m.getReg 6 = 0x5555555555555555) (h0 : m.getReg 0 = 0x3333333333333333)
    (h5 : m.getReg 5 = 0x0f0f0f0f0f0f0f0f) (h8 : m.getReg 8 = U128.smear l) :
    Reaches (prog f) 19 m fun m' => Dv F fr rest M stk l h d 4511 m' ∧
      m'.getReg 3 = m.getReg 3 ∧ m'.getReg 7 = U128.clz l + 64 := by
  refine (div_l2a f st h6 h0 h5 h8).bind (b := 2) ?_ (by decide)
  rintro m1 ⟨⟨hpc, hfr, hr10, hr1, hr2, hr4, hr9, s, hmem, hb, hs⟩, e3, e7⟩
  have e7 : m1.getReg 7 = U128.clz l := e7
  generalize U128.clz l = n at *
  xalu 4430
  xja 4431 4511
  apply Reaches.done
  refine ⟨by dv_frame, by simp [sbpf, e3], ?_⟩
  simp [sbpf, e7]

/-- pc 4474 to 4492. -/
theorem div_h1 {m : Machine} (st : Dv F fr rest M stk l h d 4474 m) :
    Reaches (prog f) 19 m fun m' => Dv F fr rest M stk l h d 4493 m' ∧
      m'.getReg 3 = m.getReg 3 ∧ m'.getReg 6 = m.getReg 6 ∧ m'.getReg 0 = m.getReg 0 ∧
      m'.getReg 5 = m.getReg 5 ∧ m'.getReg 8 = U128.smear h := by
  obtain ⟨hpc, hfr, hr10, hr1, hr2, hr4, hr9, s, hmem, hb, hs⟩ := st
  xalus 4474 4475 4476 4477 4478 4479 4480 4481 4482 4483 4484 4485 4486 4487 4488 4489 4490 4491 4492
  apply Reaches.done
  refine ⟨by dv_frame, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [sbpf, hr9, U128.smear]

/-- pc 4493 to 4510. -/
theorem div_h2 {m : Machine} {k5 k3 kf : U64} (st : Dv F fr rest M stk l h d 4493 m)
    (h6 : m.getReg 6 = k5) (h0 : m.getReg 0 = k3)
    (h5 : m.getReg 5 = kf) (h8 : m.getReg 8 = U128.smear h) :
    Reaches (prog f) 17 m fun m' => Dv F fr rest M stk l h d 4511 m' ∧
      m'.getReg 3 = m.getReg 3 ∧ m'.getReg 7 = U128.zerosWith k5 k3 kf 0x0101010101010101 (U128.smear h) := by
  obtain ⟨k1, hk⟩ : ∃ k : U64, 0x0101010101010101 = k := ⟨_, rfl⟩
  rw [hk]
  obtain ⟨hpc, hfr, hr10, hr1, hr2, hr4, hr9, s, hmem, hb, hs⟩ := st
  xalus 4493 4494 4495 4496 4497 4498 4499 4500 4501 4502 4503 4504 4505 4506
  refine step_lddw (v := k1) (pc := 4507) (by simp [sbpf, hpc]) (i4507 f) (w4508 f)
    (by rw [← hk]; decide +kernel) ?_
  xalus 4509 4510
  apply Reaches.done
  refine ⟨by dv_frame, by simp [sbpf], ?_⟩
  simp [sbpf, h6, h0, h5, h8, U128.zerosWith]

theorem or_eq_zero {a b : U64} : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro e
    have e := congrArg UInt64.toNat e
    rw [UInt64.toNat_or] at e
    have e' : a.toNat ||| b.toNat = 0 := e
    rw [Nat.or_eq_zero_iff] at e'
    exact ⟨UInt64.toNat_inj.mp e'.1, UInt64.toNat_inj.mp e'.2⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- pc 4386 to 4391: reload the masks. -/
theorem div_masks {m : Machine} (st : Dv F fr rest M stk l h d 4386 m) :
    Reaches (prog f) 3 m fun m' => Dv F fr rest M stk l h d 4392 m' ∧
      m'.getReg 3 = m.getReg 3 ∧ m'.getReg 6 = 0x5555555555555555 ∧
      m'.getReg 0 = 0x3333333333333333 ∧ m'.getReg 5 = 0x0f0f0f0f0f0f0f0f := by
  obtain ⟨hpc, hfr, hr10, hr1, hr2, hr4, hr9, s, hmem, hb, hs⟩ := st
  xlddw 4386 4387 0x5555555555555555
  xlddw 4388 4389 0x3333333333333333
  xlddw 4390 4391 0x0f0f0f0f0f0f0f0f
  apply Reaches.done
  refine ⟨by dv_frame, ?_, ?_, ?_, ?_⟩
  all_goals simp [sbpf]

/-- pc 4392 to 4511, high word zero: count the low word. -/
theorem div_l {m : Machine} (st : Dv F fr rest M stk l h d 4392 m) (hh : h = 0)
    (h6 : m.getReg 6 = 0x5555555555555555) (h0 : m.getReg 0 = 0x3333333333333333)
    (h5 : m.getReg 5 = 0x0f0f0f0f0f0f0f0f) :
    Reaches (prog f) 39 m fun m' => Dv F fr rest M stk l h d 4511 m' ∧
      m'.getReg 3 = m.getReg 3 ∧ m'.getReg 7 = U128.clz l + 64 := by
  obtain ⟨hpc, hfr, hr10, hr1, hr2, hr4, hr9, s, hmem, hb, hs⟩ := st
  refine Reaches.next_at (pc := 4392) hpc (i4392 f)
    (exec_jmp_false (by simp [sbpf, Cond.eval, Cond.evalBy, hr9, hh])) ?_
  refine (div_l1 f (F := F) (fr := fr) (rest := rest) (M := M) (stk := stk)
      (l := l) (h := h) (d := d) (by dv_frame)).bind (b := 19) ?_ (by decide)
  rintro m1 ⟨s1, e3, e6, e0, e5, e8⟩
  simp only [sbpf] at e3 e6 e0 e5
  refine (div_l2 f s1 (e6.trans h6) (e0.trans h0) (e5.trans h5) e8).bind (b := 0) ?_ (by decide)
  rintro m2 ⟨s2, g3, g7⟩
  exact .done ⟨s2, g3.trans e3, g7⟩

/-- pc 4392 to 4511, high word nonzero: count the high word. -/
theorem div_h {m : Machine} (st : Dv F fr rest M stk l h d 4392 m) (hh : h ≠ 0)
    (h6 : m.getReg 6 = 0x5555555555555555) (h0 : m.getReg 0 = 0x3333333333333333)
    (h5 : m.getReg 5 = 0x0f0f0f0f0f0f0f0f) :
    Reaches (prog f) 39 m fun m' => Dv F fr rest M stk l h d 4511 m' ∧
      m'.getReg 3 = m.getReg 3 ∧ m'.getReg 7 = U128.clz h := by
  obtain ⟨hpc, hfr, hr10, hr1, hr2, hr4, hr9, s, hmem, hb, hs⟩ := st
  refine Reaches.next_at (pc := 4392) hpc (i4392 f)
    (exec_jmp_to (pc := 4392) (t := 4474) hpc (by decide +kernel)
      (by simp [sbpf, Cond.eval, Cond.evalBy, hr9, hh])) ?_
  refine (div_h1 f (F := F) (fr := fr) (rest := rest) (M := M) (stk := stk)
      (l := l) (h := h) (d := d) (by dv_frame)).bind (b := 19) ?_ (by decide)
  rintro m1 ⟨s1, e3, e6, e0, e5, e8⟩
  simp only [sbpf] at e3 e6 e0 e5
  refine (div_h2 f s1 (e6.trans h6) (e0.trans h0) (e5.trans h5) e8).bind (b := 0) ?_ (by decide)
  rintro m2 ⟨s2, g3, g7⟩
  exact .done ⟨s2, g3.trans e3, g7⟩

/-- pc 4383 to 4511: the numerator's leading zeros, all three ways. -/
theorem div_c {m : Machine} (st : Dv F fr rest M stk l h d 4383 m) :
    Reaches (prog f) 50 m fun m' => Dv F fr rest M stk l h d 4511 m' ∧
      m'.getReg 3 = m.getReg 3 ∧ NumClz l h (m'.getReg 7) := by
  have st' := st
  obtain ⟨hpc, hfr, hr10, hr1, hr2, hr4, hr9, s, hmem, hb, hs⟩ := st
  xalus 4383 4384
  by_cases hz : l ||| h = 0
  · refine Reaches.next_at (pc := 4385) (by simp [sbpf, hpc]) (i4385 f)
      (exec_jmp_to (pc := 4385) (t := 4472) (by simp [sbpf, hpc]) (by decide +kernel)
        (by simp [sbpf, Cond.eval, Cond.evalBy, hr2, hr9, hz])) ?_
    xalu 4472
    xja 4473 4511
    apply Reaches.done
    refine ⟨by dv_frame, by simp [sbpf], Or.inr (Or.inr ?_)⟩
    exact ⟨(or_eq_zero.mp hz).2, (or_eq_zero.mp hz).1, by simp [sbpf]⟩
  · refine Reaches.next_at (pc := 4385) (by simp [sbpf, hpc]) (i4385 f)
      (exec_jmp_false (by simp [sbpf, Cond.eval, Cond.evalBy, hr2, hr9, hz])) ?_
    refine (div_masks f (F := F) (fr := fr) (rest := rest) (M := M) (stk := stk)
      (l := l) (h := h) (d := d) (by dv_frame)).bind (b := 40) ?_ (by decide)
    rintro m0 ⟨s0, k3, k6, k0, k5⟩
    have k3' : m0.getReg 3 = m.getReg 3 := by rw [k3]; simp [sbpf]
    by_cases hh : h = 0
    · refine (div_l f s0 hh k6 k0 k5).bind (b := 0) ?_ (by decide)
      rintro m2 ⟨s2, g3, g7⟩
      exact .done ⟨s2, by rw [g3, k3'], Or.inr (Or.inl
        ⟨hh, fun hl => hz (or_eq_zero.mpr ⟨hl, hh⟩), g7⟩)⟩
    · refine (div_h f s0 hh k6 k0 k5).bind (b := 0) ?_ (by decide)
      rintro m2 ⟨s2, g3, g7⟩
      exact .done ⟨s2, by rw [g3, k3'], Or.inl ⟨hh, g7⟩⟩

/-! ## The three division paths -/

/-- At pc 4556 the quotient is in `(r6, r8)`. -/
structure Dq (F : Nat) (fr : Frame) (rest : List Frame) (M : Memory) (stk : ByteArray)
    (q : Nat) (m : Machine) : Prop where
  pc : m.pc = 4556
  frames : m.frames = fr :: rest
  r1 : (m.getReg 1).toNat = 0x200000000 + F
  quot : (m.getReg 6).toNat + 2 ^ 64 * (m.getReg 8).toNat = q
  mem : ∃ s, m.mem = onStack M s ∧ Below F stk s

/-- pc 4519 to 4527: the numerator fits one word. -/
theorem div_one {m : Machine} (st : Dv F fr rest M stk l h d 4519 m) (hd : 0 < d.toNat)
    (hh : h = 0) : Reaches (prog f) 9 m
      (Dq F fr rest M stk ((h.toNat * 2 ^ 64 + l.toNat) / d.toNat)) := by
  obtain ⟨hpc, hfr, hr10, hr1, hr2, hr4, hr9, s, hmem, hb, hs⟩ := st
  have hd0 : m.getReg 4 ≠ 0 := by rw [hr4]; rintro rfl; simp at hd
  xalu 4519
  xdiv 4520 hd0
  xalus 4521 4522 4523 4524 4525 4526
  xja 4527 4556
  apply Reaches.done
  constructor
  case mem => exact ⟨s, by simp only [sbpf]; exact hmem, hb⟩
  case quot => simp [sbpf, hr2, hr4, hh, UInt64.toNat_div]
  all_goals simp [sbpf, hfr, hr1]

/-- pc 4528 to 4555: the numerator is below twice the divisor. -/
theorem div_bit {m : Machine} (st : Dv F fr rest M stk l h d 4528 m) (hd : 0 < d.toNat)
    (hh : h = 0) (hl : l.toNat < 2 * d.toNat) (hF : F + 8192 ≤ stk.size)
    (hz : stk.size ≤ 2 ^ 32) : Reaches (prog f) 24 m
      (Dq F fr rest M stk ((h.toNat * 2 ^ 64 + l.toNat) / d.toNat)) := by
  obtain ⟨hpc, hfr, hr10, hr1, hr2, hr4, hr9, s, hmem, hb, hs⟩ := st
  have hsz := hb.1
  have h2 : (m.getReg 2).toNat = l.toNat := by rw [hr2]
  have h4 : (m.getReg 4).toNat = d.toNat := by rw [hr4]
  have h9 : (m.getReg 9).toNat = 0 := by rw [hr9, hh]; rfl
  xalus 4528 4529 4530
  by_cases c : l.toNat < d.toNat
  · xjt 4531 4548
    refine step_stack_load (gaps f) (s := F + 4096) (pc := 4548) (M := M) (stk := s) (v := 0)
      (by simp [sbpf]) (i4548 f) (by simp [sbpf, hmem]) (by omega) (by omega) (by uint_omega) hs ?_
    xjf 4549
    xalu 4550
    xjf 4551
    xalu 4552
    xjf 4553
    xalus 4554 4555
    apply Reaches.done
    constructor
    case mem => exact ⟨s, by simp only [sbpf]; exact hmem, hb⟩
    case quot => simp [sbpf, hh, Nat.div_eq_of_lt c]
    all_goals simp [sbpf, hfr, hr1]
  · have hq : l.toNat / d.toNat = 1 := by
      rw [Nat.div_eq_iff hd]; omega
    xjf 4531
    xalu 4532
    refine step_stack_load (gaps f) (s := F + 4096) (pc := 4533) (M := M) (stk := s) (v := 0)
      (by simp [sbpf, hpc]) (i4533 f) (by simp [sbpf, hmem]) (by omega) (by omega) (by uint_omega) hs ?_
    xjt 4534 4550
    xalu 4550
    xjf 4551
    xalu 4552
    xjt 4553 4539
    xalus 4539 4540 4541 4542
    xjf 4543
    xalus 4544 4545 4546
    xja 4547 4555
    xalu 4555
    apply Reaches.done
    constructor
    case mem => exact ⟨s, by simp only [sbpf]; exact hmem, hb⟩
    case quot => simp [sbpf, hh, hq]
    all_goals simp [sbpf, hfr, hr1]

theorem toNat_or_shl (c x : U64) (hx : x.toNat < 2 ^ 32) :
    (c <<< 32 ||| x).toNat = c.toNat % 2 ^ 32 * 2 ^ 32 + x.toNat := by
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
  rw [show c.toNat * 2 ^ 32 % 2 ^ 64 = 2 ^ 32 * (c.toNat % 2 ^ 32) by omega,
    ← Nat.two_pow_add_eq_or_of_lt hx, Nat.mul_comm]

/-- Registers after the first two digits (pc 4575). `N1` is the second
partial dividend. -/
structure Dig (F : Nat) (fr : Frame) (rest : List Frame) (M : Memory) (stk : ByteArray)
    (l d : U64) (q2 N1 : Nat) (m : Machine) : Prop where
  pc : m.pc = 4575
  frames : m.frames = fr :: rest
  r1 : (m.getReg 1).toNat = 0x200000000 + F
  r2 : m.getReg 2 = l
  r3 : m.getReg 3 = d
  r4 : m.getReg 4 = d
  r0 : (m.getReg 0).toNat = q2
  r6 : (m.getReg 6).toNat = l.toNat / 2 ^ 32
  r9 : (m.getReg 9).toNat = N1 / d.toNat
  mem : ∃ s, m.mem = onStack M s ∧ Below F stk s

/-- pc 4562 to 4574: the two high digits. -/
theorem div_digits1 {m : Machine} (st : Dv F fr rest M stk l h d 4562 m) (hd : 0 < d.toNat)
    (hd' : d.toNat < 2 ^ 32) : Reaches (prog f) 13 m (Dig F fr rest M stk l d (h.toNat / d.toNat)
      ((h.toNat - h.toNat / d.toNat * d.toNat) * 2 ^ 32 + l.toNat / 2 ^ 32)) := by
  obtain ⟨hpc, hfr, hr10, hr1, hr2, hr4, hr9, s, hmem, hb, hs⟩ := st
  have hl := l.toNat_lt
  have hh := h.toNat_lt
  have lo : d <<< 32 >>> 32 = d := by
    apply UInt64.toNat_inj.mp; rw [toNat_lo32, Nat.mod_eq_of_lt hd']
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have hd1 : m.getReg 4 <<< 32 >>> 32 ≠ 0 := by rw [hr4, lo]; exact hd0
  xalus 4562 4563 4564 4565
  xdiv 4566 hd1
  xalus 4567 4568 4569 4570 4571 4572 4573
  xdiv 4574 hd1
  apply Reaches.done
  obtain ⟨_, _, hlt⟩ := U128.div_digit h.toNat hd
  have hmul : h.toNat / d.toNat * d.toNat ≤ h.toNat := Nat.div_mul_le_self _ _
  have hr : (h - h / d * d).toNat = h.toNat - h.toNat / d.toNat * d.toNat := by
    rw [UInt64.toNat_sub, UInt64.toNat_mul, UInt64.toNat_div, Nat.mod_eq_of_lt (a := _ * _) (by omega)]
    omega
  constructor
  case mem => exact ⟨s, by simp only [sbpf]; exact hmem, hb⟩
  case r0 => simp [sbpf, hr4, hr9, lo]
  case r6 => rw [← toNat_hi32]; simp [sbpf, hr2]
  case r9 =>
    have e : ((h - h / d * d) <<< 32 ||| l >>> 32).toNat =
        (h.toNat - h.toNat / d.toNat * d.toNat) * 2 ^ 32 + l.toNat / 2 ^ 32 := by
      rw [toNat_or_shl _ _ (by rw [toNat_hi32]; omega), hr, toNat_hi32, Nat.mod_eq_of_lt (by omega)]
    rw [← e, ← UInt64.toNat_div]
    simp [sbpf, hr2, hr4, hr9, lo]
  all_goals simp [sbpf, hpc, hfr, hr1, hr2, hr4, lo]

/-- pc 4575 to 4594: the last digit, and the quotient's two words. -/
theorem div_digits2 {m : Machine} {R : Nat} {N1 : Nat} (hN : N1 = R * 2 ^ 32 + l.toNat / 2 ^ 32)
    {q2 : Nat} (st : Dig F fr rest M stk l d q2 N1 m)
    (hd : 0 < d.toNat) (hd' : d.toNat < 2 ^ 32) (hR : R < d.toNat) :
    Reaches (prog f) 20 m (Dq F fr rest M stk (q2 * 2 ^ 64 + N1 / d.toNat * 2 ^ 32 +
      ((N1 - N1 / d.toNat * d.toNat) * 2 ^ 32 + l.toNat % 2 ^ 32) / d.toNat)) := by
  obtain ⟨hpc, hfr, hr1, hr2, hr3, hr4, hr0, hr6, hr9, s, hmem, hb⟩ := st
  have hl := l.toNat_lt
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have hd1 : m.getReg 3 ≠ 0 := by rw [hr3]; exact hd0
  have hq1 : N1 / d.toNat < 2 ^ 32 := by rw [hN]; exact U128.digit_lt hR (by omega)
  obtain ⟨_, _, hlt⟩ := U128.div_digit N1 hd
  have hmul : N1 / d.toNat * d.toNat ≤ N1 := Nat.div_mul_le_self _ _
  have hq0 := U128.digit_lt (x := l.toNat % 2 ^ 32) hlt (by omega)
  xalus 4575 4576 4577 4578 4579 4580 4581 4582 4583 4584 4585 4586 4587
  xdiv 4588 hd1
  xalus 4589 4590 4591 4592 4593
  xja 4594 4556
  apply Reaches.done
  have hc : (m.getReg 6 - m.getReg 9 * d).toNat % 2 ^ 32 = N1 - N1 / d.toNat * d.toNat := by
    rw [UInt64.toNat_sub, UInt64.toNat_mul, hr9, hr6, Nat.mod_eq_of_lt (a := _ * _) (by omega)]
    generalize N1 / d.toNat * d.toNat = p at *
    omega
  have hn0 : ((m.getReg 6 - m.getReg 9 * d) <<< 32 ||| l <<< 32 >>> 32).toNat =
      (N1 - N1 / d.toNat * d.toNat) * 2 ^ 32 + l.toNat % 2 ^ 32 := by
    rw [toNat_or_shl _ _ (by rw [toNat_lo32]; omega), hc, toNat_lo32]
  have hhi : (m.getReg 9 >>> 32 ||| m.getReg 0).toNat = q2 := by
    rw [UInt64.toNat_or, toNat_hi32, hr9, Nat.div_eq_of_lt hq1, Nat.zero_or, hr0]
  have hlo : (m.getReg 9 <<< 32 |||
      ((m.getReg 6 - m.getReg 9 * d) <<< 32 ||| l <<< 32 >>> 32) / d).toNat =
      N1 / d.toNat * 2 ^ 32 +
        ((N1 - N1 / d.toNat * d.toNat) * 2 ^ 32 + l.toNat % 2 ^ 32) / d.toNat := by
    rw [toNat_or_shl _ _ (by rw [UInt64.toNat_div, hn0]; exact hq0), UInt64.toNat_div, hn0, hr9,
      Nat.mod_eq_of_lt hq1]
  constructor
  case mem => exact ⟨s, by simp only [sbpf]; exact hmem, hb⟩
  case quot =>
    have e6 : ∀ x y : U64, x = y → x.toNat = y.toNat := fun _ _ e => by rw [e]
    refine (congr (congrArg HAdd.hAdd ((e6 _ _ ?_).trans hlo))
      (congrArg (2 ^ 64 * ·) ((e6 _ _ ?_).trans hhi))).trans (by omega)
    · simp [sbpf, hr2, hr3, hr4]
    · simp [sbpf]
  all_goals simp [sbpf, hfr, hr1]

/-! ## The worker and the wrapper -/

/-- pc 4511: choose the path by comparing leading-zero counts. -/
theorem div_paths {m : Machine} (st : Dv F fr rest M stk l h d 4511 m) (hd : 0 < d.toNat)
    (hd' : d.toNat < 2 ^ 32) (h3 : m.getReg 3 = U128.clz d + 64) (h7 : NumClz l h (m.getReg 7))
    (hF : F + 8192 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32) : Reaches (prog f) 48 m
      (Dq F fr rest M stk ((h.toNat * 2 ^ 64 + l.toNat) / d.toNat)) := by
  obtain ⟨hpc, hfr, hr10, hr1, hr2, hr4, hr9, s, hmem, hb, hs⟩ := st
  obtain ⟨k, k1, k2⟩ := U128.exists_top (x := d.toNat) (by omega)
  have hk : k < 32 := by
    refine Nat.lt_of_not_le fun c => ?_
    have := Nat.pow_le_pow_right (n := 2) (by decide) c; omega
  have hcd := U128.clz_eq k1 k2
  have e3 : (m.getReg 3).toNat = 127 - k := by
    rw [h3, UInt64.toNat_add, hcd]; simp only [UInt64.reduceToNat]; omega
  -- the count is at least 64 exactly when the high word is 0
  have e7 : (m.getReg 7).toNat ≤ 128 ∧ (h ≠ 0 → (m.getReg 7).toNat ≤ 63) ∧
      (h = 0 → 64 ≤ (m.getReg 7).toNat) ∧
      (127 - k ≤ (m.getReg 7).toNat → h = 0 ∧ l.toNat < 2 ^ (k + 1)) := by
    rcases h7 with ⟨a, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩
    · have nz : h.toNat ≠ 0 := fun c => a (UInt64.toNat_inj.mp c)
      obtain ⟨j, j1, j2⟩ := U128.exists_top nz
      have := U128.clz_eq j1 j2
      rw [e, this]
      exact ⟨by omega, fun _ => by omega, fun c => absurd c a, fun c => by omega⟩
    · have nz : l.toNat ≠ 0 := fun c => b (UInt64.toNat_inj.mp c)
      obtain ⟨j, j1, j2⟩ := U128.exists_top nz
      have := U128.clz_eq j1 j2
      have e' : (m.getReg 7).toNat = 63 - j + 64 := by
        rw [e, UInt64.toNat_add, this]; simp only [UInt64.reduceToNat]; omega
      rw [e']
      refine ⟨by omega, fun c => absurd a c, fun _ => by omega, fun c => ⟨a, ?_⟩⟩
      exact Nat.lt_of_lt_of_le j2 (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [e]
      refine ⟨by decide, fun c => absurd a c, fun _ => by decide, fun _ => ⟨a, ?_⟩⟩
      rw [b]; exact Nat.two_pow_pos _
  obtain ⟨b1, b2, b3, b4⟩ := e7
  have lo3 : (m.getReg 3 <<< 32 >>> 32).toNat = 127 - k := by rw [toNat_lo32, e3]; omega
  have lo7 : (m.getReg 7 <<< 32 >>> 32).toNat = (m.getReg 7).toNat := by rw [toNat_lo32]; omega
  refine Reaches.bind (a := 6) (b := 42) (cut := fun m' => Dv F fr rest M stk l h d 4517 m' ∧
    (m'.getReg 5).toNat = (m.getReg 7).toNat ∧ (m'.getReg 0).toNat = 127 - k) ?_ ?_ (by decide)
  · xalus 4511 4512 4513 4514 4515 4516
    exact .done ⟨by dv_frame, by simp [sbpf, lo7], by simp [sbpf, lo3]⟩
  clear hpc hfr hr10 hr1 hr2 hr4 hr9 hmem hb hs
  rintro m1 ⟨⟨hpc, hfr, hr10, hr1, hr2, hr4, hr9, s, hmem, hb, hs⟩, g5, g0⟩
  by_cases c1 : 127 - k ≤ (m.getReg 7).toNat
  · obtain ⟨hh, hl⟩ := b4 c1
    xjt 4517 4528
    refine (div_bit f (F := F) (fr := fr) (rest := rest) (M := M) (stk := stk) (l := l) (h := h)
      (d := d) (by dv_frame) hd hh (by rw [Nat.pow_succ] at hl; omega) hF hz).bind (b := 0)
      (fun _ h => .done h) (by decide)
  · xjf 4517
    by_cases hh : h = 0
    · have := b3 hh
      xjf 4518
      refine (div_one f (F := F) (fr := fr) (rest := rest) (M := M) (stk := stk) (l := l) (h := h)
        (d := d) (by dv_frame) hd hh).bind (b := 0) (fun _ h => .done h) (by decide)
    · have := b2 hh
      xjt 4518 4561
      xjf 4561
      obtain ⟨t1, t2, t3, t4, t5, _⟩ := U128.div_nat (h := h.toNat) l.toNat_lt hd
      refine (div_digits1 f (F := F) (fr := fr) (rest := rest) (M := M) (stk := stk) (l := l) (h := h)
        (d := d) (by dv_frame) hd hd').bind (b := 20) ?_ (by decide)
      intro m2 s2
      have r := div_digits2 f rfl s2 hd hd' t1
      rw [t5] at r; exact r

/-- pc 4556 to 4560: store the results through `r1` and return to the wrapper. -/
theorem div_ret {m : Machine} {q : Nat} (st : Dq F fr rest M stk q m) (hF : F + 32 ≤ stk.size)
    (hz : stk.size ≤ 2 ^ 32) : Reaches (prog f) 5 m fun m' =>
      m'.pc = fr.pc + 1 ∧ m'.frames = rest ∧ m'.getReg 6 = fr.r6 ∧ m'.getReg 7 = fr.r7 ∧
      m'.getReg 8 = fr.r8 ∧ m'.getReg 9 = fr.r9 ∧ m'.getReg 10 = fr.r10 ∧
      ∃ s, m'.mem = onStack M s ∧ Below F stk s ∧
        (slot s F).toNat + 2 ^ 64 * (slot s (F + 8)).toNat = q := by
  obtain ⟨hpc, hfr, hr1, hq, s, hmem, hb⟩ := st
  have hsz := hb.1
  refine step_stack_store (gaps f) (s := F + 16) (pc := 4556) (M := M) (stk := s)
    hpc (i4556 f) hmem (by omega) (by omega) (by uint_omega) ?_
  refine step_stack_store (gaps f) (s := F) (pc := 4557) (M := M)
    (stk := storeLE s (F + 16) (m.getReg 5).toNat 8) (by simp [sbpf, hpc]) (i4557 f)
    (by simp [sbpf, Operand.sx]) (by simp; omega) (by simp; omega) (by uint_omega) ?_
  refine step_stack_store (gaps f) (s := F + 24) (pc := 4558) (M := M)
    (stk := storeLE (storeLE s (F + 16) (m.getReg 5).toNat 8) F (m.getReg 6).toNat 8)
    (by simp [sbpf, hpc]) (i4558 f)
    (by simp [sbpf, Operand.sx]) (by simp; omega) (by simp; omega) (by uint_omega) ?_
  refine step_stack_store (gaps f) (s := F + 8) (pc := 4559) (M := M)
    (stk := storeLE (storeLE (storeLE s (F + 16) (m.getReg 5).toNat 8) F (m.getReg 6).toNat 8)
      (F + 24) (m.getReg 9).toNat 8)
    (by simp [sbpf, hpc]) (i4559 f)
    (by simp [sbpf, Operand.sx]) (by simp; omega) (by simp; omega) (by uint_omega) ?_
  refine Reaches.next_at (pc := 4560) (by simp [sbpf, hpc]) (i4560 f)
    (exec_ret (fr := fr) (rest := rest) (by simp [sbpf, hfr])) ?_
  apply Reaches.done
  refine ⟨by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf],
    by simp [sbpf], by simp [sbpf], storeLE (storeLE (storeLE (storeLE s (F + 16)
      (m.getReg 5).toNat 8) F (m.getReg 6).toNat 8) (F + 24) (m.getReg 9).toNat 8) (F + 8)
        (m.getReg 8).toNat 8, by simp [sbpf, Operand.sx], ?_, ?_⟩
  · exact (((hb.store _ _ (by omega)).store _ _ (by omega)).store _ _ (by omega)).store _ _ (by omega)
  · rw [slot_store_same _ _ _ (by simp; omega), slot_store_ne _ _ _ _ (by omega),
      slot_store_ne _ _ _ _ (by omega), slot_store_same _ _ _ (by simp; omega)]
    exact hq

/-- **`__udivti3` divides.** For every 128-bit numerator and every divisor
`d` with `0 < d < 2^32`, within 161 instructions and with no syscall,
`(r0, r1)` is the exact quotient. -/
theorem div_spec {m : Machine} (st : Called 4326 F fr rest M stk m)
    (hd : 0 < (m.getReg 3).toNat) (hd' : (m.getReg 3).toNat < 2 ^ 32) (h4 : m.getReg 4 = 0)
    (hdepth : rest.length + 2 < maxCallDepth)
    (hF : F + 8192 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32) :
    Reaches (prog f) 161 m fun m' => Returned F fr rest M stk m' ∧
      (m'.getReg 0).toNat + 2 ^ 64 * (m'.getReg 1).toNat =
        ((m.getReg 1).toNat + 2 ^ 64 * (m.getReg 2).toNat) / (m.getReg 3).toNat := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := st
  refine Reaches.bind (a := 7) (b := 154) (cut := fun m' => m'.pc = 4336 ∧
      m'.frames = ⟨m.getReg 6, m.getReg 7, m.getReg 8, m.getReg 9, m.getReg 10, 4332⟩ :: fr :: rest ∧
      (m'.getReg 10).toNat = 0x200000000 + (F + 8192) ∧ (m'.getReg 1).toNat = 0x200000000 + F ∧
      m'.mem = onStack M stk ∧ m'.getReg 5 = 0 ∧ m'.getReg 2 = m.getReg 1 ∧
      m'.getReg 3 = m.getReg 2 ∧ m'.getReg 4 = m.getReg 3) ?_ ?_ (by decide)
  · xalus 4326 4327 4328 4329 4330 4331
    refine Reaches.next_at (pc := 4332) (by simp [sbpf, hpc]) (i4332 f)
      (exec_call_to (pc := 4332) (t := 4336) (version f) (by simp [sbpf, hpc]) (by decide) (text_size f (by decide))
        (by simp [sbpf, hfr, maxCallDepth] at *; omega)) ?_
    exact .done ⟨by simp [sbpf], by simp [sbpf, hfr], by uint_omega, by uint_omega,
      by simp [sbpf, hmem], by simp [sbpf, h4], by simp [sbpf], by simp [sbpf], by simp [sbpf]⟩
  rintro m1 ⟨p1, f1, t1, a1, e1, g5, g2, g3, g4⟩
  refine (div_a f p1 f1 t1 a1 e1 g5 hF hz).bind (b := 129) ?_ (by decide)
  rintro m2 ⟨s2, k3, k0, k8, k6⟩
  refine (div_b f s2 k3 k0 k8 k6).bind (b := 111) ?_ (by decide)
  rintro m3 ⟨s3, q3⟩
  refine (div_c f s3).bind (b := 61) ?_ (by decide)
  rintro m4 ⟨s4, r3, r7⟩
  refine (div_paths f s4 (by rw [g4]; exact hd) (by rw [g4]; exact hd') (r3.trans q3) r7 hF hz).bind
    (b := 8) ?_ (by decide)
  intro m5 s5
  refine (div_ret f s5 (by omega) hz).bind (b := 3) ?_ (by decide)
  clear hpc hfr hmem p1 f1 t1 a1 e1
  rintro m6 ⟨hpc, hfr, e6, e7, e8, e9, e10, s, hmem, hb, hq⟩
  have hsz := hb.1
  have hr10' : (m6.getReg 10).toNat = 0x200000000 + (F + 4096) := by rw [e10]; exact hr10
  refine step_stack_load (gaps f) (s := F + 8) (pc := 4333) (M := M) (stk := s) (v := slot s (F + 8))
    hpc (i4333 f) hmem (by omega) (by omega) (by uint_omega) rfl ?_
  refine step_stack_load (gaps f) (s := F) (pc := 4334) (M := M) (stk := s) (v := slot s F)
    (by simp [sbpf, hpc]) (i4334 f) (by simp [sbpf, hmem]) (by omega) (by omega) (by uint_omega) rfl ?_
  refine Reaches.next_at (pc := 4335) (by simp [sbpf, hpc]) (i4335 f)
    (exec_ret (fr := fr) (rest := rest) (by simp [sbpf, hfr])) ?_
  apply Reaches.done
  refine ⟨?_, ?_⟩
  · constructor
    case mem => exact ⟨s, by simp [sbpf, hmem], hb⟩
    all_goals simp [sbpf]
  · rw [g2, g3, g4] at hq
    simp only [sbpf, ne_eq, Fin.reduceEq, not_false_eq_true]
    rw [hq, Nat.mul_comm (2 ^ 64), Nat.add_comm (m.getReg 1).toNat]

end

end BytecodeProofs.Zappos01
