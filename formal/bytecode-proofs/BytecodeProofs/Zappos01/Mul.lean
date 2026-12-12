-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Store
import BytecodeProofs.U128
import BytecodeProofs.Zappos01.Entry
import BytecodeProofs.Zappos01.Code

/-!
# `__multi3` (pc 4251 to 4293)

`(r1, r2) * (r3, r4)` as 128-bit words, low word first, returned in
`(r0, r1)`. `mul_spec` covers every input.
-/

namespace BytecodeProofs.Zappos01
open Svm

/-- Entry of a called function whose frame starts at stack offset `F`. -/
structure Called (pc F : Nat) (fr : Frame) (rest : List Frame) (M : Memory) (stk : ByteArray)
    (m : Machine) : Prop where
  pc : m.pc = pc
  frames : m.frames = fr :: rest
  r10 : (m.getReg 10).toNat = 0x200000000 + (F + 4096)
  mem : m.mem = onStack M stk

/-- Back in the caller: saved registers restored, the caller's stack frame
(everything below `F`) and all account memory untouched. -/
structure Returned (F : Nat) (fr : Frame) (rest : List Frame) (M : Memory) (stk : ByteArray)
    (m : Machine) : Prop where
  pc : m.pc = fr.pc + 1
  frames : m.frames = rest
  r6 : m.getReg 6 = fr.r6
  r7 : m.getReg 7 = fr.r7
  r8 : m.getReg 8 = fr.r8
  r9 : m.getReg 9 = fr.r9
  r10 : m.getReg 10 = fr.r10
  mem : ∃ stk', m.mem = onStack M stk' ∧ Below F stk stk'

/-- pc 4251 to 4270: the half products and their first sum. -/
structure MulA (a ah b bh : U64) (F : Nat) (fr : Frame) (rest : List Frame) (M : Memory)
    (stk : ByteArray) (m : Machine) : Prop where
  pc : m.pc = 4271
  frames : m.frames = fr :: rest
  r10 : (m.getReg 10).toNat = 0x200000000 + (F + 4096)
  mem : m.mem = onStack M stk
  s0 : slot stk F = a
  s1 : slot stk (F + 8) = ah
  r0 : m.getReg 0 = (b <<< 32 >>> 32) * (a <<< 32 >>> 32)
  r1 : m.getReg 1 = a >>> 32
  r2 : m.getReg 2 = 1
  r3 : m.getReg 3 = b
  r4 : m.getReg 4 = bh
  r5 : m.getReg 5 = b >>> 32
  r6 : m.getReg 6 = (b >>> 32) * (a <<< 32 >>> 32)
  r8 : m.getReg 8 = 1
  r9 : m.getReg 9 = (b >>> 32) * (a <<< 32 >>> 32) + (b <<< 32 >>> 32) * (a >>> 32)

theorem mul_a (f : FeatureSet) {F : Nat} {fr : Frame} {rest : List Frame} {M : Memory}
    {stk : ByteArray} {m : Machine} (st : Called 4251 F fr rest M stk m)
    (hF : F + 4096 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32) :
    Reaches (prog f) 20 m fun m' => ∃ stk', Below F stk stk' ∧
      MulA (m.getReg 1) (m.getReg 2) (m.getReg 3) (m.getReg 4) F fr rest M stk' m' := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := st
  refine step_stack_store (gaps f) (s := F + 8) (pc := 4251) hpc (i4251 f) hmem (by omega) hz
    (by uint_omega) ?_
  xalus 4252 4253 4254 4255 4256 4257
  refine step_stack_store (gaps f) (s := F) (pc := 4258) (M := M)
    (stk := storeLE stk (F + 8) (m.getReg 2).toNat 8) (by simp [sbpf, hpc]) (i4258 f)
    (by simp [sbpf, Operand.sx]) (by simp; omega) (by simpa using hz) (by uint_omega) ?_
  xalus 4259 4260 4261 4262 4263 4264 4265 4266 4267 4268 4269 4270
  apply Reaches.done
  refine ⟨storeLE (storeLE stk (F + 8) (m.getReg 2).toNat 8) F (m.getReg 1).toNat 8,
    ((Below.refl F stk).store _ _ (by omega)).store _ _ (by omega), ?_⟩
  constructor
  case s0 => rw [slot_store_same _ _ _ (by simp; omega)]
  case s1 => rw [slot_store_ne _ _ _ _ (by omega), slot_store_same _ _ _ (by omega)]
  all_goals simp [sbpf, Operand.sx, hpc, hfr, hr10]

theorem toNat_lo32 (x : U64) : (x <<< 32 >>> 32).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := x.toNat_lt
  omega

theorem toNat_hi32 (x : U64) : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]

theorem words_eq {x y lo hi : U64} {n : Nat} (hx : x = lo) (hy : y = hi)
    (h : lo.toNat + 2 ^ 64 * hi.toNat = n) : x.toNat + 2 ^ 64 * y.toNat = n := by
  subst hx hy; exact h

/-- The middle half products. -/
def mulMid (a b : U64) : U64 :=
  (b >>> 32) * (a <<< 32 >>> 32) + (b <<< 32 >>> 32) * (a >>> 32)

/-- The low result word, as computed. -/
def mulLo (a b : U64) : U64 := (b <<< 32 >>> 32) * (a <<< 32 >>> 32) + mulMid a b <<< 32

/-- The high result word, as computed. -/
def mulHi (a ah b bh : U64) : U64 :=
  (b >>> 32) * (a >>> 32) + (bh * a + b * ah) +
    ((if mulMid a b < (b >>> 32) * (a <<< 32 >>> 32) then (1 : U64) else 0) <<< 32 |||
      mulMid a b >>> 32) +
    (if mulLo a b < (b <<< 32 >>> 32) * (a <<< 32 >>> 32) then (1 : U64) else 0)

theorem toNat_mul_small {x y : U64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    (x * y).toNat = x.toNat * y.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt]
  have : x.toNat * y.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem toNat_or_hi {c s : U64} (hs : s.toNat < 2 ^ 32) (hc : c.toNat < 2 ^ 32) :
    (c <<< 32 ||| s).toNat = c.toNat * 2 ^ 32 + s.toNat := by
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hs]

theorem mul_words (a ah b bh : U64) : (mulLo a b).toNat + 2 ^ 64 * (mulHi a ah b bh).toNat =
    (a.toNat + 2 ^ 64 * ah.toNat) * (b.toNat + 2 ^ 64 * bh.toNat) % 2 ^ 128 := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  rw [← U128.mul_nat ha hb]
  have p00 : ((b <<< 32 >>> 32) * (a <<< 32 >>> 32)).toNat = b.toNat % 2 ^ 32 * (a.toNat % 2 ^ 32) := by
    rw [toNat_mul_small (by rw [toNat_lo32]; omega) (by rw [toNat_lo32]; omega), toNat_lo32, toNat_lo32]
  have p10 : ((b <<< 32 >>> 32) * (a >>> 32)).toNat = b.toNat % 2 ^ 32 * (a.toNat / 2 ^ 32) := by
    rw [toNat_mul_small (by rw [toNat_lo32]; omega) (by rw [toNat_hi32]; omega), toNat_lo32, toNat_hi32]
  have p01 : ((b >>> 32) * (a <<< 32 >>> 32)).toNat = b.toNat / 2 ^ 32 * (a.toNat % 2 ^ 32) := by
    rw [toNat_mul_small (by rw [toNat_hi32]; omega) (by rw [toNat_lo32]; omega), toNat_hi32, toNat_lo32]
  have p11 : ((b >>> 32) * (a >>> 32)).toNat = b.toNat / 2 ^ 32 * (a.toNat / 2 ^ 32) := by
    rw [toNat_mul_small (by rw [toNat_hi32]; omega) (by rw [toNat_hi32]; omega), toNat_hi32, toNat_hi32]
  have mid : (mulMid a b).toNat = (b.toNat / 2 ^ 32 * (a.toNat % 2 ^ 32) +
      b.toNat % 2 ^ 32 * (a.toNat / 2 ^ 32)) % 2 ^ 64 := by
    rw [mulMid, UInt64.toNat_add, p01, p10]
  have shl : (mulMid a b <<< 32).toNat = (mulMid a b).toNat % 2 ^ 32 * 2 ^ 32 := by
    rw [UInt64.toNat_shiftLeft]
    simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]; omega
  have lo : (mulLo a b).toNat = (b.toNat % 2 ^ 32 * (a.toNat % 2 ^ 32) +
      (mulMid a b).toNat % 2 ^ 32 * 2 ^ 32) % 2 ^ 64 := by
    rw [mulLo, UInt64.toNat_add, p00, shl]
  have ite1 : ∀ (c : Prop) [Decidable c], (if c then (1 : U64) else 0).toNat = if c then 1 else 0 := by
    intro c _; split <;> rfl
  have hi : (mulHi a ah b bh).toNat = (b.toNat / 2 ^ 32 * (a.toNat / 2 ^ 32) +
      (bh.toNat * a.toNat + b.toNat * ah.toNat) +
      ((if (mulMid a b).toNat < b.toNat / 2 ^ 32 * (a.toNat % 2 ^ 32) then 1 else 0) * 2 ^ 32 +
        (mulMid a b).toNat / 2 ^ 32) +
      (if (mulLo a b).toNat < b.toNat % 2 ^ 32 * (a.toNat % 2 ^ 32) then 1 else 0)) % 2 ^ 64 := by
    have hm := (mulMid a b).toNat_lt
    rw [mulHi, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, p11, UInt64.toNat_add,
      UInt64.toNat_mul, UInt64.toNat_mul, toNat_or_hi (by rw [toNat_hi32]; omega)
        (by rw [ite1]; split <;> omega), toNat_hi32, ite1, ite1]
    simp only [UInt64.lt_iff_toNat_lt, p01, p00]
    omega
  simp only [hi, lo, mid]

/-- **`__multi3` multiplies.** For all inputs, within 43 instructions and
with no syscall, `(r0, r1)` is the 128-bit product of `(r1, r2)` and
`(r3, r4)`, modulo `2^128`. -/
theorem mul_spec (f : FeatureSet) {F : Nat} {fr : Frame} {rest : List Frame} {M : Memory}
    {stk : ByteArray} {m : Machine} (st : Called 4251 F fr rest M stk m)
    (hF : F + 4096 ≤ stk.size) (hz : stk.size ≤ 2 ^ 32) :
    Reaches (prog f) 43 m fun m' => Returned F fr rest M stk m' ∧
      (m'.getReg 0).toNat + 2 ^ 64 * (m'.getReg 1).toNat =
        ((m.getReg 1).toNat + 2 ^ 64 * (m.getReg 2).toNat) *
          ((m.getReg 3).toNat + 2 ^ 64 * (m.getReg 4).toNat) % 2 ^ 128 := by
  refine (mul_a f st hF hz).bind (b := 23) ?_ (by decide)
  rintro m1 ⟨s1, hb, hpc, hfr, hr10, hmem, hs0, hs1, h0, h1, h2, h3, h4, h5, h6, h8, h9⟩
  have hsz := hb.1
  generalize m.getReg 1 = a at *
  generalize m.getReg 2 = ah at *
  generalize m.getReg 3 = b at *
  generalize m.getReg 4 = bh at *
  xsel 4271 4272
  xalus 4273 4274 4275 4276
  xsel 4277 4278
  xalus 4279 4280 4281
  refine step_stack_load (gaps f) (s := F + 8) (pc := 4282) (M := M) (stk := s1) (v := ah)
    (by simp [sbpf]) (i4282 f) (by simp [sbpf, hmem]) (by omega) (by omega) (by uint_omega) hs1 ?_
  xalu 4283
  refine step_stack_load (gaps f) (s := F) (pc := 4284) (M := M) (stk := s1) (v := a)
    (by simp [sbpf]) (i4284 f) (by simp [sbpf, hmem]) (by omega) (by omega) (by uint_omega) hs0 ?_
  xalus 4285 4286 4287 4288 4289 4290 4291 4292
  refine Reaches.next_at (pc := 4293) (by simp [sbpf]) (i4293 f)
    (exec_ret (fr := fr) (rest := rest) (by simp [sbpf, hfr])) ?_
  apply Reaches.done
  refine ⟨?_, ?_⟩
  · constructor
    case mem => exact ⟨s1, by simp [sbpf, hmem], hb⟩
    all_goals simp [sbpf]
  · refine words_eq ?_ ?_ (mul_words a ah b bh)
    · simp [sbpf, h0, h1, h2, h3, h4, h5, h6, h8, h9, mulLo, mulMid]
    · simp [sbpf, h0, h1, h2, h3, h4, h5, h6, h8, h9, mulLo, mulMid, mulHi]
      congr

end BytecodeProofs.Zappos01
