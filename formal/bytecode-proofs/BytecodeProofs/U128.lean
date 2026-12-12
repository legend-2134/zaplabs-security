-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import Svm.Proof.Path

/-!
# 128-bit arithmetic in 64-bit registers

The integer facts behind the two compiler helpers the fee formula calls:
`__multi3` (schoolbook multiply on 32-bit halves) and `__udivmodti4`
(divide; here the leading-zero count and the long division by a divisor
below `2^32`). Nothing in this file mentions the VM.
-/

namespace BytecodeProofs.U128

/-! ## Multiply -/

/-- The carries recombine: `p00 … p11` are the four half products, `x` the
two cross terms with the high words. -/
theorem carry_nat {p00 p10 p01 p11 x : Nat} (h00 : p00 < 2 ^ 64) (h10 : p10 < 2 ^ 64)
    (h01 : p01 < 2 ^ 64) :
    (p00 + (p01 + p10) % 2 ^ 64 % 2 ^ 32 * 2 ^ 32) % 2 ^ 64 + 2 ^ 64 *
      ((p11 + x + ((if (p01 + p10) % 2 ^ 64 < p01 then 1 else 0) * 2 ^ 32 +
          (p01 + p10) % 2 ^ 64 / 2 ^ 32) +
        (if (p00 + (p01 + p10) % 2 ^ 64 % 2 ^ 32 * 2 ^ 32) % 2 ^ 64 < p00 then 1 else 0)) %
        2 ^ 64) =
      (p00 + 2 ^ 32 * (p10 + p01) + 2 ^ 64 * p11 + 2 ^ 64 * x) % 2 ^ 128 := by
  split <;> split <;> omega

/-- Schoolbook multiply. `c1`, `c2` are the two carries the code computes
with `jlt`. -/
theorem mul_nat {a b ah bh : Nat} :
    let p00 := b % 2 ^ 32 * (a % 2 ^ 32)
    let p10 := b % 2 ^ 32 * (a / 2 ^ 32)
    let p01 := b / 2 ^ 32 * (a % 2 ^ 32)
    let p11 := b / 2 ^ 32 * (a / 2 ^ 32)
    let s := (p01 + p10) % 2 ^ 64
    let c1 := if s < p01 then 1 else 0
    let lo := (p00 + s % 2 ^ 32 * 2 ^ 32) % 2 ^ 64
    let c2 := if lo < p00 then 1 else 0
    let hi := (p11 + (bh * a + b * ah) + (c1 * 2 ^ 32 + s / 2 ^ 32) + c2) % 2 ^ 64
    a < 2 ^ 64 → b < 2 ^ 64 →
    lo + 2 ^ 64 * hi = (a + 2 ^ 64 * ah) * (b + 2 ^ 64 * bh) % 2 ^ 128 := by
  intro p00 p10 p01 p11 s c1 lo c2 hi ha hb
  have bound : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 → x * y < 2 ^ 64 := fun x y hx hy => by
    have : x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hab : a * b = p00 + 2 ^ 32 * (p10 + p01) + 2 ^ 64 * p11 := by
    have split4 : ∀ a0 a1 b0 b1 : Nat, (a0 + 2 ^ 32 * a1) * (b0 + 2 ^ 32 * b1) =
        b0 * a0 + 2 ^ 32 * (b0 * a1 + b1 * a0) + 2 ^ 64 * (b1 * a1) := by intros; grind
    have := split4 (a % 2 ^ 32) (a / 2 ^ 32) (b % 2 ^ 32) (b / 2 ^ 32)
    rwa [Nat.mod_add_div, Nat.mod_add_div] at this
  have expand : (a + 2 ^ 64 * ah) * (b + 2 ^ 64 * bh) =
      a * b + 2 ^ 64 * (bh * a + b * ah) + 2 ^ 128 * (ah * bh) := by grind
  rw [expand, Nat.add_mul_mod_self_left, hab]
  exact carry_nat (bound _ _ (by omega) (by omega)) (bound _ _ (by omega) (by omega))
    (bound _ _ (by omega) (by omega))

/-! ## Leading zeros -/

/-- Bit `k` is the top bit of `y` and the `w` bits down from it are set. -/
def Run (k w y : Nat) : Prop :=
  (∀ i, k < i → y.testBit i = false) ∧ ∀ i, i ≤ k → k < i + w → y.testBit i = true

theorem Run.double {k w y : Nat} (h : Run k w y) : Run k (w + w) (y ||| y >>> w) := by
  constructor
  · intro i hi
    simp [Nat.testBit_or, Nat.testBit_shiftRight, h.1 i hi, h.1 (w + i) (by omega)]
  · intro i hi hw
    simp only [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true]
    by_cases c : k < i + w
    · exact Or.inl (h.2 i hi c)
    · exact Or.inr (h.2 (w + i) (by omega) (by omega))

theorem Run.init {k y : Nat} (lo : 2 ^ k ≤ y) (hi : y < 2 ^ (k + 1)) : Run k 1 y := by
  constructor
  · intro i h
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) h))
  · intro i h1 h2
    have : i = k := by omega
    subst this
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have : y / 2 ^ i = 1 := by
      rw [Nat.div_eq_iff (Nat.two_pow_pos i)]; rw [Nat.pow_succ] at hi; omega
    simp [this]

theorem Run.full {k w y : Nat} (h : Run k w y) (hw : k < w) : y = 2 ^ (k + 1) - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_two_pow_sub_one]
  by_cases c : i ≤ k
  · simp [h.2 i c (by omega), Nat.lt_succ_of_le c]
  · simp [h.1 i (by omega), Nat.not_lt.mpr (Nat.not_le.mp c)]

/-- Copy the top set bit into every lower bit. -/
def smear (x : UInt64) : UInt64 :=
  let y : UInt64 := x ||| x >>> 1
  let y : UInt64 := y ||| y >>> 2
  let y : UInt64 := y ||| y >>> 4
  let y : UInt64 := y ||| y >>> 8
  let y : UInt64 := y ||| y >>> 16
  y ||| y >>> 32

/-- Population count of the complement, with the four masks as parameters
(symbolic execution keeps them opaque). -/
def zerosWith (k5 k3 kf k1 s : UInt64) : UInt64 :=
  let z : UInt64 := s ^^^ 0xffffffffffffffff
  let z : UInt64 := z - (z >>> 1 &&& k5)
  let z : UInt64 := (z &&& k3) + (z >>> 2 &&& k3)
  (((z + z >>> 4) &&& kf) * k1) >>> 56

def zeros (s : UInt64) : UInt64 :=
  zerosWith 0x5555555555555555 0x3333333333333333 0x0f0f0f0f0f0f0f0f 0x0101010101010101 s

/-- The leading-zero count as the code computes it. -/
def clz (x : UInt64) : UInt64 := zeros (smear x)

theorem smear_eq {x : UInt64} {k : Nat} (lo : 2 ^ k ≤ x.toNat) (hi : x.toNat < 2 ^ (k + 1)) :
    smear x = UInt64.ofNat (2 ^ (k + 1) - 1) := by
  have hk : k < 64 := by
    refine Nat.lt_of_not_le fun h => ?_
    have := Nat.pow_le_pow_right (n := 2) (by decide) h
    have := x.toNat_lt; omega
  apply UInt64.toNat_inj.mp
  have r := (((((Run.init lo hi).double).double).double).double).double.double.full (by omega)
  have b : 2 ^ (k + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), ← r]
  simp [smear, UInt64.toNat_or, UInt64.toNat_shiftRight]

/-- `clz x = 63 - log2 x` for nonzero `x`. -/
theorem clz_eq {x : UInt64} {k : Nat} (lo : 2 ^ k ≤ x.toNat) (hi : x.toNat < 2 ^ (k + 1)) :
    (clz x).toNat = 63 - k := by
  have hk : k < 64 := by
    refine Nat.lt_of_not_le fun h => ?_
    have := Nat.pow_le_pow_right (n := 2) (by decide) h
    have := x.toNat_lt; omega
  have table : ∀ k < 64, (zeros (UInt64.ofNat (2 ^ (k + 1) - 1))).toNat = 63 - k := by
    decide +kernel
  rw [clz, smear_eq lo hi]; exact table k hk

theorem exists_top {x : Nat} (h : x ≠ 0) : ∃ k, 2 ^ k ≤ x ∧ x < 2 ^ (k + 1) :=
  ⟨x.log2, Nat.log2_self_le h, Nat.lt_log2_self⟩

/-! ## Long division by a divisor below `2^32` -/

theorem div_digit (n : Nat) {d : Nat} (hd : 0 < d) :
    n / d * d + (n - n / d * d) = n ∧ n - n / d * d = n % d ∧ n - n / d * d < d := by
  have e := Nat.div_add_mod n d
  rw [Nat.mul_comm] at e
  have := Nat.mod_lt n hd
  omega

theorem digit_lt {r x d : Nat} (hr : r < d) (hx : x < 2 ^ 32) : (r * 2 ^ 32 + x) / d < 2 ^ 32 := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have : (r + 1) * 2 ^ 32 ≤ d * 2 ^ 32 := Nat.mul_le_mul_right _ hr
  omega

theorem recombine {h l d q2 q1 q0 r2 r1 r0 : Nat} (a1 : q2 * d + r2 = h)
    (a2 : q1 * d + r1 = r2 * 2 ^ 32 + l / 2 ^ 32) (a3 : q0 * d + r0 = r1 * 2 ^ 32 + l % 2 ^ 32) :
    h * 2 ^ 64 + l = d * (q2 * 2 ^ 64 + q1 * 2 ^ 32 + q0) + r0 := by
  have x1 : d * (q2 * 2 ^ 64 + q1 * 2 ^ 32 + q0) =
    q2 * d * 2 ^ 64 + q1 * d * 2 ^ 32 + q0 * d := by grind
  omega

/-- Three digits of long division: quotient and remainder of `(h, l)` by `d`. -/
theorem div_nat {h l d : Nat} (hl : l < 2 ^ 64) (hd : 0 < d) :
    let r2 := h - h / d * d
    let n1 := r2 * 2 ^ 32 + l / 2 ^ 32
    let r1 := n1 - n1 / d * d
    let n0 := r1 * 2 ^ 32 + l % 2 ^ 32
    r2 < d ∧ r1 < d ∧ n1 / d < 2 ^ 32 ∧ n0 / d < 2 ^ 32 ∧
      h / d * 2 ^ 64 + n1 / d * 2 ^ 32 + n0 / d = (h * 2 ^ 64 + l) / d ∧
      n0 - n0 / d * d = (h * 2 ^ 64 + l) % d := by
  intro r2 n1 r1 n0
  obtain ⟨a1, _, l2⟩ := div_digit h hd
  obtain ⟨a2, _, l1⟩ := div_digit n1 hd
  obtain ⟨a3, _, l0⟩ := div_digit n0 hd
  have key := recombine a1 a2 a3
  refine ⟨l2, l1, digit_lt l2 (by omega), digit_lt l1 (by omega), ?_, ?_⟩
  · rw [key, Nat.mul_add_div hd, Nat.div_eq_of_lt l0, Nat.add_zero]
  · rw [key, Nat.mul_add_mod, Nat.mod_eq_of_lt l0]

end BytecodeProofs.U128
