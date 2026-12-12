-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import Svm.Spec
import Svm.Proof.Memory

/-!
# Pinned ELF bytes as one natural number

A deployed `.so` is embedded as a single natural number `n`, little-endian:
byte `i` of the file is `n / 256^i % 256`. The `ByteArray` the loader sees
is `natByteArray len n`.

Why: the Lean kernel has GMP arithmetic on `Nat` literals but walks
`Array`/`List` cell by cell. Reading a word deep inside a 45 KB list is
slow, and copying one (`Array.extract`) is quadratic. The lemmas here turn
every read of the pinned bytes into `Nat` arithmetic. Then the checks over
all ~5,500 instruction words run in seconds and never build the image as a
list.

`scripts/gen.py` writes the per-program `Elf.lean` from `bin/*.so` and
checks the SHA-256 recorded in `bin/SHA256SUMS`.
-/

namespace BytecodeProofs
open Svm

/-- The `k` low-order bytes of `n`, least significant first. -/
def natBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n % 256) :: natBytes k (n / 256)

/-- `k` bytes, little-endian, as the loader's input. -/
def natByteArray (k n : Nat) : ByteArray := ⟨(natBytes k n).toArray⟩

theorem natBytes_length (k n : Nat) : (natBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [natBytes, ih]

theorem natBytes_getElem (k n i : Nat) (h : i < (natBytes k n).length) :
    (natBytes k n)[i] = UInt8.ofNat (n / 256 ^ i % 256) := by
  induction k generalizing n i with
  | zero => simp [natBytes] at h
  | succ k ih =>
    cases i with
    | zero => simp [natBytes]
    | succ i =>
      simp only [natBytes, List.getElem_cons_succ]
      rw [ih]
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

@[simp] theorem natByteArray_size (k n : Nat) : (natByteArray k n).size = k := by
  simp [natByteArray, ByteArray.size, natBytes_length]

theorem natByteArray_get! (k n i : Nat) (h : i < k) :
    (natByteArray k n).get! i = UInt8.ofNat (n / 256 ^ i % 256) := by
  rw [getByte_eq]
  have hs : i < (natByteArray k n).size := by simpa using h
  rw [getElem!_pos (natByteArray k n) i hs]
  simp only [natByteArray, ByteArray.getElem_eq_getElem_data, List.getElem_toArray]
  exact natBytes_getElem k n i (by rw [natBytes_length]; exact h)

/-- A little-endian field of the pinned bytes is a slice of `n`. -/
theorem loadLE_natByteArray (k n off len : Nat) (h : off + len ≤ k) :
    loadLE (natByteArray k n) off len = n / 256 ^ off % 256 ^ len := by
  induction len generalizing off with
  | zero => simp [loadLE, Nat.mod_one]
  | succ len ih =>
    simp only [loadLE]
    rw [natByteArray_get! k n off (by omega), ih (off + 1) (by omega), UInt8.toNat_ofNat',
      Nat.mod_mod, Nat.pow_succ 256 off, ← Nat.div_div_eq_div_mul, Nat.pow_succ 256 len,
      Nat.mul_comm (256 ^ len) 256, Nat.mod_mul]

/-- The same field read through `Elf.Loaded.image`-style extraction. -/
theorem loadLE_extract_natByteArray (k n start stop off len : Nat)
    (hstop : stop ≤ k) (h : start + off + len ≤ stop) :
    loadLE ((natByteArray k n).extract start stop) off len =
      n / 256 ^ (start + off) % 256 ^ len := by
  rw [loadLE_extract _ _ _ _ _ (by simp [ByteArray.size_extract]; omega),
    loadLE_natByteArray k n _ _ (by omega)]

end BytecodeProofs
