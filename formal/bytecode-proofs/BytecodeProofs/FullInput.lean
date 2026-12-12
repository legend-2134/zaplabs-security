-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Data

/-!
# The input as a handler reads it

`Input` (Input.lean) covers what the entrypoint's walk touches. A handler
also reads account data, follows duplicate markers and compares against the
program id behind the instruction data. `FullInput` adds these;
`SerializerData.lean` derives it from lean-svm's serializer for every account
list and memory layout.
-/

namespace BytecodeProofs
open Svm

structure FullInput (M : Memory) (b : ByteArray) : Prop extends Input M b where
  /-- Account data is readable in one piece. -/
  data : ∀ i, i < count b → byteAt b (recOff b i) = 255 → ∀ n, 0 < n →
    n ≤ u64At b (recOff b i + 80) → RWin M b (recOff b i + 88) n
  /-- A duplicate marker names an earlier position. -/
  markers : ∀ i, i < count b → byteAt b (recOff b i) ≠ 255 → byteAt b (recOff b i) < i
  /-- The program id follows the instruction data. -/
  pid : RWin M b (dataOff b + 8 + dataLen b) 32
  pidFits : dataOff b + 8 + dataLen b + 32 ≤ b.size

theorem FullInput.first {M : Memory} {b : ByteArray} (inp : FullInput M b) (h : 0 < count b) :
    byteAt b 8 = 255 := by
  by_cases c : byteAt b (recOff b 0) = 255
  · exact c
  · exact absurd (inp.markers 0 h c) (by omega)

/-- Read windows survive the walk. -/
theorem Input.walk_read {M : Memory} {b : ByteArray} (inp : Input M b) {o k : Nat} (h : RWin M b o k) :
    ∀ n, n ≤ count b → RWin (walkMem M b n) (cleared b n) o k := by
  intro n
  induction n with
  | zero => intro _; exact h
  | succ n ih =>
    intro hn
    simp only [walkMem, cleared]
    split
    · have hle := recOff_le inp.wf hn
      have hs := recOff_succ_ge b n
      exact (ih (by omega)).put (inp.walk (inp.mark n (by omega)) n (by omega)).rwin
        (by rw [cleared_size]; omega) 0
    · exact ih (by omega)

/-- The walk has set the marker of every full record it passed to 0. -/
theorem cleared_mark {b : ByteArray} (wf : WellFormed b) {i n : Nat} (h : i < n) (hn : n ≤ count b)
    (full : byteAt b (recOff b i) = 255) : byteAt (cleared b n) (recOff b i) = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hs := recOff_succ_ge b n
    have hle := recOff_le wf hn
    simp only [cleared]
    by_cases e : i = n
    · subst e
      rw [ite_eq_left full]
      exact loadLE_storeLE_self _ _ _ _ (by rw [cleared_size]; omega) (by decide)
    · have hm := recOff_mono b (show i + 1 ≤ n by omega)
      have hs' := recOff_succ_ge b i
      split
      · show loadLE _ _ _ = _
        rw [loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega)]; exact ih (by omega) (by omega)
      · exact ih (by omega) (by omega)

theorem walkMem_rodata (M : Memory) (b : ByteArray) (n : Nat) : (walkMem M b n).rodata = M.rodata := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [walkMem]; split
                 · exact ih
                 · exact ih

end BytecodeProofs
