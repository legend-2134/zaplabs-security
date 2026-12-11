/-!
# ZapLabs formal models: machine-integer prelude

Rust machine integers are modelled as mathematical `Nat` / `Int` values plus explicit range
predicates. Every Rust operation whose overflow behaviour matters is modelled exactly:

* `saturating_sub` / `saturating_add` -> `satSubU64`, `satAddI32`, `satSubI32`, `satSubI64`, ...
* `checked_add` / `checked_sub`        -> `Option`-returning functions (`none` = the Rust `Err`/`None`).
* plain `*` / `+` on `u128` under `overflow-checks = true` (all three `Cargo.toml` release profiles
  set it) -> a checked operation: overflow aborts the transaction, which the models treat as an error.
* `wrapping_add`                       -> `% 2^n`.

No Mathlib; pure Lean 4 core.
-/

namespace ZapLabs

def U16_MAX : Nat := 2 ^ 16 - 1
def U32_MOD : Nat := 2 ^ 32
def U64_MOD : Nat := 2 ^ 64
def U128_MOD : Nat := 2 ^ 128

def I32_MIN : Int := -(2 ^ 31)
def I32_MAX : Int := 2 ^ 31 - 1
def I64_MIN : Int := -(2 ^ 63)
def I64_MAX : Int := 2 ^ 63 - 1

/-- `x` fits in a Rust `u64`. -/
def IsU64 (x : Nat) : Prop := x < U64_MOD
/-- `x` fits in a Rust `i32`. -/
def IsI32 (x : Int) : Prop := I32_MIN ≤ x ∧ x ≤ I32_MAX
/-- `x` fits in a Rust `i64`. -/
def IsI64 (x : Int) : Prop := I64_MIN ≤ x ∧ x ≤ I64_MAX

instance (x : Int) : Decidable (IsI64 x) := by unfold IsI64; infer_instance
instance (x : Int) : Decidable (IsI32 x) := by unfold IsI32; infer_instance

/-- Clamp an unbounded integer into `[lo, hi]` (the semantics of Rust `saturating_*`). -/
def clamp (lo hi x : Int) : Int := if x < lo then lo else if hi < x then hi else x

/-- Rust `u64::saturating_sub` (Nat subtraction already truncates at 0). -/
def satSubU64 (a b : Nat) : Nat := a - b

/-- Rust `u64::checked_add`. -/
def checkedAddU64 (a b : Nat) : Option Nat := if a + b < U64_MOD then some (a + b) else none

/-- Rust `u64::checked_sub`. -/
def checkedSubU64 (a b : Nat) : Option Nat := if b ≤ a then some (a - b) else none

/-- Rust `i32::saturating_add`. -/
def satAddI32 (a b : Int) : Int := clamp I32_MIN I32_MAX (a + b)
/-- Rust `i32::saturating_sub`. -/
def satSubI32 (a b : Int) : Int := clamp I32_MIN I32_MAX (a - b)
/-- Rust `i64::saturating_sub`. -/
def satSubI64 (a b : Int) : Int := clamp I64_MIN I64_MAX (a - b)
/-- Rust `i64::saturating_add`. -/
def satAddI64 (a b : Int) : Int := clamp I64_MIN I64_MAX (a + b)
/-- Rust `i64::checked_add`. -/
def checkedAddI64 (a b : Int) : Option Int := if IsI64 (a + b) then some (a + b) else none


theorem clamp_ge_lo {lo hi x : Int} (h : lo ≤ hi) : lo ≤ clamp lo hi x := by
  unfold clamp; split <;> (try split) <;> omega

theorem clamp_le_hi {lo hi x : Int} (h : lo ≤ hi) : clamp lo hi x ≤ hi := by
  unfold clamp; split <;> (try split) <;> omega

theorem clamp_of_mem {lo hi x : Int} (h1 : lo ≤ x) (h2 : x ≤ hi) : clamp lo hi x = x := by
  unfold clamp; split <;> (try split) <;> omega

/-- Accepting a saturated i64 difference `now - last >= c` (with `c >= 0`) implies the true,
unbounded integer difference is `>= c`: saturation can only push the value toward 0 from below
(to `i64::MIN`, which is `< 0 <= c`) or clamp a huge positive value to `i64::MAX` (still `>= c`). -/
theorem satSubI64_ge_imp {a b c : Int} (hc : 0 ≤ c) (h : c ≤ satSubI64 a b) : c ≤ a - b := by
  unfold satSubI64 clamp I64_MIN I64_MAX at h
  split at h
  · omega
  · split at h <;> omega

end ZapLabs
