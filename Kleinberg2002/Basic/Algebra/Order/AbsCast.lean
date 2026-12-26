module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic

/-! # The distance between two natural numbers, as a real number -/

@[expose] public section

namespace Nat

theorem one_le_abs_cast_sub_cast {a b : ℕ} (h : a ≠ b) : (1 : ℝ) ≤ |(a : ℝ) - b| := by
  have h1 : (1 : ℤ) ≤ |(a : ℤ) - b| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast h))
  exact_mod_cast h1

theorem abs_cast_sub_cast_le {a b n : ℕ} (ha : a ≤ n) (hb : b ≤ n) : |(a : ℝ) - b| ≤ n :=
  abs_sub_le_of_nonneg_of_le a.cast_nonneg (cast_le.2 ha) b.cast_nonneg (cast_le.2 hb)

end Nat
