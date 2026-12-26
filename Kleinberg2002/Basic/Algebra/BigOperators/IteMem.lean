module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! # The sum of a function with three values -/

@[expose] public section

namespace Finset

/-- The sum of the function with the value `a` on `S`, `b` on `U` and `c` elsewhere. -/
theorem sum_ite_mem_ite_mem_const {ι : Type*} [Fintype ι] [DecidableEq ι] {S U : Finset ι}
    (h : Disjoint S U) (a b c : ℝ) :
    ∑ i, (if i ∈ S then a else if i ∈ U then b else c) =
      S.card * a + U.card * b + (Fintype.card ι - S.card - U.card) * c := by
  have h1 : ∀ i, (if i ∈ S then a else if i ∈ U then b else c) =
      c + (if i ∈ S then a - c else 0) + (if i ∈ U then b - c else 0) := fun i => by
    by_cases hS : i ∈ S
    · simp [hS, disjoint_left.1 h hS]
    · by_cases hU : i ∈ U <;> simp [hS, hU]
  simp only [h1, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, card_univ, nsmul_eq_mul]
  ring

end Finset
