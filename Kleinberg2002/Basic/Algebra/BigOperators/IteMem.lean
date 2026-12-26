module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic

/-! # The sum of a function with one value on a set and another outside -/

@[expose] public section

namespace Finset

theorem sum_ite_mem_const {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι) (a b : ℝ) :
    ∑ i, (if i ∈ T then a else b) = #T * a + (Fintype.card ι - #T) * b := by
  have h : #{i | i ∉ T} = Fintype.card ι - #T := by
    rw [← compl_filter, card_compl]; simp
  rw [sum_ite, sum_const, sum_const, h]
  simp [Nat.cast_sub T.card_le_univ]

end Finset
