module

public import Mathlib.Data.Fintype.Fin

/-! # The number of elements of `Fin n` with values in an interval -/

@[expose] public section

namespace Fin

theorem card_filter_val_Ico {n a b : ℕ} (hb : b ≤ n) :
    (Finset.univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < b).card = b - a := by
  have h : (Finset.univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < b).map Fin.valEmbedding =
      Finset.Ico a b := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
  rw [← Finset.card_map, h, Nat.card_Ico]

end Fin
