module

public import Mathlib.Data.List.TakeWhile
public import Mathlib.Order.Defs.LinearOrder

/-! # Prefixes of a strictly sorted list -/

@[expose] public section

namespace List

variable {α β : Type*} [LinearOrder β] {key : α → β} {L : List α}

/-- In a list with increasing keys, an element is in `L.takeWhile p` exactly when `p` holds for the
elements up to it. -/
theorem mem_takeWhile_iff_of_pairwise_lt (h : L.Pairwise fun a b => key a < key b) (p : α → Bool)
    {x : α} : x ∈ L.takeWhile p ↔ x ∈ L ∧ ∀ y ∈ L, key y ≤ key x → p y := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [pairwise_cons] at h
    by_cases hp : p a
    · rw [takeWhile_cons_of_pos hp, mem_cons, ih h.2]
      constructor
      · rintro (rfl | ⟨hx, hy⟩)
        · refine ⟨mem_cons_self, fun y hy hle => ?_⟩
          rcases mem_cons.1 hy with rfl | hy
          · exact hp
          · exact absurd hle (h.1 y hy).not_ge
        · refine ⟨mem_cons_of_mem _ hx, fun y hy' hle => ?_⟩
          rcases mem_cons.1 hy' with rfl | hy'
          · exact hp
          · exact hy y hy' hle
      · rintro ⟨hx, hy⟩
        rcases mem_cons.1 hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, fun y hy' => hy y (mem_cons_of_mem _ hy')⟩
    · rw [takeWhile_cons_of_neg hp]
      simp only [not_mem_nil, false_iff, not_and]
      intro hx H
      refine hp (H a mem_cons_self ?_)
      rcases mem_cons.1 hx with rfl | hx
      · exact le_rfl
      · exact (h.1 x hx).le

/-- In a list with increasing keys, the elements of a prefix precede the others. -/
theorem key_lt_of_mem_take_of_notMem (h : L.Pairwise fun a b => key a < key b) {m : ℕ} {x y : α}
    (hx : x ∈ L.take m) (hy : y ∈ L) (hy' : y ∉ L.take m) : key x < key y := by
  rw [← take_append_drop m L, pairwise_append] at h
  rw [← take_append_drop m L, mem_append] at hy
  exact h.2.2 x hx y (hy.resolve_left hy')

end List
