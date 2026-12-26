module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Operations

/-! # Reachability after one more edge -/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {s t x y : V}

/-- A path in `G` with one more edge `s t` either avoids the edge, or goes to one of its ends and
leaves from the other. -/
theorem reachable_sup_edge_iff :
    (G ⊔ edge s t).Reachable x y ↔
      G.Reachable x y ∨ (G.Reachable x s ∧ G.Reachable t y) ∨ (G.Reachable x t ∧ G.Reachable s y) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl (Reachable.refl _)
    | @cons u v w' hadj p ih =>
      rw [sup_adj, edge_adj] at hadj
      rcases hadj with hadj | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
      · rcases ih with ih | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hadj.reachable.trans ih)
        · exact Or.inr (Or.inl ⟨hadj.reachable.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hadj.reachable.trans h1, h2⟩)
      · rcases ih with ih | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨Reachable.refl _, ih⟩)
        · exact Or.inr (Or.inl ⟨Reachable.refl _, h2⟩)
        · exact Or.inl h2
      · rcases ih with ih | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨Reachable.refl _, ih⟩)
        · exact Or.inl h2
        · exact Or.inr (Or.inr ⟨Reachable.refl _, h2⟩)
  · have hst : (G ⊔ edge s t).Reachable s t := by
      by_cases h : s = t
      · subst h; exact Reachable.refl _
      · exact Adj.reachable (by simp [edge_adj, h])
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono le_sup_left
    · exact (h1.mono le_sup_left).trans (hst.trans (h2.mono le_sup_left))
    · exact (h1.mono le_sup_left).trans (hst.symm.trans (h2.mono le_sup_left))

end SimpleGraph
