module

public import Kleinberg2002.Defs

/-! # Section 5: Refinement-Consistency

The analogue of Theorem 2.1 for Refinement-Consistency. -/

@[expose] public section

namespace Kleinberg2002

open scoped NNReal

variable {n : ℕ}

/-- **Section 5** (`thm:refinement`). There is no clustering function on `n ≥ 2` points that satisfies
Scale-Invariance, Richness and Refinement-Consistency. -/
theorem refinementConsistent_impossibility (hn : 2 ≤ n) (f : ClusteringFunction n) :
    ¬ (ScaleInvariant f ∧ Rich f ∧ RefinementConsistent f) := by
  sorry

/-- Refinement-Consistency on the class `𝒟`. -/
def RefinementConsistentOn (𝒟 : Set (DistanceFunction n)) (f : ClusteringFunction n) : Prop :=
  ∀ d ∈ 𝒟, ∀ d' ∈ 𝒟, IsTransformation (f d) d d' → f d' ≤ f d

/-- **Section 5** (`thm:refinement-metric`). The same for clustering functions defined on the metrics. -/
theorem refinementConsistent_impossibility_metric (hn : 2 ≤ n) (f : ClusteringFunction n) :
    ¬ (ScaleInvariantOn {d | d.IsMetric} f ∧ RichOn {d | d.IsMetric} f ∧
      RefinementConsistentOn {d | d.IsMetric} f) := by
  sorry


end Kleinberg2002
