module

public import Kleinberg2002.Impossibility.SingleLinkage

/-! # Section 5: Near-Richness

Single-linkage with the distance-`(α δ)` stopping condition reaches every partition but the one into
single points. -/

@[expose] public section

namespace Kleinberg2002

open scoped NNReal

variable {n : ℕ}

/-- **Section 5** (`ex:near-rich`). For `α ≥ 1`, single-linkage with the distance-`(α δ)` stopping
condition, where `δ` is the minimum distance, satisfies Scale-Invariance and Refinement-Consistency, and
its range consists of all partitions except the one in which each point forms its own cluster. -/
theorem minScale_nearRich {α : ℝ} (hα : 1 ≤ α) (hn : 2 ≤ n) :
    ScaleInvariant (singleLinkage (minScaleStop α) : ClusteringFunction n) ∧
      RefinementConsistent (singleLinkage (minScaleStop α) : ClusteringFunction n) ∧
      Set.range (singleLinkage (minScaleStop α) : ClusteringFunction n) = {⊥}ᶜ := by
  sorry

/-- **Section 5** (`ex:near-rich-metric`). On the metrics, the range is the same. -/
theorem minScale_nearRich_metric {α : ℝ} (hα : 1 ≤ α) (hn : 2 ≤ n) :
    (singleLinkage (minScaleStop α) : ClusteringFunction n) '' {d | d.IsMetric} = {⊥}ᶜ := by
  sorry


end Kleinberg2002
