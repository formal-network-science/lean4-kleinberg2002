module

public import Kleinberg2002.Impossibility.SingleLinkage

/-! # Theorem 2.2 (c): the distance-`r` stopping condition

Single-linkage with the distance-`r` stopping condition is rich and consistent. It is not
scale-invariant, but satisfies a relaxation of Scale-Invariance. -/

@[expose] public section

namespace Kleinberg2002

open scoped NNReal

variable {n : ℕ}

/-- **Theorem 2.2 (c)** (`thm:2.2c`). For any `r > 0` and `n ≥ 2`, single-linkage with the distance-`r`
stopping condition satisfies Richness and Consistency. -/
theorem theorem2_2c {r : ℝ} (hr : 0 < r) :
    Rich (singleLinkage (distanceStop r) : ClusteringFunction n) ∧
      Consistent (singleLinkage (distanceStop r) : ClusteringFunction n) := by
  sorry

/-- **Theorem 2.2 (c) for metrics** (`rem:metric-2.2c`): Richness. Consistency on the metrics follows from
Consistency. -/
theorem theorem2_2c_metric {r : ℝ} (hr : 0 < r) :
    RichOn {d | d.IsMetric} (singleLinkage (distanceStop r) : ClusteringFunction n) := by
  sorry

/-- **Section 2** (`rem:tradeoff-r`). The distance-`r` stopping condition builds in a fundamental length
scale, and hence is not scale-invariant. -/
theorem not_scaleInvariant_distanceStop {r : ℝ} (hr : 0 < r) (hn : 2 ≤ n) :
    ¬ ScaleInvariant (singleLinkage (distanceStop r) : ClusteringFunction n) := by
  sorry

/-- **Section 5** (`rem:distance-r-refines`). Single-linkage with the distance-`r` stopping condition
satisfies a relaxation of Scale-Invariance: if `α > 1`, then `f(α · d)` is a refinement of `f(d)`. -/
theorem singleLinkage_distanceStop_scale_le {r : ℝ} {α : ℝ} (hα : 1 < α) (d : DistanceFunction n) :
    singleLinkage (distanceStop r) (d.scale α (zero_lt_one.trans hα)) ≤
      singleLinkage (distanceStop r) d := by
  sorry


end Kleinberg2002
