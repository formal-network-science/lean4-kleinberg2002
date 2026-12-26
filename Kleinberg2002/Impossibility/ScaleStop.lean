module

public import Kleinberg2002.Impossibility.SingleLinkage

/-! # Theorem 2.2 (b): the scale-`α` stopping condition

Single-linkage with the scale-`α` stopping condition is scale-invariant and rich. On the metrics it is
rich exactly when `α (n - 1) ≥ 1`. -/

@[expose] public section

namespace Kleinberg2002

open scoped NNReal

variable {n : ℕ}

/-- **Theorem 2.2 (b)** (`thm:2.2b`). For any positive `α < 1` and `n ≥ 3`, single-linkage with the
scale-`α` stopping condition satisfies Scale-Invariance and Richness. -/
theorem theorem2_2b {α : ℝ} (hα : 0 < α) (hα' : α < 1) (hn : 3 ≤ n) :
    ScaleInvariant (singleLinkage (scaleStop α) : ClusteringFunction n) ∧
      Rich (singleLinkage (scaleStop α) : ClusteringFunction n) := by
  sorry

/-- **Theorem 2.2 (b) for metrics** (`rem:metric-2.2b`). On the metrics, single-linkage with the
scale-`α` stopping condition satisfies Richness exactly when `α (n - 1) ≥ 1`. The paper states that its
results hold for metrics; this one fails when `α (n - 1) < 1`. -/
theorem theorem2_2b_metric {α : ℝ} (hα : 0 < α) (hα' : α < 1) (hn : 2 ≤ n) :
    RichOn {d | d.IsMetric} (singleLinkage (scaleStop α) : ClusteringFunction n) ↔
      1 ≤ α * (n - 1) := by
  sorry


end Kleinberg2002
