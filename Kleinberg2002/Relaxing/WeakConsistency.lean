module

public import Kleinberg2002.Relaxing.NearRichness

/-! # Section 5: the weaker variant of Consistency

A clustering function with Scale-Invariance, Richness and the weaker variant of Consistency, on three
points or more. On two points, Scale-Invariance and Richness exclude each other. -/

@[expose] public section

namespace Kleinberg2002

open scoped NNReal

variable {n : ℕ}

/-- **Section 5** (`thm:weak`). On `n ≥ 3` points, some clustering function satisfies Scale-Invariance,
Richness and the weaker variant of Consistency: `f(d')` is a refinement of `f(d)`, or `f(d)` is one of
`f(d')`. The function is also rich on the metrics. -/
theorem exists_weaklyConsistent (hn : 3 ≤ n) :
    ∃ f : ClusteringFunction n, ScaleInvariant f ∧ Rich f ∧ WeaklyConsistent f ∧
      RichOn {d | d.IsMetric} f := by
  sorry

/-- On two points, no clustering function satisfies Scale-Invariance and Richness (`rem:two-points`). -/
theorem scaleInvariant_rich_two (f : ClusteringFunction 2) : ¬ (ScaleInvariant f ∧ Rich f) := by
  sorry


end Kleinberg2002
