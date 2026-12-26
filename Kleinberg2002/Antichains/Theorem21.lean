module

public import Kleinberg2002.Antichains.Theorem31

/-! # Theorem 2.1: the impossibility theorem

Theorem 2.1 follows from Theorem 3.1, since the partitions of two points or more do not form an
antichain. -/

@[expose] public section

namespace Kleinberg2002

open scoped NNReal

variable {n : ℕ}

/-- **Section 3** (`rem:not-antichain`). For a set of `n ≥ 2` points, the collection of all partitions
does not form an antichain. -/
theorem not_isAntichain_univ (hn : 2 ≤ n) : ¬ IsAntichain (· ≤ ·) (Set.univ : Set (Partition n)) := by
  sorry

/-- **Theorem 2.1** (`thm:2.1`). For each `n ≥ 2`, there is no clustering function that satisfies
Scale-Invariance, Richness and Consistency. -/
theorem theorem2_1 (hn : 2 ≤ n) (f : ClusteringFunction n) :
    ¬ (ScaleInvariant f ∧ Rich f ∧ Consistent f) := by
  sorry

/-- **Theorem 2.1 for metrics** (`rem:metric-2.1`). -/
theorem theorem2_1_metric (hn : 2 ≤ n) (f : ClusteringFunction n) :
    ¬ (ScaleInvariantOn {d | d.IsMetric} f ∧ RichOn {d | d.IsMetric} f ∧
      ConsistentOn {d | d.IsMetric} f) := by
  sorry

/-- **Theorem 2.1 for `n` points in a Euclidean space** (`rem:euclidean-2.1`). -/
theorem theorem2_1_euclidean (hn : 2 ≤ n) (m : ℕ) (f : ClusteringFunction n) :
    ¬ (ScaleInvariantOn {d | d.IsEuclidean m} f ∧ RichOn {d | d.IsEuclidean m} f ∧
      ConsistentOn {d | d.IsEuclidean m} f) := by
  sorry


end Kleinberg2002
