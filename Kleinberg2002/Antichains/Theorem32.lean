module

public import Kleinberg2002.Antichains.SumOfPairs

/-! # Theorem 3.2: every nonempty antichain is a range

The `A`-sum-of-pairs function is scale-invariant and consistent, and its range is `A`. -/

@[expose] public section

namespace Kleinberg2002

open scoped NNReal

variable {n : ℕ}

/-- **Theorem 3.2** (`thm:3.2`). For every nonempty antichain `A` of partitions, there is a clustering
function that satisfies Scale-Invariance and Consistency and whose range is `A`. -/
theorem theorem3_2 (A : Set (Partition n)) (hA : IsAntichain (· ≤ ·) A) (hne : A.Nonempty) :
    ∃ f : ClusteringFunction n, ScaleInvariant f ∧ Consistent f ∧ Set.range f = A := by
  sorry

/-- **Theorem 3.2 for metrics** (`rem:metric-3.2`). -/
theorem theorem3_2_metric (A : Set (Partition n)) (hA : IsAntichain (· ≤ ·) A) (hne : A.Nonempty) :
    ∃ f : ClusteringFunction n, ScaleInvariantOn {d | d.IsMetric} f ∧
      ConsistentOn {d | d.IsMetric} f ∧ f '' {d | d.IsMetric} = A := by
  sorry

/-- **Theorems 3.1 and 3.2** (`rem:characterization`). The ranges of the clustering functions that satisfy
Scale-Invariance and Consistency are the nonempty antichains of partitions. -/
theorem range_characterization (A : Set (Partition n)) :
    (∃ f : ClusteringFunction n, ScaleInvariant f ∧ Consistent f ∧ Set.range f = A) ↔
      IsAntichain (· ≤ ·) A ∧ A.Nonempty := by
  sorry


end Kleinberg2002
