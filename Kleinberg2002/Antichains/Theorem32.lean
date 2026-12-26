module

public import Kleinberg2002.Antichains.SumOfPairs
public import Kleinberg2002.Antichains.Theorem31

/-! # Theorem 3.2: every nonempty antichain is a range

The `A`-sum-of-pairs function has the range `A`. With Theorem 3.1, the ranges of the clustering
functions that satisfy Scale-Invariance and Consistency are the nonempty antichains. The paper states
Theorem 3.2 for every antichain, but no clustering function has an empty range. -/

@[expose] public section

namespace Kleinberg2002

variable {n : ℕ}

/-- **Theorem 3.2** (`thm:3.2`). For every nonempty antichain `A` of partitions, there is a clustering
function that satisfies Scale-Invariance and Consistency and whose range is `A`. -/
theorem theorem3_2 (A : Set (Partition n)) (hA : IsAntichain (· ≤ ·) A) (hne : A.Nonempty) :
    ∃ f : ClusteringFunction n, ScaleInvariant f ∧ Consistent f ∧ Set.range f = A :=
  ⟨_, sumOfPairs_spec hA hne⟩

/-- **Theorem 3.2 for metrics** (`rem:metric-3.2`). -/
theorem theorem3_2_metric (A : Set (Partition n)) (hA : IsAntichain (· ≤ ·) A) (hne : A.Nonempty) :
    ∃ f : ClusteringFunction n, ScaleInvariantOn {d | d.IsMetric} f ∧
      ConsistentOn {d | d.IsMetric} f ∧ f '' {d | d.IsMetric} = A := by
  refine ⟨sumOfPairs A hne, scaleInvariant_sumOfPairs.on _, consistent_sumOfPairs.on _,
    Set.Subset.antisymm ?_ fun Γ hΓ => ?_⟩
  · rintro _ ⟨d, -, rfl⟩
    exact sumOfPairs_mem d
  · exact exists_isMetric_sumOfPairs_eq hA hΓ

/-- **Theorems 3.1 and 3.2** (`rem:characterization`). The ranges of the clustering functions that satisfy
Scale-Invariance and Consistency are the nonempty antichains of partitions. -/
theorem range_characterization (A : Set (Partition n)) :
    (∃ f : ClusteringFunction n, ScaleInvariant f ∧ Consistent f ∧ Set.range f = A) ↔
      IsAntichain (· ≤ ·) A ∧ A.Nonempty := by
  constructor
  · rintro ⟨f, hs, hc, rfl⟩
    obtain ⟨d, -⟩ := DistanceFunction.exists_isMetric n
    exact ⟨theorem3_1 f hs hc, ⟨f d, d, rfl⟩⟩
  · rintro ⟨hA, hne⟩
    exact theorem3_2 A hA hne

end Kleinberg2002
