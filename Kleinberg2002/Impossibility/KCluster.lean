module

public import Kleinberg2002.Impossibility.SingleLinkage

/-! # Theorem 2.2 (a): the `k`-cluster stopping condition

Single-linkage with the `k`-cluster stopping condition is scale-invariant and consistent, and its range
is the set of all partitions into `k` clusters. -/

@[expose] public section

namespace Kleinberg2002

open scoped NNReal

variable {n : ℕ}

/-- **Theorem 2.2 (a)** (`thm:2.2a`). For any `k ≥ 1` and `n ≥ k`, single-linkage with the `k`-cluster
stopping condition satisfies Scale-Invariance and Consistency. -/
theorem theorem2_2a {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ScaleInvariant (singleLinkage (kClusterStop k) : ClusteringFunction n) ∧
      Consistent (singleLinkage (kClusterStop k) : ClusteringFunction n) := by
  sorry

/-- With the `k`-cluster stopping condition, single-linkage has `k` clusters. -/
theorem card_kClusterStop {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (d : DistanceFunction n) :
    (singleLinkage (kClusterStop k) d).parts.card = k := by
  sorry

/-- **Section 3** (`rem:k-range`). The range of single-linkage with the `k`-cluster stopping condition is
the set of all partitions into `k` sets, also when the distance functions are required to be metrics. -/
theorem range_kClusterStop {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Set.range (singleLinkage (kClusterStop k) : ClusteringFunction n) = {Γ | Γ.parts.card = k} ∧
      (singleLinkage (kClusterStop k) : ClusteringFunction n) '' {d | d.IsMetric} =
        {Γ | Γ.parts.card = k} := by
  sorry

/-- **Section 2** (`rem:tradeoff-k`). The `k`-cluster stopping condition does not produce all possible
partitions. -/
theorem not_rich_kClusterStop {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hn : 2 ≤ n) :
    ¬ Rich (singleLinkage (kClusterStop k) : ClusteringFunction n) := by
  sorry


end Kleinberg2002
