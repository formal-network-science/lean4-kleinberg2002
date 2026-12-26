module

public import Kleinberg2002.CentroidBased.Basic

/-! # Theorem 4.1: centroid-based clustering is not consistent

For `n` large relative to `k`, no `(k, g)`-centroid clustering function satisfies Consistency. -/

@[expose] public section

namespace Kleinberg2002

open scoped NNReal

variable {n : ℕ}

/-- The `(k, g)`-centroid clustering functions of a class `𝒟` of distance functions. -/
def IsCentroidClusteringOn (𝒟 : Set (DistanceFunction n)) (k : ℕ) (g : ℝ≥0 → ℝ≥0)
    (f : ClusteringFunction n) : Prop :=
  ∀ d ∈ 𝒟, ∃ T : Finset (Fin n), T.card = k ∧
    (∀ T' : Finset (Fin n), T'.card = k → centroidCost g d T ≤ centroidCost g d T') ∧
    ∃ c : Fin n → Fin n, (∀ i, c i ∈ T ∧ ∀ j ∈ T, d.dist i (c i) ≤ d.dist i j) ∧
      ∀ i j, SameCluster (f d) i j ↔ c i = c j

/-- **Theorem 4.1 for metrics** (`rem:metric-4.1`), with the bound `n ≥ k + 6`. -/
theorem theorem4_1_metric {k : ℕ} (hk : 2 ≤ k) (hn : k + 6 ≤ n) {g : ℝ≥0 → ℝ≥0} (hg : Continuous g)
    (hmono : Monotone g) (hunb : ¬ BddAbove (Set.range g)) (f : ClusteringFunction n)
    (hf : IsCentroidClusteringOn {d | d.IsMetric} k g f) : ¬ ConsistentOn {d | d.IsMetric} f := by
  sorry

/-- **Theorem 4.1** (`thm:4.1`). For every `k ≥ 2`, for `n` sufficiently large relative to `k`, and for
every continuous, nondecreasing and unbounded `g : ℝ⁺ → ℝ⁺`, no `(k, g)`-centroid clustering function
satisfies Consistency. -/
theorem theorem4_1 {k : ℕ} (hk : 2 ≤ k) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ g : ℝ≥0 → ℝ≥0, Continuous g → Monotone g → ¬ BddAbove (Set.range g) →
      ∀ f : ClusteringFunction n, IsCentroidClustering k g f → ¬ Consistent f := by
  sorry

/-- **Section 4** (`rem:k-median`). The `k`-median function, with `g` the identity, does not satisfy
Consistency for `n ≥ k + 6`. -/
theorem kMedian_not_consistent {k : ℕ} (hk : 2 ≤ k) (hn : k + 6 ≤ n) (f : ClusteringFunction n)
    (hf : IsCentroidClustering k id f) : ¬ Consistent f := by
  sorry

/-- **Section 4** (`rem:k-means`). The `k`-means function, with `g(d) = d²`, does not satisfy Consistency
for `n ≥ k + 6`. -/
theorem kMeans_not_consistent {k : ℕ} (hk : 2 ≤ k) (hn : k + 6 ≤ n) (f : ClusteringFunction n)
    (hf : IsCentroidClustering k (fun x => x ^ 2) f) : ¬ Consistent f := by
  sorry


end Kleinberg2002
