module

public import Kleinberg2002.Defs

/-! # Theorem 3.1: the range is an antichain

Conforming distance functions, forcing pairs, and the theorem, for all distance functions, for the
metrics and for the distance functions of points in a Euclidean space. -/

@[expose] public section

namespace Kleinberg2002

open scoped NNReal

variable {n : ℕ}

/-- `d` `(a, b)`-conforms to `Γ`: distances are at most `a` within the clusters of `Γ` and at least `b`
between them. -/
def Conforms (d : DistanceFunction n) (a b : ℝ) (Γ : Partition n) : Prop :=
  (∀ i j, SameCluster Γ i j → d.dist i j ≤ a) ∧ ∀ i j, ¬ SameCluster Γ i j → b ≤ d.dist i j

/-- The pair `(a, b)` is `Γ`-forcing for a clustering function `f` on the class `𝒟`: `f(d) = Γ` for every
`d ∈ 𝒟` that `(a, b)`-conforms to `Γ`. -/
def ForcingOn (𝒟 : Set (DistanceFunction n)) (f : ClusteringFunction n) (Γ : Partition n) (a b : ℝ) :
    Prop :=
  ∀ d ∈ 𝒟, Conforms d a b Γ → f d = Γ

/-- **Proof of Theorem 3.1** (`clm:forcing`). If `f` satisfies Consistency, every partition in its range
has a forcing pair of positive numbers `a < b`. -/
theorem exists_forcingOn {𝒟 : Set (DistanceFunction n)} {f : ClusteringFunction n}
    (hc : ConsistentOn 𝒟 f) {Γ : Partition n} (hΓ : Γ ∈ f '' 𝒟) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ForcingOn 𝒟 f Γ a b := by
  sorry

/-- **Theorem 3.1** (`thm:3.1`). If a clustering function satisfies Scale-Invariance and Consistency,
then its range is an antichain. -/
theorem theorem3_1 (f : ClusteringFunction n) (hs : ScaleInvariant f) (hc : Consistent f) :
    IsAntichain (· ≤ ·) (Set.range f) := by
  sorry

/-- **Theorem 3.1 for metrics** (`rem:restricted-metric`). -/
theorem theorem3_1_metric (f : ClusteringFunction n) (hs : ScaleInvariantOn {d | d.IsMetric} f)
    (hc : ConsistentOn {d | d.IsMetric} f) :
    IsAntichain (· ≤ ·) (f '' {d | d.IsMetric}) := by
  sorry

/-- **Theorem 3.1 for `n` points in a Euclidean space** (`rem:restricted-euclidean`), of a given
dimension `m`. -/
theorem theorem3_1_euclidean (m : ℕ) (f : ClusteringFunction n)
    (hs : ScaleInvariantOn {d | d.IsEuclidean m} f) (hc : ConsistentOn {d | d.IsEuclidean m} f) :
    IsAntichain (· ≤ ·) (f '' {d | d.IsEuclidean m}) := by
  sorry

/-- **Theorem 3.1 for `n` points in a Euclidean space** (`rem:restricted-euclidean-any`), of any
dimension. -/
theorem theorem3_1_euclidean_any (f : ClusteringFunction n)
    (hs : ScaleInvariantOn {d | ∃ m, d.IsEuclidean m} f)
    (hc : ConsistentOn {d | ∃ m, d.IsEuclidean m} f) :
    IsAntichain (· ≤ ·) (f '' {d | ∃ m, d.IsEuclidean m}) := by
  sorry


end Kleinberg2002
