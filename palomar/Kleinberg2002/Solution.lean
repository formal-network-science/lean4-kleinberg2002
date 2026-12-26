module

public import Kleinberg2002.Antichains.Theorem21
public import Kleinberg2002.Antichains.Theorem32
public import Kleinberg2002.CentroidBased.Theorem41
public import Kleinberg2002.Impossibility.DistanceStop
public import Kleinberg2002.Impossibility.KCluster
public import Kleinberg2002.Impossibility.ScaleStop
public import Kleinberg2002.Relaxing.NearRichness
public import Kleinberg2002.Relaxing.RefinementConsistency
public import Kleinberg2002.Relaxing.WeakConsistency

/-! # Kleinberg 2002: the proofs of the statements of record

Each theorem of `Kleinberg2002.Challenge`, word for word, proved from the library, of which this module
is the entry point. -/

public section

namespace Kleinberg2002Challenge

open Kleinberg2002
open scoped NNReal

variable {n : ℕ}

/-! ### Section 2: the impossibility theorem -/

/-- **Theorem 2.1.** For each `n ≥ 2`, there is no clustering function that satisfies
Scale-Invariance, Richness and Consistency. -/
theorem theorem2_1 (hn : 2 ≤ n) (f : ClusteringFunction n) :
    ¬ (ScaleInvariant f ∧ Rich f ∧ Consistent f) :=
  Kleinberg2002.theorem2_1 hn f

/-- **Theorem 2.2 (a).** For any `k ≥ 1` and `n ≥ k`, single-linkage with the `k`-cluster stopping
condition satisfies Scale-Invariance and Consistency. -/
theorem theorem2_2a {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ScaleInvariant (singleLinkage (kClusterStop k) : ClusteringFunction n) ∧
      Consistent (singleLinkage (kClusterStop k) : ClusteringFunction n) :=
  Kleinberg2002.theorem2_2a hk hkn

/-- **Theorem 2.2 (b).** For any positive `α < 1` and `n ≥ 3`, single-linkage with the scale-`α`
stopping condition satisfies Scale-Invariance and Richness. -/
theorem theorem2_2b {α : ℝ} (hα : 0 < α) (hα' : α < 1) (hn : 3 ≤ n) :
    ScaleInvariant (singleLinkage (scaleStop α) : ClusteringFunction n) ∧
      Rich (singleLinkage (scaleStop α) : ClusteringFunction n) :=
  Kleinberg2002.theorem2_2b hα hα' hn

set_option linter.unusedVariables false in
-- the paper takes `n ≥ 2`, which the proof does not use
/-- **Theorem 2.2 (c).** For any `r > 0` and `n ≥ 2`, single-linkage with the distance-`r` stopping
condition satisfies Richness and Consistency. -/
theorem theorem2_2c {r : ℝ} (hr : 0 < r) (hn : 2 ≤ n) :
    Rich (singleLinkage (distanceStop r) : ClusteringFunction n) ∧
      Consistent (singleLinkage (distanceStop r) : ClusteringFunction n) :=
  Kleinberg2002.theorem2_2c hr

/-- **Theorem 2.2 (b) for metrics.** On the metrics, single-linkage with the scale-`α` stopping
condition satisfies Richness exactly when `α (n - 1) ≥ 1`. -/
theorem theorem2_2b_metric {α : ℝ} (hα : 0 < α) (hα' : α < 1) (hn : 2 ≤ n) :
    RichOn {d | d.IsMetric} (singleLinkage (scaleStop α) : ClusteringFunction n) ↔
      1 ≤ α * (n - 1) :=
  Kleinberg2002.theorem2_2b_metric hα hα' hn

/-! ### Section 3: antichains of partitions -/

/-- **Theorem 3.1.** If a clustering function satisfies Scale-Invariance and Consistency, then its
range is an antichain. -/
theorem theorem3_1 (f : ClusteringFunction n) (hs : ScaleInvariant f) (hc : Consistent f) :
    IsAntichain (· ≤ ·) (Set.range f) :=
  Kleinberg2002.theorem3_1 f hs hc

/-- **Theorem 3.1 for metrics.** -/
theorem theorem3_1_metric (f : ClusteringFunction n) (hs : ScaleInvariantOn {d | d.IsMetric} f)
    (hc : ConsistentOn {d | d.IsMetric} f) :
    IsAntichain (· ≤ ·) (f '' {d | d.IsMetric}) :=
  Kleinberg2002.theorem3_1_metric f hs hc

/-- **Theorem 3.1 for `n` points in a Euclidean space.** -/
theorem theorem3_1_euclidean (m : ℕ) (f : ClusteringFunction n)
    (hs : ScaleInvariantOn {d | d.IsEuclidean m} f) (hc : ConsistentOn {d | d.IsEuclidean m} f) :
    IsAntichain (· ≤ ·) (f '' {d | d.IsEuclidean m}) :=
  Kleinberg2002.theorem3_1_euclidean m f hs hc

/-- **Theorem 3.2.** For every nonempty antichain `A` of partitions, there is a clustering function
that satisfies Scale-Invariance and Consistency and whose range is `A`. -/
theorem theorem3_2 (A : Set (Partition n)) (hA : IsAntichain (· ≤ ·) A) (hne : A.Nonempty) :
    ∃ f : ClusteringFunction n, ScaleInvariant f ∧ Consistent f ∧ Set.range f = A :=
  Kleinberg2002.theorem3_2 A hA hne

/-- **Theorems 3.1 and 3.2.** The ranges of the clustering functions that satisfy Scale-Invariance
and Consistency are the nonempty antichains of partitions. -/
theorem range_characterization (A : Set (Partition n)) :
    (∃ f : ClusteringFunction n, ScaleInvariant f ∧ Consistent f ∧ Set.range f = A) ↔
      IsAntichain (· ≤ ·) A ∧ A.Nonempty :=
  Kleinberg2002.range_characterization A

/-! ### Section 4: centroid-based clustering -/

/-- **Theorem 4.1.** For every `k ≥ 2`, for `n` sufficiently large relative to `k`, and for every
continuous, nondecreasing and unbounded `g : ℝ⁺ → ℝ⁺`, no `(k, g)`-centroid clustering function
satisfies Consistency. -/
theorem theorem4_1 {k : ℕ} (hk : 2 ≤ k) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ g : ℝ≥0 → ℝ≥0, Continuous g → Monotone g → ¬ BddAbove (Set.range g) →
      ∀ f : ClusteringFunction n, IsCentroidClustering k g f → ¬ Consistent f :=
  Kleinberg2002.theorem4_1 hk

/-! ### Section 5: relaxing the properties -/

/-- There is no clustering function on `n ≥ 2` points that satisfies Scale-Invariance, Richness and
Refinement-Consistency. -/
theorem refinementConsistent_impossibility (hn : 2 ≤ n) (f : ClusteringFunction n) :
    ¬ (ScaleInvariant f ∧ Rich f ∧ RefinementConsistent f) :=
  Kleinberg2002.refinementConsistent_impossibility hn f

/-- For `α ≥ 1`, single-linkage with the distance-`(α δ)` stopping condition, where `δ` is the
minimum distance, satisfies Scale-Invariance and Refinement-Consistency, and its range consists of
all partitions except the one in which each point forms its own cluster. -/
theorem minScale_nearRich {α : ℝ} (hα : 1 ≤ α) (hn : 2 ≤ n) :
    ScaleInvariant (singleLinkage (minScaleStop α) : ClusteringFunction n) ∧
      RefinementConsistent (singleLinkage (minScaleStop α) : ClusteringFunction n) ∧
      Set.range (singleLinkage (minScaleStop α) : ClusteringFunction n) = {⊥}ᶜ :=
  Kleinberg2002.minScale_nearRich hα hn

/-- On `n ≥ 3` points, some clustering function satisfies Scale-Invariance, Richness and the weaker
variant of Consistency: `f(d')` is a refinement of `f(d)`, or `f(d)` is one of `f(d')`. -/
theorem exists_weaklyConsistent (hn : 3 ≤ n) :
    ∃ f : ClusteringFunction n, ScaleInvariant f ∧ Rich f ∧ WeaklyConsistent f :=
  (Kleinberg2002.exists_weaklyConsistent hn).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

/-- On two points, no clustering function satisfies Scale-Invariance and Richness. -/
theorem scaleInvariant_rich_two (f : ClusteringFunction 2) : ¬ (ScaleInvariant f ∧ Rich f) :=
  Kleinberg2002.scaleInvariant_rich_two f

/-! ### Checks of the definitions -/

/-- With the distance-`r` stopping condition, two points are in the same cluster exactly when a chain
of points at successive distances at most `r` joins them. -/
theorem sameCluster_distanceStop (r : ℝ) (d : DistanceFunction n) (i j : Fin n) :
    SameCluster (singleLinkage (distanceStop r) d) i j ↔
      Relation.ReflTransGen (fun a b => d.dist a b ≤ r) i j :=
  Kleinberg2002.sameCluster_distanceStop r d i j

/-- With the `k`-cluster stopping condition, single-linkage has `k` clusters. -/
theorem card_kClusterStop {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (d : DistanceFunction n) :
    (singleLinkage (kClusterStop k) d).parts.card = k :=
  Kleinberg2002.card_kClusterStop hk hkn d

/-- For `1 ≤ k ≤ n` there are `(k, g)`-centroid clustering functions, and each partitions the points
into `k` clusters. -/
theorem isCentroidClustering_spec {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (g : ℝ≥0 → ℝ≥0) :
    (∃ f : ClusteringFunction n, IsCentroidClustering k g f) ∧
      ∀ f : ClusteringFunction n, IsCentroidClustering k g f → ∀ d, (f d).parts.card = k :=
  Kleinberg2002.isCentroidClustering_spec hk hkn g

end Kleinberg2002Challenge
