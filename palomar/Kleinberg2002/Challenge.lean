module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Order.Prod.Lex.Basic

/-! # Kleinberg 2002: the statements of record

J. Kleinberg, *An Impossibility Theorem for Clustering*, Advances in Neural Information Processing
Systems 15 (NIPS 2002), 463-470,
<https://proceedings.neurips.cc/paper_files/paper/2002/hash/43e4e6a6f341e00671e123714de019a8-Abstract.html>.

## Conventions

- The points are `S = {1, …, n}`, here `Fin n`. A distance function is nonnegative, symmetric, and
  zero exactly between a point and itself. The triangle inequality is not required.
- A partition of `S` is a `Finpartition` of the set of all points, and `Γ' ≤ Γ` says that `Γ'` is a
  refinement of `Γ`. The least partition `⊥` has one cluster per point. A set `A` of partitions is an
  antichain when `IsAntichain (· ≤ ·) A`.
- `Range(f)` is `Set.range f`. Scale-Invariance, Richness and Consistency are `ScaleInvariant`,
  `Rich` and `Consistent`. For clustering functions defined only on a class of distance functions
  they are `ScaleInvariantOn`, `RichOn` and `ConsistentOn`, and the range is the image of the class.
- Single-linkage adds the edges of the complete graph by nondecreasing distance, ties broken
  lexicographically, up to a stopping condition. The clusters are the connected components.
- A `(k, g)`-centroid clustering function is any function that chooses `k` centroids of least cost and
  assigns each point to a closest one: the theorem holds however ties are broken.

## The statements

- `theorem2_1`: no clustering function on `n ≥ 2` points has Scale-Invariance, Richness and
  Consistency. `theorem2_2a`, `theorem2_2b`, `theorem2_2c`: single-linkage has any two of them, with a
  suitable stopping condition.
- `theorem2_2b_metric`: the paper says that its results still hold when distance functions are
  required to be metrics. For Theorem 2.2(b) this is so exactly when `α (n - 1) ≥ 1`.
- `theorem3_1`: under Scale-Invariance and Consistency, the range is an antichain. The same holds for
  functions defined only on the metrics (`theorem3_1_metric`), or only on the distance functions of
  `n` points of a Euclidean space (`theorem3_1_euclidean`).
- `theorem3_2`: every nonempty antichain is the range of such a function. The paper says "every
  antichain", but no function has an empty range. `range_characterization` is the two together.
- `theorem4_1`: for `k ≥ 2`, `g` continuous, nondecreasing and unbounded, and `n` large enough in terms
  of `k` alone, no `(k, g)`-centroid clustering function is consistent.
- Section 5: `refinementConsistent_impossibility`, the analogue of Theorem 2.1 for
  Refinement-Consistency; `minScale_nearRich`, single-linkage with the distance-`(α δ)` stopping
  condition reaches every partition but the one into single points; `exists_weaklyConsistent`, with
  the weaker variant the three properties are compatible. This needs `n ≥ 3`: on two points
  Scale-Invariance and Richness exclude each other (`scaleInvariant_rich_two`).
- The last statements check the definitions: which points single-linkage puts together with the
  distance-`r` stopping condition, how many clusters it has with the `k`-cluster one, and that
  `(k, g)`-centroid clustering functions exist and give `k` clusters. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

namespace Kleinberg2002

open scoped NNReal

variable {n : ℕ}

/-! ### Section 2: distance functions, partitions and clustering functions -/

/-- A distance function on the points `S = {1, …, n}`: nonnegative, zero exactly between a point and
itself, and symmetric. The triangle inequality is not required. -/
@[ext] structure DistanceFunction (n : ℕ) where
  /-- The distance `d(i, j)`. -/
  dist : Fin n → Fin n → ℝ
  nonneg : ∀ i j, 0 ≤ dist i j
  eq_zero_iff : ∀ i j, dist i j = 0 ↔ i = j
  symm : ∀ i j, dist i j = dist j i

/-- The distance function `α · d`, for `α > 0`. -/
def DistanceFunction.scale (d : DistanceFunction n) (α : ℝ) (hα : 0 < α) : DistanceFunction n where
  dist i j := α * d.dist i j
  nonneg i j := mul_nonneg hα.le (d.nonneg i j)
  eq_zero_iff i j := by simp [hα.ne', d.eq_zero_iff]
  symm i j := by rw [d.symm]

/-- `d` is a metric: it satisfies the triangle inequality. -/
def DistanceFunction.IsMetric (d : DistanceFunction n) : Prop :=
  ∀ i j k, d.dist i k ≤ d.dist i j + d.dist j k

/-- `d` arises from `n` points in the Euclidean space of dimension `m`. -/
def DistanceFunction.IsEuclidean (m : ℕ) (d : DistanceFunction n) : Prop :=
  ∃ x : Fin n → EuclideanSpace ℝ (Fin m), ∀ i j, d.dist i j = Dist.dist (x i) (x j)

/-- A partition `Γ` of `S`; the sets in `Γ` are its clusters. The order `Γ' ≤ Γ` of Mathlib is
refinement: every set of `Γ'` is contained in a set of `Γ`. -/
abbrev Partition (n : ℕ) := Finpartition (Finset.univ : Finset (Fin n))

/-- `i` and `j` belong to the same cluster of `Γ`. -/
def SameCluster (Γ : Partition n) (i j : Fin n) : Prop := ∃ C ∈ Γ.parts, i ∈ C ∧ j ∈ C

/-- A clustering function takes a distance function on `S` and returns a partition of `S`. -/
abbrev ClusteringFunction (n : ℕ) := DistanceFunction n → Partition n

/-- `d'` is a `Γ`-transformation of `d`: it does not increase the distances within the clusters of
`Γ`, and does not decrease the distances between them. -/
def IsTransformation (Γ : Partition n) (d d' : DistanceFunction n) : Prop :=
  (∀ i j, SameCluster Γ i j → d'.dist i j ≤ d.dist i j) ∧
    ∀ i j, ¬ SameCluster Γ i j → d.dist i j ≤ d'.dist i j

/-- Scale-Invariance: `f(α · d) = f(d)`. -/
def ScaleInvariant (f : ClusteringFunction n) : Prop :=
  ∀ (d : DistanceFunction n) (α : ℝ) (hα : 0 < α), f (d.scale α hα) = f d

/-- Richness: every partition of `S` is in `Range(f)`. -/
def Rich (f : ClusteringFunction n) : Prop := Set.range f = Set.univ

/-- Consistency: if `f(d) = Γ` and `d'` is a `Γ`-transformation of `d`, then `f(d') = Γ`. -/
def Consistent (f : ClusteringFunction n) : Prop :=
  ∀ d d', IsTransformation (f d) d d' → f d' = f d

/-! The same properties for a clustering function defined only on a class `𝒟` of distance functions,
such as the metrics: they say nothing about the values of `f` outside `𝒟`. -/

/-- Scale-Invariance on the class `𝒟`. -/
def ScaleInvariantOn (𝒟 : Set (DistanceFunction n)) (f : ClusteringFunction n) : Prop :=
  ∀ d ∈ 𝒟, ∀ (α : ℝ) (hα : 0 < α), d.scale α hα ∈ 𝒟 → f (d.scale α hα) = f d

/-- Richness on the class `𝒟`. -/
def RichOn (𝒟 : Set (DistanceFunction n)) (f : ClusteringFunction n) : Prop := f '' 𝒟 = Set.univ

/-- Consistency on the class `𝒟`. -/
def ConsistentOn (𝒟 : Set (DistanceFunction n)) (f : ClusteringFunction n) : Prop :=
  ∀ d ∈ 𝒟, ∀ d' ∈ 𝒟, IsTransformation (f d) d d' → f d' = f d

/-! ### Section 2: single-linkage -/

open Classical in
/-- The edges `(i, j)`, `i < j`, of the weighted complete graph `G_d`, ordered by nondecreasing
weight `d(i, j)`, with ties broken lexicographically. -/
noncomputable def edgeList (d : DistanceFunction n) : List (Fin n × Fin n) :=
  (((Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2).image
    fun e => toLex (d.dist e.1 e.2, toLex e)).sort).map fun w => ofLex (ofLex w).2

/-- The graph on `S` with the edges of a list. -/
def graphOf (L : List (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => (i, j) ∈ L

open Classical in
/-- The partition of `S` into the connected components of a graph. -/
noncomputable def components (G : SimpleGraph (Fin n)) : Partition n :=
  Finpartition.ofSetoid G.reachableSetoid

/-- Single-linkage with a stopping condition, given as the number `stop d` of edges added before it
is reached: the clusters are the connected components of the graph `H_d` of these edges. -/
noncomputable def singleLinkage (stop : DistanceFunction n → ℕ) : ClusteringFunction n :=
  fun d => components (graphOf ((edgeList d).take (stop d)))

/-- The `k`-cluster stopping condition: stop when the subgraph first has `k` components. It is meant for
`1 ≤ k ≤ n`; when no number of edges gives `k` components, the value is `0`. -/
noncomputable def kClusterStop (k : ℕ) (d : DistanceFunction n) : ℕ :=
  sInf {m | (components (graphOf ((edgeList d).take m))).parts.card = k}

open Classical in
/-- The distance-`r` stopping condition: only add edges of weight at most `r`. -/
noncomputable def distanceStop (r : ℝ) (d : DistanceFunction n) : ℕ :=
  ((edgeList d).takeWhile fun e => d.dist e.1 e.2 ≤ r).length

/-- `ρ* = max d(i, j)`, the maximum pairwise distance. -/
noncomputable def DistanceFunction.maxDist (d : DistanceFunction n) : ℝ :=
  ⨆ e : Fin n × Fin n, d.dist e.1 e.2

/-- The scale-`α` stopping condition: only add edges of weight at most `α ρ*`. -/
noncomputable def scaleStop (α : ℝ) (d : DistanceFunction n) : ℕ := distanceStop (α * d.maxDist) d

/-! ### Section 4: centroid-based clustering -/

/-- `d(i, T) = min_{j ∈ T} d(i, j)`, the distance from `i` to the closest point of `T`. -/
noncomputable def DistanceFunction.distTo (d : DistanceFunction n) (i : Fin n) (T : Finset (Fin n)) :
    ℝ≥0 :=
  ⨅ j : T, ⟨d.dist i j, d.nonneg i j⟩

/-- The objective function `Λ(T) = ∑ i, g(d(i, T))` of a set `T` of centroids. -/
noncomputable def centroidCost (g : ℝ≥0 → ℝ≥0) (d : DistanceFunction n) (T : Finset (Fin n)) : ℝ≥0 :=
  ∑ i, g (d.distTo i T)

/-- `Γ` is a result of `(k, g)`-centroid clustering for `d`: there are a set `T` of `k` centroids that
minimizes the objective function, and an assignment `c` of each point to a closest element of `T`, such
that the clusters of `Γ` are the sets of points assigned to the same centroid. -/
def IsCentroidPartition (k : ℕ) (g : ℝ≥0 → ℝ≥0) (d : DistanceFunction n) (Γ : Partition n) : Prop :=
  ∃ T : Finset (Fin n), T.card = k ∧
    (∀ T' : Finset (Fin n), T'.card = k → centroidCost g d T ≤ centroidCost g d T') ∧
    ∃ c : Fin n → Fin n, (∀ i, c i ∈ T ∧ ∀ j ∈ T, d.dist i (c i) ≤ d.dist i j) ∧
      ∀ i j, SameCluster Γ i j ↔ c i = c j

/-- `f` is a `(k, g)`-centroid clustering function. Every way to break the ties, between sets of
centroids and between closest centroids, is allowed. -/
def IsCentroidClustering (k : ℕ) (g : ℝ≥0 → ℝ≥0) (f : ClusteringFunction n) : Prop :=
  ∀ d, IsCentroidPartition k g d (f d)

/-! ### Section 5: relaxations of Consistency -/

/-- Refinement-Consistency: if `d'` is an `f(d)`-transformation of `d`, then `f(d')` is a refinement
of `f(d)`. -/
def RefinementConsistent (f : ClusteringFunction n) : Prop :=
  ∀ d d', IsTransformation (f d) d d' → f d' ≤ f d

/-- The weaker variant: if `d'` is an `f(d)`-transformation of `d`, then one of `f(d)` and `f(d')` is
a refinement of the other. -/
def WeaklyConsistent (f : ClusteringFunction n) : Prop :=
  ∀ d d', IsTransformation (f d) d d' → f d' ≤ f d ∨ f d ≤ f d'

/-- `δ = min d(i, j)`, the minimum distance between two distinct points. -/
noncomputable def DistanceFunction.minDist (d : DistanceFunction n) : ℝ :=
  ⨅ e : {e : Fin n × Fin n // e.1 ≠ e.2}, d.dist e.1.1 e.1.2

/-- The distance-`(α δ)` stopping condition: only add edges of weight at most `α δ`. -/
noncomputable def minScaleStop (α : ℝ) (d : DistanceFunction n) : ℕ := distanceStop (α * d.minDist) d

end Kleinberg2002

-- END SHARED DEFINITIONS

namespace Kleinberg2002Challenge

open Kleinberg2002
open scoped NNReal

variable {n : ℕ}

/-! ### Section 2: the impossibility theorem -/

/-- **Theorem 2.1.** For each `n ≥ 2`, there is no clustering function that satisfies
Scale-Invariance, Richness and Consistency. -/
theorem theorem2_1 (hn : 2 ≤ n) (f : ClusteringFunction n) :
    ¬ (ScaleInvariant f ∧ Rich f ∧ Consistent f) := by
  sorry

/-- **Theorem 2.2 (a).** For any `k ≥ 1` and `n ≥ k`, single-linkage with the `k`-cluster stopping
condition satisfies Scale-Invariance and Consistency. -/
theorem theorem2_2a {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ScaleInvariant (singleLinkage (kClusterStop k) : ClusteringFunction n) ∧
      Consistent (singleLinkage (kClusterStop k) : ClusteringFunction n) := by
  sorry

/-- **Theorem 2.2 (b).** For any positive `α < 1` and `n ≥ 3`, single-linkage with the scale-`α`
stopping condition satisfies Scale-Invariance and Richness. -/
theorem theorem2_2b {α : ℝ} (hα : 0 < α) (hα' : α < 1) (hn : 3 ≤ n) :
    ScaleInvariant (singleLinkage (scaleStop α) : ClusteringFunction n) ∧
      Rich (singleLinkage (scaleStop α) : ClusteringFunction n) := by
  sorry

/-- **Theorem 2.2 (c).** For any `r > 0` and `n ≥ 2`, single-linkage with the distance-`r` stopping
condition satisfies Richness and Consistency. -/
theorem theorem2_2c {r : ℝ} (hr : 0 < r) (hn : 2 ≤ n) :
    Rich (singleLinkage (distanceStop r) : ClusteringFunction n) ∧
      Consistent (singleLinkage (distanceStop r) : ClusteringFunction n) := by
  sorry

/-- **Theorem 2.2 (b) for metrics.** On the metrics, single-linkage with the scale-`α` stopping
condition satisfies Richness exactly when `α (n - 1) ≥ 1`. -/
theorem theorem2_2b_metric {α : ℝ} (hα : 0 < α) (hα' : α < 1) (hn : 2 ≤ n) :
    RichOn {d | d.IsMetric} (singleLinkage (scaleStop α) : ClusteringFunction n) ↔
      1 ≤ α * (n - 1) := by
  sorry

/-! ### Section 3: antichains of partitions -/

/-- **Theorem 3.1.** If a clustering function satisfies Scale-Invariance and Consistency, then its
range is an antichain. -/
theorem theorem3_1 (f : ClusteringFunction n) (hs : ScaleInvariant f) (hc : Consistent f) :
    IsAntichain (· ≤ ·) (Set.range f) := by
  sorry

/-- **Theorem 3.1 for metrics.** -/
theorem theorem3_1_metric (f : ClusteringFunction n) (hs : ScaleInvariantOn {d | d.IsMetric} f)
    (hc : ConsistentOn {d | d.IsMetric} f) :
    IsAntichain (· ≤ ·) (f '' {d | d.IsMetric}) := by
  sorry

/-- **Theorem 3.1 for `n` points in a Euclidean space.** -/
theorem theorem3_1_euclidean (m : ℕ) (f : ClusteringFunction n)
    (hs : ScaleInvariantOn {d | d.IsEuclidean m} f) (hc : ConsistentOn {d | d.IsEuclidean m} f) :
    IsAntichain (· ≤ ·) (f '' {d | d.IsEuclidean m}) := by
  sorry

/-- **Theorem 3.2.** For every nonempty antichain `A` of partitions, there is a clustering function
that satisfies Scale-Invariance and Consistency and whose range is `A`. -/
theorem theorem3_2 (A : Set (Partition n)) (hA : IsAntichain (· ≤ ·) A) (hne : A.Nonempty) :
    ∃ f : ClusteringFunction n, ScaleInvariant f ∧ Consistent f ∧ Set.range f = A := by
  sorry

/-- **Theorems 3.1 and 3.2.** The ranges of the clustering functions that satisfy Scale-Invariance
and Consistency are the nonempty antichains of partitions. -/
theorem range_characterization (A : Set (Partition n)) :
    (∃ f : ClusteringFunction n, ScaleInvariant f ∧ Consistent f ∧ Set.range f = A) ↔
      IsAntichain (· ≤ ·) A ∧ A.Nonempty := by
  sorry

/-! ### Section 4: centroid-based clustering -/

/-- **Theorem 4.1.** For every `k ≥ 2`, for `n` sufficiently large relative to `k`, and for every
continuous, nondecreasing and unbounded `g : ℝ⁺ → ℝ⁺`, no `(k, g)`-centroid clustering function
satisfies Consistency. -/
theorem theorem4_1 {k : ℕ} (hk : 2 ≤ k) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ g : ℝ≥0 → ℝ≥0, Continuous g → Monotone g → ¬ BddAbove (Set.range g) →
      ∀ f : ClusteringFunction n, IsCentroidClustering k g f → ¬ Consistent f := by
  sorry

/-! ### Section 5: relaxing the properties -/

/-- There is no clustering function on `n ≥ 2` points that satisfies Scale-Invariance, Richness and
Refinement-Consistency. -/
theorem refinementConsistent_impossibility (hn : 2 ≤ n) (f : ClusteringFunction n) :
    ¬ (ScaleInvariant f ∧ Rich f ∧ RefinementConsistent f) := by
  sorry

/-- For `α ≥ 1`, single-linkage with the distance-`(α δ)` stopping condition, where `δ` is the
minimum distance, satisfies Scale-Invariance and Refinement-Consistency, and its range consists of
all partitions except the one in which each point forms its own cluster. -/
theorem minScale_nearRich {α : ℝ} (hα : 1 ≤ α) (hn : 2 ≤ n) :
    ScaleInvariant (singleLinkage (minScaleStop α) : ClusteringFunction n) ∧
      RefinementConsistent (singleLinkage (minScaleStop α) : ClusteringFunction n) ∧
      Set.range (singleLinkage (minScaleStop α) : ClusteringFunction n) = {⊥}ᶜ := by
  sorry

/-- On `n ≥ 3` points, some clustering function satisfies Scale-Invariance, Richness and the weaker
variant of Consistency: `f(d')` is a refinement of `f(d)`, or `f(d)` is one of `f(d')`. -/
theorem exists_weaklyConsistent (hn : 3 ≤ n) :
    ∃ f : ClusteringFunction n, ScaleInvariant f ∧ Rich f ∧ WeaklyConsistent f := by
  sorry

/-- On two points, no clustering function satisfies Scale-Invariance and Richness. -/
theorem scaleInvariant_rich_two (f : ClusteringFunction 2) : ¬ (ScaleInvariant f ∧ Rich f) := by
  sorry

/-! ### Checks of the definitions -/

/-- With the distance-`r` stopping condition, two points are in the same cluster exactly when a chain
of points at successive distances at most `r` joins them. -/
theorem sameCluster_distanceStop (r : ℝ) (d : DistanceFunction n) (i j : Fin n) :
    SameCluster (singleLinkage (distanceStop r) d) i j ↔
      Relation.ReflTransGen (fun a b => d.dist a b ≤ r) i j := by
  sorry

/-- With the `k`-cluster stopping condition, single-linkage has `k` clusters. -/
theorem card_kClusterStop {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (d : DistanceFunction n) :
    (singleLinkage (kClusterStop k) d).parts.card = k := by
  sorry

/-- For `1 ≤ k ≤ n` there are `(k, g)`-centroid clustering functions, and each partitions the points
into `k` clusters. -/
theorem isCentroidClustering_spec {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (g : ℝ≥0 → ℝ≥0) :
    (∃ f : ClusteringFunction n, IsCentroidClustering k g f) ∧
      ∀ f : ClusteringFunction n, IsCentroidClustering k g f → ∀ d, (f d).parts.card = k := by
  sorry

end Kleinberg2002Challenge
