module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Order.Prod.Lex.Basic

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Kleinberg2002/Challenge.lean`.

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `NetworkScience` or from any other repository of the collection. -/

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
