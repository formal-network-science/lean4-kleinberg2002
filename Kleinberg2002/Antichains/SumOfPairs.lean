module

public import Kleinberg2002.Defs

/-! # The `A`-sum-of-pairs clustering function

The function that minimizes the sum of the distances within clusters over an antichain `A` of
partitions. -/

@[expose] public section

namespace Kleinberg2002

open scoped NNReal

variable {n : ℕ}

open Classical in
/-- The objective function `Φ_d(Γ)`: the sum of the distances between all pairs of points in the same
cluster of `Γ`. -/
noncomputable def pairSum (d : DistanceFunction n) (Γ : Partition n) : ℝ :=
  ∑ e : Fin n × Fin n with e.1 < e.2 ∧ SameCluster Γ e.1 e.2, d.dist e.1 e.2

open Classical in
/-- The word of a partition: the `i`-th letter is the least point of the cluster of `i`. Ties between
partitions are broken by the lexicographic order of their words. -/
noncomputable def word (Γ : Partition n) : Lex (Fin n → Fin n) :=
  toLex fun i => (Γ.part i).min' ⟨i, Γ.mem_part (Finset.mem_univ i)⟩

/-- The key that the `A`-sum-of-pairs function minimizes: the objective function, then the word. -/
noncomputable def pairSumKey (d : DistanceFunction n) (Γ : Partition n) : ℝ ×ₗ Lex (Fin n → Fin n) :=
  toLex (pairSum d Γ, word Γ)

/-- The `A`-sum-of-pairs function: the partition in `A` that minimizes the sum of all distances between
pairs of points in the same cluster, ties broken lexicographically. -/
noncomputable def sumOfPairs (A : Set (Partition n)) (hne : A.Nonempty) : ClusteringFunction n :=
  fun d => (Set.exists_min_image A (pairSumKey d) A.toFinite hne).choose

/-- **Proof of Theorem 3.2** (`rem:all-partitions`). Over all partitions, the objective function is
minimized by the partition in which each point forms its own cluster, and by no other. -/
theorem pairSum_bot_lt (d : DistanceFunction n) {Γ : Partition n} (hΓ : Γ ≠ ⊥) :
    pairSum d ⊥ < pairSum d Γ := by
  sorry


end Kleinberg2002
