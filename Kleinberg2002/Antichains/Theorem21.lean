module

public import Kleinberg2002.Antichains.Theorem31
public import Kleinberg2002.Impossibility.ScaleStop

/-! # Theorem 2.1: the impossibility theorem

Theorem 2.1 follows from Theorem 3.1, since the partitions of two points or more do not form an
antichain. -/

@[expose] public section

namespace Kleinberg2002

variable {n : ℕ}

/-- **Section 3** (`rem:not-antichain`). For a set of `n ≥ 2` points, the collection of all partitions
does not form an antichain. -/
theorem not_isAntichain_univ (hn : 2 ≤ n) : ¬ IsAntichain (· ≤ ·) (Set.univ : Set (Partition n)) :=
  fun h => h (Set.mem_univ ⊥) (Set.mem_univ (oneCluster n)) (bot_ne_oneCluster hn) bot_le

/-- **Theorem 2.1** (`thm:2.1`). For each `n ≥ 2`, there is no clustering function that satisfies
Scale-Invariance, Richness and Consistency. -/
theorem theorem2_1 (hn : 2 ≤ n) (f : ClusteringFunction n) :
    ¬ (ScaleInvariant f ∧ Rich f ∧ Consistent f) := by
  rintro ⟨hs, hr, hc⟩
  have h := theorem3_1 f hs hc
  rw [hr] at h
  exact not_isAntichain_univ hn h

/-- **Theorem 2.1 for metrics** (`rem:metric-2.1`). -/
theorem theorem2_1_metric (hn : 2 ≤ n) (f : ClusteringFunction n) :
    ¬ (ScaleInvariantOn {d | d.IsMetric} f ∧ RichOn {d | d.IsMetric} f ∧
      ConsistentOn {d | d.IsMetric} f) := by
  rintro ⟨hs, hr, hc⟩
  have h := theorem3_1_metric f hs hc
  rw [hr] at h
  exact not_isAntichain_univ hn h

/-- **Theorem 2.1 for `n` points in a Euclidean space** (`rem:euclidean-2.1`). -/
theorem theorem2_1_euclidean (hn : 2 ≤ n) (m : ℕ) (f : ClusteringFunction n) :
    ¬ (ScaleInvariantOn {d | d.IsEuclidean m} f ∧ RichOn {d | d.IsEuclidean m} f ∧
      ConsistentOn {d | d.IsEuclidean m} f) := by
  rintro ⟨hs, hr, hc⟩
  have h := theorem3_1_euclidean m f hs hc
  rw [hr] at h
  exact not_isAntichain_univ hn h

/-- **Section 2** (`rem:tradeoff-scale`). The scale-`α` stopping condition trades off Consistency: it has
the two other properties, so it does not have this one. -/
theorem not_consistent_scaleStop {α : ℝ} (hα : 0 < α) (hα' : α < 1) (hn : 3 ≤ n) :
    ¬ Consistent (singleLinkage (scaleStop α) : ClusteringFunction n) := fun h =>
  have h2 := theorem2_2b hα hα' hn
  theorem2_1 (by omega) _ ⟨h2.1, h2.2, h⟩

/-- **Section 5** (`rem:brittle`). Unlike Refinement-Consistency, Consistency is not compatible with
Near-Richness: for `n ≥ 3`, no clustering function that satisfies Scale-Invariance and Consistency has
all partitions but the one into single points as its range. -/
theorem range_ne_compl_bot (hn : 3 ≤ n) (f : ClusteringFunction n) (hs : ScaleInvariant f)
    (hc : Consistent f) : Set.range f ≠ {⊥}ᶜ := by
  intro h
  have hanti := theorem3_1 f hs hc
  rw [h] at hanti
  -- the first two points in one cluster, and each other point in its own
  let Γ : Partition n := ofLabel fun i : Fin n => if i.val = 1 then 0 else i.val
  have h1 : Γ ≠ ⊥ := fun e => by
    have h01 : SameCluster Γ ⟨0, by omega⟩ ⟨1, by omega⟩ := sameCluster_ofLabel.2 (by simp)
    rw [e, sameCluster_bot] at h01
    simp at h01
  have h2 : Γ ≠ oneCluster n := fun e => by
    have h02 : SameCluster Γ ⟨0, by omega⟩ ⟨2, by omega⟩ := e ▸ sameCluster_oneCluster
    have := sameCluster_ofLabel.1 h02
    simp at this
  exact hanti (by simpa using h1) (by simpa using (bot_ne_oneCluster (by omega)).symm) h2
    (le_iff_sameCluster.2 fun _ _ _ => sameCluster_oneCluster)

end Kleinberg2002
