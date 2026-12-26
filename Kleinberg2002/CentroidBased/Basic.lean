module

public import Kleinberg2002.Impossibility.Distances

/-! # Section 4: centroid-based clustering

The distance to a set of centroids, the existence of the `(k, g)`-centroid clustering functions, and
the number of their clusters. -/

@[expose] public section

namespace Kleinberg2002

open scoped NNReal

variable {n : ℕ}

/-! ### The distance to a set of points -/

theorem distTo_le {d : DistanceFunction n} {i j : Fin n} {T : Finset (Fin n)} (hj : j ∈ T) {x : ℝ≥0}
    (h : d.dist i j ≤ x) : d.distTo i T ≤ x :=
  (ciInf_le (OrderBot.bddBelow _) (⟨j, hj⟩ : T)).trans (NNReal.coe_le_coe.1 h)

theorem le_distTo {d : DistanceFunction n} {i : Fin n} {T : Finset (Fin n)} (hT : T.Nonempty) {x : ℝ≥0}
    (h : ∀ j ∈ T, (x : ℝ) ≤ d.dist i j) : x ≤ d.distTo i T :=
  have : Nonempty T := hT.to_subtype
  le_ciInf fun j => NNReal.coe_le_coe.1 (h j j.2)

theorem distTo_of_mem {d : DistanceFunction n} {i : Fin n} {T : Finset (Fin n)} (hi : i ∈ T) :
    d.distTo i T = 0 :=
  le_antisymm (distTo_le hi (by simp)) zero_le

/-! ### The clusters -/

/-- A centroid is assigned to itself. -/
theorem centroid_eq_self {d : DistanceFunction n} {T : Finset (Fin n)} {c : Fin n → Fin n}
    (hc : ∀ i, c i ∈ T ∧ ∀ j ∈ T, d.dist i (c i) ≤ d.dist i j) {i : Fin n} (hi : i ∈ T) : c i = i := by
  have h := (hc i).2 i hi
  rw [d.dist_self] at h
  exact ((d.eq_zero_iff _ _).1 (le_antisymm h (d.nonneg _ _))).symm

/-- Centroid-based clustering partitions the points into `k` clusters. -/
theorem IsCentroidPartition.card {k : ℕ} {g : ℝ≥0 → ℝ≥0} {d : DistanceFunction n} {Γ : Partition n}
    (h : IsCentroidPartition k g d Γ) : Γ.parts.card = k := by
  obtain ⟨T, hT, -, c, hc, hΓ⟩ := h
  rw [← hT]
  symm
  refine Finset.card_nbij Γ.part (fun i _ => part_mem_parts Γ i) (fun i hi j hj hij => ?_)
    fun C hC => ?_
  · rw [← centroid_eq_self hc hi, ← centroid_eq_self hc hj]
    exact (hΓ i j).1 (sameCluster_iff_part_eq.2 hij)
  · obtain ⟨i, rfl⟩ := exists_part_eq hC
    exact ⟨c i, (hc i).1, sameCluster_iff_part_eq.1 ((hΓ _ _).2 (centroid_eq_self hc (hc i).1))⟩

theorem exists_isCentroidPartition {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (g : ℝ≥0 → ℝ≥0)
    (d : DistanceFunction n) : ∃ Γ, IsCentroidPartition k g d Γ := by
  obtain ⟨T, hT, hmin⟩ := (Finset.powersetCard k (Finset.univ : Finset (Fin n))).exists_min_image
    (centroidCost g d) (Finset.powersetCard_nonempty.2 (by simpa using hkn))
  have hTk := (Finset.mem_powersetCard.1 hT).2
  have hne : T.Nonempty := Finset.card_pos.1 (by omega)
  choose c hc hcmin using fun i => T.exists_min_image (d.dist i) hne
  exact ⟨ofLabel c, T, hTk,
    fun T' hT' => hmin T' (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hT'⟩),
    c, fun i => ⟨hc i, hcmin i⟩, fun i j => sameCluster_ofLabel⟩

/-- **Section 4** (`rem:k-clusters`). For `1 ≤ k ≤ n` there are `(k, g)`-centroid clustering functions, and
each partitions the points into `k` clusters. -/
theorem isCentroidClustering_spec {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (g : ℝ≥0 → ℝ≥0) :
    (∃ f : ClusteringFunction n, IsCentroidClustering k g f) ∧
      ∀ f : ClusteringFunction n, IsCentroidClustering k g f → ∀ d, (f d).parts.card = k := by
  refine ⟨?_, fun f hf d => (hf d).card⟩
  choose f hf using exists_isCentroidPartition (n := n) hk hkn g
  exact ⟨f, hf⟩

end Kleinberg2002
