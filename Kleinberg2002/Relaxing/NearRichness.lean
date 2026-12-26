module

public import Kleinberg2002.Impossibility.SingleLinkage

/-! # Section 5: Near-Richness

Single-linkage with the distance-`(α δ)` stopping condition, where `δ` is the minimum distance between
two points, satisfies Scale-Invariance and Refinement-Consistency, and reaches every partition but the
one into single points. -/

@[expose] public section

namespace Kleinberg2002

open DistanceFunction

variable {n : ℕ}

/-! ### The minimum distance -/

theorem minDist_le (d : DistanceFunction n) {i j : Fin n} (h : i ≠ j) : d.minDist ≤ d.dist i j :=
  ciInf_le (f := fun e : {e : Fin n × Fin n // e.1 ≠ e.2} => d.dist e.1.1 e.1.2)
    (Set.finite_range _).bddBelow ⟨(i, j), h⟩

theorem exists_dist_eq_minDist (hn : 2 ≤ n) (d : DistanceFunction n) :
    ∃ i j, i ≠ j ∧ d.dist i j = d.minDist := by
  have : Nonempty {e : Fin n × Fin n // e.1 ≠ e.2} :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩⟩
  obtain ⟨e, he⟩ := exists_eq_ciInf_of_finite
    (f := fun e : {e : Fin n × Fin n // e.1 ≠ e.2} => d.dist e.1.1 e.1.2)
  exact ⟨e.1.1, e.1.2, e.2, he⟩

theorem minDist_nonneg (d : DistanceFunction n) : 0 ≤ d.minDist :=
  Real.iInf_nonneg fun _ => d.nonneg _ _

theorem minDist_eq {d : DistanceFunction n} {a : ℝ} (h : ∀ i j, i ≠ j → a ≤ d.dist i j) {i j : Fin n}
    (hne : i ≠ j) (hij : d.dist i j = a) : d.minDist = a :=
  have : Nonempty {e : Fin n × Fin n // e.1 ≠ e.2} := ⟨⟨(i, j), hne⟩⟩
  le_antisymm (hij ▸ minDist_le d hne) (le_ciInf fun e => h _ _ e.2)

theorem minDist_scale (d : DistanceFunction n) (α : ℝ) (hα : 0 < α) :
    (d.scale α hα).minDist = α * d.minDist :=
  (Real.mul_iInf_of_nonneg hα.le _).symm

/-! ### The example -/

theorem scaleInvariant_minScaleStop (α : ℝ) :
    ScaleInvariant (singleLinkage (minScaleStop α) : ClusteringFunction n) := by
  intro d β hβ
  change singleLinkage (distanceStop (α * (d.scale β hβ).minDist)) (d.scale β hβ) =
    singleLinkage (distanceStop (α * d.minDist)) d
  rw [minDist_scale, mul_left_comm, singleLinkage_distanceStop_scale]

theorem refinementConsistent_minScaleStop {α : ℝ} (hα : 1 ≤ α) (hn : 2 ≤ n) :
    RefinementConsistent (singleLinkage (minScaleStop α) : ClusteringFunction n) := by
  intro d d' hd
  -- the minimum distance is attained within a cluster, so it does not increase
  obtain ⟨i, j, hne, hij⟩ := exists_dist_eq_minDist hn d
  have hsame : SameCluster (singleLinkage (minScaleStop α) d) i j :=
    sameCluster_of_dist_le (hij.le.trans (le_mul_of_one_le_left (minDist_nonneg d) hα))
  have hmin : d'.minDist ≤ d.minDist := (minDist_le d' hne).trans ((hd.1 i j hsame).trans hij.le)
  refine singleLinkage_distanceStop_le fun x y hxy => ?_
  by_contra h
  refine h (sameCluster_of_dist_le ((hd.2 x y h).trans (hxy.trans ?_)))
  exact mul_le_mul_of_nonneg_left hmin (zero_le_one.trans hα)

theorem singleLinkage_minScaleStop_ne_bot {α : ℝ} (hα : 1 ≤ α) (hn : 2 ≤ n) (d : DistanceFunction n) :
    singleLinkage (minScaleStop α) d ≠ ⊥ := by
  intro h
  obtain ⟨i, j, hne, hij⟩ := exists_dist_eq_minDist hn d
  have hsame : SameCluster (singleLinkage (minScaleStop α) d) i j :=
    sameCluster_of_dist_le (hij.le.trans (le_mul_of_one_le_left (minDist_nonneg d) hα))
  rw [h, sameCluster_bot] at hsame
  exact hne hsame

/-- A partition with a cluster of two points or more is the output for the distance `1` within its
clusters and `α + 1` between them. -/
theorem minScaleStop_twoLevel {α : ℝ} (hα : 1 ≤ α) (hα' : 0 < α + 1) {Γ : Partition n} (hΓ : Γ ≠ ⊥) :
    singleLinkage (minScaleStop α) (twoLevel Γ 1 (α + 1) one_pos hα') = Γ := by
  obtain ⟨i, j, hne, hij⟩ := exists_sameCluster_of_ne_bot hΓ
  have hmin : (twoLevel Γ 1 (α + 1) one_pos hα').minDist = 1 := by
    refine minDist_eq (fun x y hxy => ?_) hne (twoLevel_same _ _ hne hij)
    by_cases h : SameCluster Γ x y
    · exact (twoLevel_same _ _ hxy h).ge
    · rw [twoLevel_ne _ _ h]; linarith
  change singleLinkage (distanceStop (α * _)) _ = Γ
  rw [hmin, mul_one]
  refine singleLinkage_distanceStop_eq fun x y => ⟨fun h => ?_, fun h =>
    (twoLevel_le_of_same _ _ h).trans hα⟩
  by_contra hxy
  rw [twoLevel_ne _ _ hxy] at h
  linarith

/-- **Section 5** (`ex:near-rich-metric`). On the metrics, the range is the same as on all distance
functions. -/
theorem minScale_nearRich_metric {α : ℝ} (hα : 1 ≤ α) (hn : 2 ≤ n) :
    (singleLinkage (minScaleStop α) : ClusteringFunction n) '' {d | d.IsMetric} = {⊥}ᶜ := by
  refine Set.Subset.antisymm ?_ fun Γ hΓ => ?_
  · rintro _ ⟨d, -, rfl⟩
    exact singleLinkage_minScaleStop_ne_bot hα hn d
  · have hα' : 0 < α + 1 := by linarith
    exact ⟨_, twoLevel_isMetric Γ one_pos hα' (by linarith), minScaleStop_twoLevel hα hα' hΓ⟩

/-- **Section 5** (`ex:near-rich`). For `α ≥ 1`, single-linkage with the distance-`(α δ)` stopping
condition, where `δ` is the minimum distance, satisfies Scale-Invariance and Refinement-Consistency, and
its range consists of all partitions except the one in which each point forms its own cluster. -/
theorem minScale_nearRich {α : ℝ} (hα : 1 ≤ α) (hn : 2 ≤ n) :
    ScaleInvariant (singleLinkage (minScaleStop α) : ClusteringFunction n) ∧
      RefinementConsistent (singleLinkage (minScaleStop α) : ClusteringFunction n) ∧
      Set.range (singleLinkage (minScaleStop α) : ClusteringFunction n) = {⊥}ᶜ := by
  refine ⟨scaleInvariant_minScaleStop α, refinementConsistent_minScaleStop hα hn,
    Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨d, rfl⟩
    exact singleLinkage_minScaleStop_ne_bot hα hn d
  · rw [← minScale_nearRich_metric hα hn]
    exact Set.image_subset_range _ _

end Kleinberg2002
