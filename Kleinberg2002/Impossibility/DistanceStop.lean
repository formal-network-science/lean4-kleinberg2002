module

public import Kleinberg2002.Impossibility.SingleLinkage

/-! # Theorem 2.2 (c): the distance-`r` stopping condition

Single-linkage with the distance-`r` stopping condition is rich and consistent. It is not
scale-invariant, but satisfies a relaxation of Scale-Invariance. -/

@[expose] public section

namespace Kleinberg2002

open DistanceFunction

variable {n : ℕ}

/-- Every partition is the output for a metric. -/
theorem richOn_distanceStop {r : ℝ} (hr : 0 < r) :
    RichOn {d | d.IsMetric} (singleLinkage (distanceStop r) : ClusteringFunction n) := by
  refine Set.eq_univ_of_forall fun Γ => ?_
  have h2 : 0 < 2 * r := by positivity
  refine ⟨twoLevel Γ r (2 * r) hr h2, twoLevel_isMetric Γ hr h2 (by linarith), ?_⟩
  refine singleLinkage_distanceStop_eq fun i j => ⟨fun h => ?_, twoLevel_le_of_same _ _⟩
  by_contra hij
  rw [twoLevel_ne _ _ hij] at h
  linarith

/-- **Theorem 2.2 (c)** (`thm:2.2c`). For any `r > 0`, single-linkage with the distance-`r` stopping
condition satisfies Richness and Consistency. The paper assumes `n ≥ 2`, which the proof does not use. -/
theorem theorem2_2c {r : ℝ} (hr : 0 < r) :
    Rich (singleLinkage (distanceStop r) : ClusteringFunction n) ∧
      Consistent (singleLinkage (distanceStop r) : ClusteringFunction n) := by
  refine ⟨(richOn_distanceStop hr).rich, fun d d' hd => ?_⟩
  refine le_antisymm (singleLinkage_distanceStop_le fun i j hij => ?_)
    (singleLinkage_distanceStop_le fun i j hij => ?_)
  · by_contra h
    exact h (sameCluster_of_dist_le ((hd.2 i j h).trans hij))
  · exact sameCluster_of_dist_le ((hd.1 i j (sameCluster_of_dist_le hij)).trans hij)

/-- **Theorem 2.2 (c) for metrics** (`rem:metric-2.2c`). -/
theorem theorem2_2c_metric {r : ℝ} (hr : 0 < r) :
    RichOn {d | d.IsMetric} (singleLinkage (distanceStop r) : ClusteringFunction n) ∧
      ConsistentOn {d | d.IsMetric} (singleLinkage (distanceStop r) : ClusteringFunction n) :=
  ⟨richOn_distanceStop hr, (theorem2_2c hr).2.on _⟩

/-- **Section 2** (`rem:tradeoff-r`). The distance-`r` stopping condition builds in a fundamental length
scale, and hence is not scale-invariant. -/
theorem not_scaleInvariant_distanceStop {r : ℝ} (hr : 0 < r) (hn : 2 ≤ n) :
    ¬ ScaleInvariant (singleLinkage (distanceStop r) : ClusteringFunction n) := by
  intro h
  -- all the distances equal to `r`, then to `2 r`
  have h1 := h (twoLevel (⊤ : Partition n) r r hr hr) 2 two_pos
  rw [singleLinkage_distanceStop_eq (Γ := (⊤ : Partition n)) fun i j =>
      iff_of_true (twoLevel_le_of_same _ _ sameCluster_top) sameCluster_top,
    singleLinkage_distanceStop_eq (Γ := ⊥) fun i j => ?_] at h1
  · exact bot_ne_top_of_two_le hn h1
  · rw [sameCluster_bot]
    constructor
    · intro hij
      by_contra hne
      rw [scale_dist, twoLevel_same hr hr hne sameCluster_top] at hij
      linarith
    · rintro rfl
      simpa using hr.le

/-- **Section 5** (`rem:distance-r-refines`). Single-linkage with the distance-`r` stopping condition
satisfies a relaxation of Scale-Invariance: if `α > 1`, then `f(α · d)` is a refinement of `f(d)`. -/
theorem singleLinkage_distanceStop_scale_le {r : ℝ} {α : ℝ} (hα : 1 < α) (d : DistanceFunction n) :
    singleLinkage (distanceStop r) (d.scale α (zero_lt_one.trans hα)) ≤
      singleLinkage (distanceStop r) d :=
  singleLinkage_distanceStop_le fun i j hij => sameCluster_of_dist_le
    ((le_mul_of_one_le_left (d.nonneg i j) hα.le).trans hij)

end Kleinberg2002
