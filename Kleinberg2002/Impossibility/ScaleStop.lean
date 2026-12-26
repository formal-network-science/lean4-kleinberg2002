module

public import Kleinberg2002.Impossibility.SingleLinkage
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-! # Theorem 2.2 (b): the scale-`α` stopping condition

Single-linkage with the scale-`α` stopping condition is scale-invariant, and rich for `n ≥ 3`. On the
metrics it is rich exactly when `α (n - 1) ≥ 1`: a chain of steps of length at most `α ρ*` that joins two
points at the maximum distance `ρ*` has at most `n - 1` steps, and the triangle inequality bounds `ρ*` by
their sum. -/

@[expose] public section

namespace Kleinberg2002

open DistanceFunction

variable {n : ℕ}

/-! ### The maximum distance -/

theorem dist_le_maxDist (d : DistanceFunction n) (i j : Fin n) : d.dist i j ≤ d.maxDist :=
  le_ciSup (f := fun e : Fin n × Fin n => d.dist e.1 e.2) (Set.finite_range _).bddAbove (i, j)

theorem maxDist_eq {d : DistanceFunction n} {b : ℝ} (h : ∀ i j, d.dist i j ≤ b) {i j : Fin n}
    (hij : d.dist i j = b) : d.maxDist = b :=
  have : Nonempty (Fin n × Fin n) := ⟨(i, j)⟩
  le_antisymm (ciSup_le fun e => h e.1 e.2) (hij ▸ dist_le_maxDist d i j)

theorem exists_dist_eq_maxDist (hn : 1 ≤ n) (d : DistanceFunction n) :
    ∃ i j, d.dist i j = d.maxDist := by
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  obtain ⟨e, he⟩ := exists_eq_ciSup_of_finite (f := fun e : Fin n × Fin n => d.dist e.1 e.2)
  exact ⟨e.1, e.2, he⟩

theorem maxDist_scale (d : DistanceFunction n) (α : ℝ) (hα : 0 < α) :
    (d.scale α hα).maxDist = α * d.maxDist :=
  (Real.mul_iSup_of_nonneg hα.le _).symm

/-! ### The distance functions of the proof -/

/-- Points on a path: consecutive points are at the distance `a`, and the others at the distance `b`. -/
noncomputable def pathDist (n : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : DistanceFunction n where
  dist i j := if i = j then 0 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then a else b
  nonneg i j := by split_ifs <;> positivity
  eq_zero_iff i j := by split_ifs with h <;> simp [h, ha.ne', hb.ne']
  symm i j := by simp only [eq_comm (a := i), or_comm (a := i.val + 1 = j.val)]

/-- Points at the integers `0, 1, …, n - 1` of the line. -/
noncomputable def lineDist (n : ℕ) : DistanceFunction n where
  dist i j := |(i.val : ℝ) - j.val|
  nonneg _ _ := abs_nonneg _
  eq_zero_iff i j := by rw [abs_eq_zero, sub_eq_zero, Nat.cast_inj, Fin.val_inj]
  symm i j := abs_sub_comm _ _

theorem lineDist_isMetric (n : ℕ) : (lineDist n).IsMetric := fun _ _ _ => abs_sub_le _ _ _

theorem maxDist_lineDist (hn : 1 ≤ n) : (lineDist n).maxDist = n - 1 := by
  refine maxDist_eq (i := ⟨n - 1, by omega⟩) (j := ⟨0, hn⟩) (fun i j => ?_) ?_
  · have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [lineDist, Nat.cast_sub hn, Nat.cast_one, Nat.cast_zero, sub_zero]
    exact abs_of_nonneg (by linarith)

/-! ### The theorem -/

theorem scaleInvariant_scaleStop (α : ℝ) :
    ScaleInvariant (singleLinkage (scaleStop α) : ClusteringFunction n) := by
  intro d β hβ
  change singleLinkage (distanceStop (α * (d.scale β hβ).maxDist)) (d.scale β hβ) =
    singleLinkage (distanceStop (α * d.maxDist)) d
  rw [maxDist_scale, mul_left_comm, singleLinkage_distanceStop_scale]

/-- A partition into two clusters or more is the output for the distance `α` within its clusters and `1`
between them, which is a metric. -/
theorem scaleStop_twoLevel {α : ℝ} (hα : 0 < α) (hα' : α < 1) {Γ : Partition n}
    (hΓ : Γ ≠ oneCluster n) : singleLinkage (scaleStop α) (twoLevel Γ α 1 hα one_pos) = Γ := by
  obtain ⟨i, j, hij⟩ := exists_not_sameCluster hΓ
  have hle : ∀ i j, (twoLevel Γ α 1 hα one_pos).dist i j ≤ 1 := fun i j => by
    by_cases h : SameCluster Γ i j
    · exact (twoLevel_le_of_same _ _ h).trans hα'.le
    · exact (twoLevel_ne _ _ h).le
  change singleLinkage (distanceStop (α * _)) _ = Γ
  rw [maxDist_eq hle (twoLevel_ne hα one_pos hij), mul_one]
  refine singleLinkage_distanceStop_eq fun i j => ⟨fun h => ?_, twoLevel_le_of_same _ _⟩
  by_contra hne
  rw [twoLevel_ne _ _ hne] at h
  linarith

/-- **Theorem 2.2 (b)** (`thm:2.2b`). For any positive `α < 1` and `n ≥ 3`, single-linkage with the
scale-`α` stopping condition satisfies Scale-Invariance and Richness. -/
theorem theorem2_2b {α : ℝ} (hα : 0 < α) (hα' : α < 1) (hn : 3 ≤ n) :
    ScaleInvariant (singleLinkage (scaleStop α) : ClusteringFunction n) ∧
      Rich (singleLinkage (scaleStop α) : ClusteringFunction n) := by
  refine ⟨scaleInvariant_scaleStop α, Set.eq_univ_of_forall fun Γ => ?_⟩
  by_cases hΓ : Γ = oneCluster n
  · subst hΓ
    refine ⟨pathDist n α 1 hα one_pos, eq_oneCluster_of_consecutive fun i j hij => ?_⟩
    have hne : i ≠ j := fun h => by rw [h] at hij; omega
    have hmax : (pathDist n α 1 hα one_pos).maxDist = 1 := by
      refine maxDist_eq (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩) (fun i j => ?_) ?_
      · simp only [pathDist]
        split_ifs <;> linarith
      · simp [pathDist]
    refine sameCluster_of_dist_le (r := α * (pathDist n α 1 hα one_pos).maxDist) ?_
    rw [hmax, mul_one]
    simp [pathDist, hne, hij]
  · exact ⟨_, scaleStop_twoLevel hα hα' hΓ⟩

/-- **Theorem 2.2 (b) for metrics** (`rem:metric-2.2b`). On the metrics, single-linkage with the
scale-`α` stopping condition satisfies Richness exactly when `α (n - 1) ≥ 1`. The paper states that its
results hold for metrics; this one fails when `α (n - 1) < 1`. -/
theorem theorem2_2b_metric {α : ℝ} (hα : 0 < α) (hα' : α < 1) (hn : 2 ≤ n) :
    RichOn {d | d.IsMetric} (singleLinkage (scaleStop α) : ClusteringFunction n) ↔
      1 ≤ α * (n - 1) := by
  constructor
  · intro h
    obtain ⟨d, hd, hone⟩ : oneCluster n ∈ (singleLinkage (scaleStop α) : ClusteringFunction n) ''
        {d | d.IsMetric} := h ▸ Set.mem_univ _
    have hd : d.IsMetric := hd
    obtain ⟨i, j, hij⟩ := exists_dist_eq_maxDist (one_le_two.trans hn) d
    have hpos : 0 < d.maxDist :=
      (d.dist_pos (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp)).trans_le
        (dist_le_maxDist d _ _)
    -- a path of steps of length at most `α ρ*` from `i` to `j`
    have hreach := sameCluster_oneCluster (n := n) (i := i) (j := j)
    rw [← hone] at hreach
    obtain ⟨p, hp⟩ := (sameCluster_components.1 hreach).exists_isPath
    have hlen : p.length ≤ n - 1 := by
      have := hp.length_lt
      rw [Fintype.card_fin] at this
      omega
    have hwalk : ∀ {a b : Fin n} (q : (graphOf ((edgeList d).take
        (distanceStop (α * d.maxDist) d))).Walk a b), d.dist a b ≤ q.length * (α * d.maxDist) := by
      intro a b q
      induction q with
      | nil => simp
      | @cons a b c hadj q ih =>
        have h1 := (graphOf_distanceStop_adj.1 hadj).2
        have h2 := hd a b c
        rw [SimpleGraph.Walk.length_cons]
        push_cast
        linarith
    have h1 := hwalk p
    rw [hij] at h1
    have h2 : (p.length : ℝ) ≤ n - 1 := by
      have : (p.length : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hlen
      rwa [Nat.cast_sub (one_le_two.trans hn), Nat.cast_one] at this
    have h3 : d.maxDist ≤ (n - 1) * (α * d.maxDist) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (mul_pos hα hpos).le)
    have h4 : 1 * d.maxDist ≤ (α * (n - 1)) * d.maxDist := by linarith
    exact le_of_mul_le_mul_right h4 hpos
  · intro h
    refine Set.eq_univ_of_forall fun Γ => ?_
    by_cases hΓ : Γ = oneCluster n
    · subst hΓ
      refine ⟨lineDist n, lineDist_isMetric n, eq_oneCluster_of_consecutive fun i j hij => ?_⟩
      refine sameCluster_of_dist_le (r := α * (lineDist n).maxDist) ?_
      rw [maxDist_lineDist (one_le_two.trans hn)]
      refine le_trans (le_of_eq ?_) h
      have : (j.val : ℝ) = i.val + 1 := by exact_mod_cast hij.symm
      simp [lineDist, this]
    · exact ⟨_, twoLevel_isMetric Γ hα one_pos hα'.le, scaleStop_twoLevel hα hα' hΓ⟩

end Kleinberg2002
