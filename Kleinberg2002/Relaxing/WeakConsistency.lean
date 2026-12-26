module

public import Kleinberg2002.Impossibility.ScaleStop
public import Kleinberg2002.Relaxing.NearRichness
public import Kleinberg2002.Relaxing.RefinementConsistency

/-! # Section 5: the weaker variant of Consistency

The paper says that some clustering function satisfies Scale-Invariance, Richness and the weaker variant
of Consistency, and does not give one. Here is one for `n ≥ 3`: single-linkage with the distance-`δ`
stopping condition, except that the output is the partition into single points when all distances are
equal. That partition is a refinement of every other, so it does not affect the weaker variant. On two
points, Scale-Invariance and Richness exclude each other. -/

@[expose] public section

namespace Kleinberg2002

open DistanceFunction

variable {n : ℕ}

/-- All the distances between distinct points are equal. -/
def IsConstant (d : DistanceFunction n) : Prop :=
  ∀ i j i' j', i ≠ j → i' ≠ j' → d.dist i j = d.dist i' j'

theorem isConstant_scale {d : DistanceFunction n} {α : ℝ} {hα : 0 < α} :
    IsConstant (d.scale α hα) ↔ IsConstant d := by
  simp only [IsConstant, scale_dist, mul_right_inj' hα.ne']

open Classical in
/-- Single-linkage with the distance-`δ` stopping condition, but the partition into single points when
all distances are equal. -/
noncomputable def weakExample (n : ℕ) : ClusteringFunction n := fun d =>
  if IsConstant d then ⊥ else singleLinkage (minScaleStop 1) d

theorem weakExample_of_isConstant {d : DistanceFunction n} (h : IsConstant d) :
    weakExample n d = ⊥ := by
  simp [weakExample, h]

theorem weakExample_of_not_isConstant {d : DistanceFunction n} (h : ¬ IsConstant d) :
    weakExample n d = singleLinkage (minScaleStop 1) d := by
  simp [weakExample, h]

theorem pathDist_isMetric : (pathDist n 1 2 one_pos two_pos).IsMetric := by
  intro i j l
  by_cases hij : i = j
  · subst hij; simp
  by_cases hjl : j = l
  · subst hjl; simp
  simp only [pathDist, hij, hjl, ite_false]
  split_ifs <;> norm_num

theorem weakExample_richOn_metric (hn : 3 ≤ n) : RichOn {d | d.IsMetric} (weakExample n) := by
  refine Set.eq_univ_of_forall fun Γ => ?_
  by_cases h0 : Γ = ⊥
  · subst h0
    refine ⟨twoLevel ⊥ 1 1 one_pos one_pos, twoLevel_isMetric _ _ _ le_rfl,
      weakExample_of_isConstant fun i j i' j' h h' => ?_⟩
    rw [twoLevel_ne _ _ fun e => h (sameCluster_bot.1 e),
      twoLevel_ne _ _ fun e => h' (sameCluster_bot.1 e)]
  by_cases h1 : Γ = (⊤ : Partition n)
  · subst h1
    have h01 : (pathDist n 1 2 one_pos two_pos).dist ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
      simp [pathDist]
    have h02 : (pathDist n 1 2 one_pos two_pos).dist ⟨0, by omega⟩ ⟨2, by omega⟩ = 2 := by
      simp [pathDist]
    refine ⟨pathDist n 1 2 one_pos two_pos, pathDist_isMetric, ?_⟩
    rw [weakExample_of_not_isConstant fun h => by
      have := h ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp)
      rw [h01, h02] at this
      norm_num at this]
    refine eq_top_of_consecutive fun i j hij => ?_
    have hne : i ≠ j := fun h => by rw [h] at hij; omega
    have hmin : (pathDist n 1 2 one_pos two_pos).minDist = 1 := by
      refine minDist_eq (fun x y hxy => ?_) (by simp) h01
      simp only [pathDist, hxy, ite_false]
      split_ifs <;> norm_num
    refine sameCluster_of_dist_le (r := 1 * (pathDist n 1 2 one_pos two_pos).minDist) ?_
    rw [hmin]
    simp [pathDist, hne, hij]
  · obtain ⟨i, j, hne, hij⟩ := exists_sameCluster_of_ne_bot h0
    obtain ⟨x, y, hxy⟩ := exists_not_sameCluster h1
    have hxy' : x ≠ y := fun e => hxy (e ▸ SameCluster.refl _ _)
    have h2 : (0 : ℝ) < 1 + 1 := by norm_num
    refine ⟨twoLevel Γ 1 (1 + 1) one_pos h2, twoLevel_isMetric _ _ _ (by norm_num), ?_⟩
    rw [weakExample_of_not_isConstant fun h => by
      have := h i j x y hne hxy'
      rw [twoLevel_same _ _ hne hij, twoLevel_ne _ _ hxy] at this
      norm_num at this]
    exact minScaleStop_twoLevel le_rfl h2 h0

/-- **Section 5** (`thm:weak`). On `n ≥ 3` points, some clustering function satisfies Scale-Invariance,
Richness and the weaker variant of Consistency: `f(d')` is a refinement of `f(d)`, or `f(d)` is one of
`f(d')`. The function is also rich on the metrics. -/
theorem exists_weaklyConsistent (hn : 3 ≤ n) :
    ∃ f : ClusteringFunction n, ScaleInvariant f ∧ Rich f ∧ WeaklyConsistent f ∧
      RichOn {d | d.IsMetric} f := by
  refine ⟨weakExample n, fun d α hα => ?_, (weakExample_richOn_metric hn).rich, fun d d' hd => ?_,
    weakExample_richOn_metric hn⟩
  · by_cases h : IsConstant d
    · rw [weakExample_of_isConstant h, weakExample_of_isConstant (isConstant_scale.2 h)]
    · rw [weakExample_of_not_isConstant h,
        weakExample_of_not_isConstant fun h' => h (isConstant_scale.1 h'),
        scaleInvariant_minScaleStop]
  · by_cases h : IsConstant d
    · rw [weakExample_of_isConstant h]
      exact Or.inr bot_le
    by_cases h' : IsConstant d'
    · rw [weakExample_of_isConstant h']
      exact Or.inl bot_le
    · rw [weakExample_of_not_isConstant h] at hd ⊢
      rw [weakExample_of_not_isConstant h']
      exact Or.inl (refinementConsistent_minScaleStop le_rfl (by omega) d d' hd)

/-- On two points, no clustering function satisfies Scale-Invariance and Richness (`rem:two-points`): two
distance functions on two points are multiples of each other. This is why Theorem 2.2 (b) and
`exists_weaklyConsistent` take `n ≥ 3`. -/
theorem scaleInvariant_rich_two (f : ClusteringFunction 2) : ¬ (ScaleInvariant f ∧ Rich f) := by
  rintro ⟨hs, hr⟩
  have hconst : ∀ d d', f d' = f d := by
    intro d d'
    have h : 0 < d.dist 0 1 := d.dist_pos (by simp)
    have h' : 0 < d'.dist 0 1 := d'.dist_pos (by simp)
    have heq : d' = d.scale (d'.dist 0 1 / d.dist 0 1) (div_pos h' h) := by
      have h01 : d'.dist 0 1 = d'.dist 0 1 / d.dist 0 1 * d.dist 0 1 := by field_simp
      ext i j
      rw [scale_dist]
      fin_cases i <;> fin_cases j
      · simp
      · exact h01
      · exact (d'.symm 1 0).trans (h01.trans (by rw [d.symm 0 1]; rfl))
      · simp
    rw [heq, hs]
  obtain ⟨d, hd⟩ : (⊥ : Partition 2) ∈ Set.range f := hr ▸ Set.mem_univ _
  obtain ⟨d', hd'⟩ : (⊤ : Partition 2) ∈ Set.range f := hr ▸ Set.mem_univ _
  exact bot_ne_top_of_two_le le_rfl (hd.symm.trans ((hconst d' d).trans hd'))

end Kleinberg2002
