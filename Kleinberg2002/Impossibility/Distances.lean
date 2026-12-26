module

public import Kleinberg2002.Impossibility.Partitions

/-! # Distance functions

The distance functions that the proofs construct from partitions, and the classes of the metrics and
of the distance functions of points in a Euclidean space, which are closed under scaling. -/

@[expose] public section

namespace Kleinberg2002

variable {n : ℕ}

namespace DistanceFunction

variable (d : DistanceFunction n)

@[simp] theorem dist_self (i : Fin n) : d.dist i i = 0 := (d.eq_zero_iff i i).2 rfl

theorem dist_pos {i j : Fin n} (h : i ≠ j) : 0 < d.dist i j :=
  lt_of_le_of_ne (d.nonneg i j) fun h0 => h ((d.eq_zero_iff i j).1 h0.symm)

@[simp] theorem scale_dist (α : ℝ) (hα : 0 < α) (i j : Fin n) :
    (d.scale α hα).dist i j = α * d.dist i j := rfl

theorem IsMetric.scale {d : DistanceFunction n} (h : d.IsMetric) (α : ℝ) (hα : 0 < α) :
    (d.scale α hα).IsMetric := fun i j k => by
  simpa [mul_add] using mul_le_mul_of_nonneg_left (h i j k) hα.le

theorem IsEuclidean.scale {m : ℕ} {d : DistanceFunction n} (h : d.IsEuclidean m) (α : ℝ)
    (hα : 0 < α) : (d.scale α hα).IsEuclidean m := by
  obtain ⟨x, hx⟩ := h
  refine ⟨fun i => α • x i, fun i j => ?_⟩
  rw [scale_dist, hx, dist_smul₀, Real.norm_of_nonneg hα.le]

/-- A distance function that satisfies the strong triangle inequality is a metric. -/
theorem isMetric_of_ultra {d : DistanceFunction n}
    (h : ∀ i j k, d.dist i k ≤ max (d.dist i j) (d.dist j k)) : d.IsMetric := fun i j k =>
  (h i j k).trans (max_le (le_add_of_nonneg_right (d.nonneg j k))
    (le_add_of_nonneg_left (d.nonneg i j)))

open Classical in
/-- The distance function with the distance `ε` within the clusters of `Γ₀`, `a` between different
clusters of `Γ₀` in the same cluster of `Γ₁`, and `b` between different clusters of `Γ₁`. -/
noncomputable def threeLevel (Γ₀ Γ₁ : Partition n) (ε a b : ℝ) (hε : 0 < ε) (ha : 0 < a)
    (hb : 0 < b) : DistanceFunction n where
  dist i j := if i = j then 0 else if SameCluster Γ₀ i j then ε else if SameCluster Γ₁ i j then a else b
  nonneg i j := by split_ifs <;> positivity
  eq_zero_iff i j := by
    split_ifs with h <;> simp [h, hε.ne', ha.ne', hb.ne']
  symm i j := by
    simp only [eq_comm (a := i), sameCluster_comm (i := i)]

theorem threeLevel_isMetric {Γ₀ Γ₁ : Partition n} (h01 : Γ₀ ≤ Γ₁) {ε a b : ℝ} (hε : 0 < ε)
    (hεa : ε ≤ a) (hab : a ≤ b) (ha : 0 < a) (hb : 0 < b) :
    (threeLevel Γ₀ Γ₁ ε a b hε ha hb).IsMetric := by
  refine isMetric_of_ultra fun i j k => ?_
  rw [le_iff_sameCluster] at h01
  have t0 : SameCluster Γ₀ i j → SameCluster Γ₀ j k → SameCluster Γ₀ i k := SameCluster.trans
  have t1 : SameCluster Γ₁ i j → SameCluster Γ₁ j k → SameCluster Γ₁ i k := SameCluster.trans
  have e1 := h01 i j
  have e2 := h01 j k
  simp only [threeLevel]
  by_cases hij : i = j
  · subst hij; simp
  by_cases hjk : j = k
  · subst hjk; simp
  rw [ite_eq_right hij, ite_eq_right hjk, le_max_iff]
  split_ifs <;> first
    | (left; linarith)
    | (right; linarith)
    | (exfalso; tauto)

/-- The distance function with the distance `a` within the clusters of `Γ` and `b` between them. -/
noncomputable def twoLevel (Γ : Partition n) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    DistanceFunction n := threeLevel Γ Γ a b b ha hb hb

theorem twoLevel_same {Γ : Partition n} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {i j : Fin n}
    (h : i ≠ j) (hij : SameCluster Γ i j) : (twoLevel Γ a b ha hb).dist i j = a := by
  simp [twoLevel, threeLevel, h, hij]

theorem twoLevel_ne {Γ : Partition n} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {i j : Fin n}
    (hij : ¬ SameCluster Γ i j) : (twoLevel Γ a b ha hb).dist i j = b := by
  have h : i ≠ j := by rintro rfl; exact hij (SameCluster.refl _ _)
  simp [twoLevel, threeLevel, h, hij]

theorem twoLevel_le_of_same {Γ : Partition n} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {i j : Fin n}
    (hij : SameCluster Γ i j) : (twoLevel Γ a b ha hb).dist i j ≤ a := by
  by_cases h : i = j
  · subst h; simpa using ha.le
  · exact (twoLevel_same ha hb h hij).le

theorem twoLevel_isMetric (Γ : Partition n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    (twoLevel Γ a b ha hb).IsMetric :=
  threeLevel_isMetric le_rfl ha hab le_rfl hb hb

/-- There is a metric on `n` points: the distance `1` between distinct points. -/
theorem exists_isMetric (n : ℕ) : ∃ d : DistanceFunction n, d.IsMetric :=
  ⟨twoLevel ⊥ 1 1 one_pos one_pos, twoLevel_isMetric ⊥ one_pos one_pos le_rfl⟩

/-- Positive numbers `a < b` with `a` at most every distance between two points in the same cluster of
`Γ`, and `b` at least every distance between points in different clusters. -/
theorem exists_bounds (d : DistanceFunction n) (Γ : Partition n) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ (∀ i j, i ≠ j → SameCluster Γ i j → a ≤ d.dist i j) ∧
      ∀ i j, ¬ SameCluster Γ i j → d.dist i j ≤ b := by
  classical
  obtain ⟨a, ha, hle⟩ : ∃ a : ℝ, 0 < a ∧ ∀ i j, i ≠ j → a ≤ d.dist i j := by
    let P := Finset.univ.filter fun e : Fin n × Fin n => e.1 ≠ e.2
    rcases P.eq_empty_or_nonempty with hP | hP
    · refine ⟨1, one_pos, fun i j hij => ?_⟩
      have : (i, j) ∈ P := by simp [P, hij]
      simp [hP] at this
    · obtain ⟨e, he, hmin⟩ := P.exists_min_image (fun e => d.dist e.1 e.2) hP
      exact ⟨d.dist e.1 e.2, d.dist_pos (by simpa [P] using he),
        fun i j hij => hmin (i, j) (by simp [P, hij])⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ i j, d.dist i j ≤ b := by
    obtain ⟨b, hb⟩ := (Set.finite_range fun e : Fin n × Fin n => d.dist e.1 e.2).bddAbove
    exact ⟨b, fun i j => hb ⟨(i, j), rfl⟩⟩
  exact ⟨a, max b (a + 1), ha, lt_max_of_lt_right (lt_add_one a), fun i j hij _ => hle i j hij,
    fun i j _ => (hb i j).trans (le_max_left _ _)⟩

end DistanceFunction

/-! ### Clustering functions on a class of distance functions -/

theorem ScaleInvariant.on {f : ClusteringFunction n} (h : ScaleInvariant f)
    (𝒟 : Set (DistanceFunction n)) : ScaleInvariantOn 𝒟 f := fun d _ α hα _ => h d α hα

theorem Consistent.on {f : ClusteringFunction n} (h : Consistent f) (𝒟 : Set (DistanceFunction n)) :
    ConsistentOn 𝒟 f := fun d _ d' _ => h d d'

theorem RichOn.rich {𝒟 : Set (DistanceFunction n)} {f : ClusteringFunction n} (h : RichOn 𝒟 f) :
    Rich f :=
  Set.eq_univ_of_univ_subset (h ▸ Set.image_subset_range f 𝒟)

end Kleinberg2002
