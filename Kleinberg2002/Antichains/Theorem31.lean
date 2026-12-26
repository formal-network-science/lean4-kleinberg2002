module

public import Kleinberg2002.Impossibility.Distances

/-! # Theorem 3.1: the range is an antichain

The paper's proof: a consistent clustering function has, for each partition in its range, a forcing
pair, and two forcing pairs of a partition and of a proper refinement of it contradict
Scale-Invariance. The paper adds that essentially the same proof works for clustering functions defined
only on the metrics, or only on the distance functions of points in a Euclidean space, with a careful
choice of the constant `a₂` and of the distance function `d`. The proof is therefore given for a class
`𝒟` of distance functions that has the distance functions it needs (`HasSeparated`). -/

@[expose] public section

namespace Kleinberg2002

open DistanceFunction

variable {n : ℕ} {𝒟 : Set (DistanceFunction n)} {f : ClusteringFunction n}

/-- `d` `(a, b)`-conforms to `Γ`: distances are at most `a` within the clusters of `Γ` and at least `b`
between them. -/
def Conforms (d : DistanceFunction n) (a b : ℝ) (Γ : Partition n) : Prop :=
  (∀ i j, SameCluster Γ i j → d.dist i j ≤ a) ∧ ∀ i j, ¬ SameCluster Γ i j → b ≤ d.dist i j

/-- The pair `(a, b)` is `Γ`-forcing for a clustering function `f` on the class `𝒟`: `f(d) = Γ` for every
`d ∈ 𝒟` that `(a, b)`-conforms to `Γ`. -/
def ForcingOn (𝒟 : Set (DistanceFunction n)) (f : ClusteringFunction n) (Γ : Partition n) (a b : ℝ) :
    Prop :=
  ∀ d ∈ 𝒟, Conforms d a b Γ → f d = Γ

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

/-- **Proof of Theorem 3.1** (`clm:forcing`). If `f` satisfies Consistency, every partition in its range
has a forcing pair of positive numbers `a < b`. -/
theorem exists_forcingOn (hc : ConsistentOn 𝒟 f) {Γ : Partition n} (hΓ : Γ ∈ f '' 𝒟) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ForcingOn 𝒟 f Γ a b := by
  obtain ⟨d, hd, rfl⟩ := hΓ
  obtain ⟨a, b, ha, hab, hin, hout⟩ := exists_bounds d (f d)
  refine ⟨a, b, ha, hab, fun d' hd' hconf => hc d hd d' hd' ⟨fun i j hij => ?_, fun i j hij => ?_⟩⟩
  · by_cases h : i = j
    · simp [h]
    · exact (hconf.1 i j hij).trans (hin i j h hij)
  · exact (hout i j hij).trans (hconf.2 i j hij)

/-- What the proof of Theorem 3.1 needs of the class `𝒟`: for a refinement `Γ₀` of `Γ₁` and `0 < a₁ < b₁`
there is `a₂` in `(0, a₁]` such that, for every `ε > 0`, some `d ∈ 𝒟` has distances at most `ε` in the
clusters of `Γ₀`, between `a₂` and `a₁` in the clusters of `Γ₁` but not of `Γ₀`, and at least `b₁` between
the clusters of `Γ₁`. -/
def HasSeparated (𝒟 : Set (DistanceFunction n)) : Prop :=
  ∀ Γ₀ Γ₁ : Partition n, Γ₀ ≤ Γ₁ → ∀ a₁ b₁ : ℝ, 0 < a₁ → a₁ < b₁ → ∃ a₂, 0 < a₂ ∧ a₂ ≤ a₁ ∧
    ∀ ε > 0, ∃ d ∈ 𝒟, (∀ i j, SameCluster Γ₀ i j → d.dist i j ≤ ε) ∧
      (∀ i j, SameCluster Γ₁ i j → ¬ SameCluster Γ₀ i j → a₂ ≤ d.dist i j ∧ d.dist i j ≤ a₁) ∧
      ∀ i j, ¬ SameCluster Γ₁ i j → b₁ ≤ d.dist i j

/-- **Theorem 3.1** for a class `𝒟` of distance functions that is closed under scaling and has the
distance functions that the proof constructs. -/
theorem isAntichain_image (hscale : ∀ d ∈ 𝒟, ∀ (α : ℝ) (hα : 0 < α), d.scale α hα ∈ 𝒟)
    (hsep : HasSeparated 𝒟) (hs : ScaleInvariantOn 𝒟 f) (hc : ConsistentOn 𝒟 f) :
    IsAntichain (· ≤ ·) (f '' 𝒟) := by
  intro Γ₀ h₀ Γ₁ h₁ hne hle
  have hle : Γ₀ ≤ Γ₁ := hle
  obtain ⟨a₀, b₀, ha₀, hab₀, hf₀⟩ := exists_forcingOn hc h₀
  obtain ⟨a₁, b₁, ha₁, hab₁, hf₁⟩ := exists_forcingOn hc h₁
  have hb₀ : 0 < b₀ := ha₀.trans hab₀
  obtain ⟨a₂, ha₂, ha₂₁, hd⟩ := hsep Γ₀ Γ₁ hle a₁ b₁ ha₁ hab₁
  -- `ε < a₀ a₂ / b₀`
  obtain ⟨ε, hε, hεlt⟩ := exists_between (show 0 < a₀ * a₂ / b₀ by positivity)
  obtain ⟨d, hd𝒟, hd₀, hd₁, hd₂⟩ := hd ε hε
  have hεa : ε ≤ a₁ := by
    refine hεlt.le.trans (((div_le_iff₀ hb₀).2 ?_).trans ha₂₁)
    nlinarith
  -- `d` `(a₁, b₁)`-conforms to `Γ₁`
  have hfd : f d = Γ₁ := by
    refine hf₁ d hd𝒟 ⟨fun i j hij => ?_, hd₂⟩
    by_cases h : SameCluster Γ₀ i j
    · exact (hd₀ i j h).trans hεa
    · exact (hd₁ i j hij h).2
  -- `d' = (b₀ / a₂) · d` `(a₀, b₀)`-conforms to `Γ₀`
  have hα : 0 < b₀ / a₂ := by positivity
  have hfd' : f (d.scale (b₀ / a₂) hα) = Γ₀ := by
    refine hf₀ _ (hscale d hd𝒟 _ hα) ⟨fun i j hij => ?_, fun i j hij => ?_⟩
    · rw [scale_dist]
      calc b₀ / a₂ * d.dist i j ≤ b₀ / a₂ * (a₀ * a₂ / b₀) :=
            mul_le_mul_of_nonneg_left ((hd₀ i j hij).trans hεlt.le) hα.le
        _ = a₀ := by field_simp
    · rw [scale_dist]
      have h2 : a₂ ≤ d.dist i j := by
        by_cases h : SameCluster Γ₁ i j
        · exact (hd₁ i j h hij).1
        · exact (ha₂₁.trans hab₁.le).trans (hd₂ i j h)
      calc b₀ = b₀ / a₂ * a₂ := by field_simp
        _ ≤ b₀ / a₂ * d.dist i j := mul_le_mul_of_nonneg_left h2 hα.le
  exact hne (hfd'.symm.trans ((hs d hd𝒟 _ hα (hscale d hd𝒟 _ hα)).trans hfd))

/-! ### All distance functions, and the metrics -/

/-- The distance function of the paper's proof takes the values `ε`, `a₁` and `b₁`. When `ε ≤ a₁`, it is a
metric. -/
theorem hasSeparated_isMetric : HasSeparated {d : DistanceFunction n | d.IsMetric} := by
  intro Γ₀ Γ₁ h01 a₁ b₁ ha₁ hab₁
  refine ⟨a₁, ha₁, le_rfl, fun ε hε => ?_⟩
  have hb₁ : 0 < b₁ := ha₁.trans hab₁
  have hε' : 0 < min ε a₁ := lt_min hε ha₁
  refine ⟨threeLevel Γ₀ Γ₁ (min ε a₁) a₁ b₁ hε' ha₁ hb₁,
    threeLevel_isMetric h01 hε' (min_le_right _ _) hab₁.le ha₁ hb₁,
    fun i j h => ?_, fun i j h h' => ?_, fun i j h => ?_⟩
  · by_cases hij : i = j
    · simp [threeLevel, hij, hε.le]
    · simp [threeLevel, hij, h]
  · have hij : i ≠ j := by rintro rfl; exact h' (SameCluster.refl _ _)
    simp [threeLevel, hij, h, h']
  · have hij : i ≠ j := by rintro rfl; exact h (SameCluster.refl _ _)
    have h' : ¬ SameCluster Γ₀ i j := fun h' => h (le_iff_sameCluster.1 h01 i j h')
    simp [threeLevel, hij, h, h']

theorem HasSeparated.mono {𝒟' : Set (DistanceFunction n)} (h : HasSeparated 𝒟) (hsub : 𝒟 ⊆ 𝒟') :
    HasSeparated 𝒟' := fun Γ₀ Γ₁ h01 a₁ b₁ ha₁ hab₁ => by
  obtain ⟨a₂, ha₂, ha₂₁, H⟩ := h Γ₀ Γ₁ h01 a₁ b₁ ha₁ hab₁
  refine ⟨a₂, ha₂, ha₂₁, fun ε hε => ?_⟩
  obtain ⟨d, hd, hd'⟩ := H ε hε
  exact ⟨d, hsub hd, hd'⟩

/-- **Theorem 3.1** (`thm:3.1`). If a clustering function satisfies Scale-Invariance and Consistency,
then its range is an antichain. -/
theorem theorem3_1 (f : ClusteringFunction n) (hs : ScaleInvariant f) (hc : Consistent f) :
    IsAntichain (· ≤ ·) (Set.range f) := by
  rw [← Set.image_univ]
  exact isAntichain_image (fun _ _ _ _ => trivial)
    (hasSeparated_isMetric.mono (Set.subset_univ _)) (hs.on _) (hc.on _)

/-- **Theorem 3.1 for metrics** (`rem:restricted-metric`). -/
theorem theorem3_1_metric (f : ClusteringFunction n) (hs : ScaleInvariantOn {d | d.IsMetric} f)
    (hc : ConsistentOn {d | d.IsMetric} f) :
    IsAntichain (· ≤ ·) (f '' {d | d.IsMetric}) :=
  isAntichain_image (fun _ hd α hα => IsMetric.scale hd α hα) hasSeparated_isMetric hs hc

/-! ### Points in a Euclidean space -/

/-- The index of the cluster of a point. -/
def clusterIndex (Γ : Partition n) (i : Fin n) : ℕ := (leastPoint Γ i).val

theorem clusterIndex_lt (Γ : Partition n) (i : Fin n) : clusterIndex Γ i < n := Fin.isLt _

theorem clusterIndex_eq_iff {Γ : Partition n} {i j : Fin n} :
    clusterIndex Γ i = clusterIndex Γ j ↔ SameCluster Γ i j := by
  rw [clusterIndex, clusterIndex, Fin.val_inj, leastPoint_eq_iff]

theorem one_le_abs_sub_of_ne {a b : ℕ} (h : a ≠ b) : (1 : ℝ) ≤ |(a : ℝ) - b| := by
  have h1 : (1 : ℤ) ≤ |(a : ℤ) - b| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast h))
  exact_mod_cast h1

theorem abs_sub_le_of_lt {a b n : ℕ} (ha : a < n) (hb : b < n) : |(a : ℝ) - b| ≤ n := by
  have h1 : (a : ℝ) < n := by exact_mod_cast ha
  have h2 : (b : ℝ) < n := by exact_mod_cast hb
  have h3 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h4 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- On a line, the clusters of `Γ₁` far apart, the clusters of `Γ₀` in each at distances of the order of
`a₁ / n`, and the points of each cluster of `Γ₀` close together. Here `a₂ = a₁ / (4 n)`. -/
theorem hasSeparated_isEuclidean {m : ℕ} (hm : 1 ≤ m) :
    HasSeparated {d : DistanceFunction n | d.IsEuclidean m} := by
  intro Γ₀ Γ₁ h01 a₁ b₁ ha₁ hab₁
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨a₁, ha₁, le_rfl, fun ε hε => ⟨twoLevel ⊥ 1 1 one_pos one_pos,
      ⟨fun _ => 0, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- the spacing `A` of the clusters of `Γ₀`
  set A := a₁ / (2 * n) with hA
  have hA0 : 0 < A := by positivity
  have hAn : A * n = a₁ / 2 := by rw [hA]; field_simp
  refine ⟨A / 2, by positivity, ?_, fun ε hε => ?_⟩
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  -- the spacing `E` of the points, and the spacing `B` of the clusters of `Γ₁`
  set E := min ε (A / 2) / n with hE
  have hE0 : 0 < E := by positivity
  have hEn : E * n = min ε (A / 2) := by rw [hE]; field_simp
  have hEε : E * n ≤ ε := hEn ▸ min_le_left _ _
  have hEA : E * n ≤ A / 2 := hEn ▸ min_le_right _ _
  have hAa : A / 2 ≤ a₁ / 2 := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  set B := b₁ + a₁ with hB
  have hB0 : 0 < B := by linarith
  let x : Fin n → ℝ := fun i => B * clusterIndex Γ₁ i + A * clusterIndex Γ₀ i + E * i.val
  -- the three terms of the difference of two points
  have hx : ∀ i j, x i - x j = B * ((clusterIndex Γ₁ i : ℝ) - clusterIndex Γ₁ j) +
      A * ((clusterIndex Γ₀ i : ℝ) - clusterIndex Γ₀ j) + E * ((i.val : ℝ) - j.val) := by
    intro i j; simp only [x]; ring
  have t0 : ∀ i j : Fin n, |A * ((clusterIndex Γ₀ i : ℝ) - clusterIndex Γ₀ j)| ≤ a₁ / 2 := by
    intro i j
    rw [abs_mul, abs_of_pos hA0, ← hAn]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_of_lt (clusterIndex_lt _ _) (clusterIndex_lt _ _))
      hA0.le
  have tE : ∀ i j : Fin n, |E * ((i.val : ℝ) - j.val)| ≤ E * n := by
    intro i j
    rw [abs_mul, abs_of_pos hE0]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_of_lt i.isLt j.isLt) hE0.le
  have c0 : ∀ i j, SameCluster Γ₀ i j → |x i - x j| = E * |(i.val : ℝ) - j.val| := by
    intro i j h
    rw [hx, clusterIndex_eq_iff.2 h, clusterIndex_eq_iff.2 (le_iff_sameCluster.1 h01 i j h), sub_self,
      sub_self, mul_zero, mul_zero, zero_add, zero_add, abs_mul, abs_of_pos hE0]
  have c1 : ∀ i j, SameCluster Γ₁ i j → ¬ SameCluster Γ₀ i j →
      A / 2 ≤ |x i - x j| ∧ |x i - x j| ≤ a₁ := by
    intro i j h h'
    have h1 : A ≤ |A * ((clusterIndex Γ₀ i : ℝ) - clusterIndex Γ₀ j)| := by
      rw [abs_mul, abs_of_pos hA0]
      exact le_mul_of_one_le_right hA0.le
        (one_le_abs_sub_of_ne fun e => h' (clusterIndex_eq_iff.1 e))
    have h2 := tE i j
    have h3 := t0 i j
    rw [hx, clusterIndex_eq_iff.2 h, sub_self, mul_zero, zero_add]
    constructor
    · have := abs_sub_abs_le_abs_add (A * ((clusterIndex Γ₀ i : ℝ) - clusterIndex Γ₀ j))
        (E * ((i.val : ℝ) - j.val))
      linarith
    · have := abs_add_le (A * ((clusterIndex Γ₀ i : ℝ) - clusterIndex Γ₀ j))
        (E * ((i.val : ℝ) - j.val))
      linarith
  have c2 : ∀ i j, ¬ SameCluster Γ₁ i j → b₁ ≤ |x i - x j| := by
    intro i j h
    have h1 : B ≤ |B * ((clusterIndex Γ₁ i : ℝ) - clusterIndex Γ₁ j)| := by
      rw [abs_mul, abs_of_pos hB0]
      exact le_mul_of_one_le_right hB0.le
        (one_le_abs_sub_of_ne fun e => h (clusterIndex_eq_iff.1 e))
    have h2 := tE i j
    have h3 := t0 i j
    have h4 := abs_sub_abs_le_abs_add (B * ((clusterIndex Γ₁ i : ℝ) - clusterIndex Γ₁ j))
      (A * ((clusterIndex Γ₀ i : ℝ) - clusterIndex Γ₀ j) + E * ((i.val : ℝ) - j.val))
    have h5 := abs_add_le (A * ((clusterIndex Γ₀ i : ℝ) - clusterIndex Γ₀ j))
      (E * ((i.val : ℝ) - j.val))
    rw [hx, add_assoc]
    linarith
  -- the points are distinct
  have hinj : ∀ i j, |x i - x j| = 0 ↔ i = j := by
    intro i j
    constructor
    · intro h
      by_contra hij
      by_cases h1 : SameCluster Γ₁ i j
      · by_cases h0 : SameCluster Γ₀ i j
        · rw [c0 i j h0] at h
          have := one_le_abs_sub_of_ne (fun e => hij (Fin.ext e) : i.val ≠ j.val)
          nlinarith
        · have := (c1 i j h1 h0).1
          linarith
      · have := c2 i j h1
        linarith
    · rintro rfl; simp
  let d : DistanceFunction n :=
    { dist := fun i j => |x i - x j|
      nonneg := fun _ _ => abs_nonneg _
      eq_zero_iff := hinj
      symm := fun _ _ => abs_sub_comm _ _ }
  refine ⟨d, ⟨fun i => EuclideanSpace.single ⟨0, hm⟩ (x i), fun i j => ?_⟩, fun i j h => ?_, c1, c2⟩
  · rw [PiLp.dist_single_same, Real.dist_eq]
  · change |x i - x j| ≤ ε
    rw [c0 i j h]
    exact (mul_le_mul_of_nonneg_left (abs_sub_le_of_lt i.isLt j.isLt) hE0.le).trans hEε

/-- **Theorem 3.1 for `n` points in a Euclidean space** (`rem:restricted-euclidean`), of a given
dimension `m`. -/
theorem theorem3_1_euclidean (m : ℕ) (f : ClusteringFunction n)
    (hs : ScaleInvariantOn {d | d.IsEuclidean m} f) (hc : ConsistentOn {d | d.IsEuclidean m} f) :
    IsAntichain (· ≤ ·) (f '' {d | d.IsEuclidean m}) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- a space of dimension `0` has one point, so there is at most one point and one partition
    rintro _ ⟨d, ⟨x, hx⟩, rfl⟩ _ - hne -
    refine hne (eq_of_sameCluster_iff fun i j => ?_)
    have hij : i = j := (d.eq_zero_iff i j).1 (by rw [hx, Subsingleton.elim (x i) (x j), _root_.dist_self])
    subst hij
    exact iff_of_true (SameCluster.refl _ _) (SameCluster.refl _ _)
  · exact isAntichain_image (fun _ hd α hα => IsEuclidean.scale hd α hα)
      (hasSeparated_isEuclidean hm) hs hc

/-- **Theorem 3.1 for `n` points in a Euclidean space** (`rem:restricted-euclidean-any`), of any
dimension. -/
theorem theorem3_1_euclidean_any (f : ClusteringFunction n)
    (hs : ScaleInvariantOn {d | ∃ m, d.IsEuclidean m} f)
    (hc : ConsistentOn {d | ∃ m, d.IsEuclidean m} f) :
    IsAntichain (· ≤ ·) (f '' {d | ∃ m, d.IsEuclidean m}) :=
  isAntichain_image (fun _ ⟨m, hd⟩ α hα => ⟨m, IsEuclidean.scale hd α hα⟩)
    ((hasSeparated_isEuclidean le_rfl).mono fun _ hd => ⟨1, hd⟩) hs hc

end Kleinberg2002
