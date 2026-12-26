module

public import Kleinberg2002.Basic.Algebra.BigOperators.IteMem
public import Kleinberg2002.CentroidBased.Construction

/-! # Theorem 4.1: centroid-based clustering is not consistent

The proof is the paper's sketch, which describes `k = 2`. For the first distance function, an optimal set
of centroids has one point in `X`, one in `Y` and each far point, so the clusters are the blocks. The
second distance function is a transformation of the first for these clusters. For it, an optimal set of
centroids has one point in each half of `X` and each far point, so the clusters are not the blocks. The far
points extend the argument to `k > 2`. The bound is `n ≥ k + 3`: then each half of `X` has at least two
points. No smaller one is possible (`exists_consistent_iff`). -/

@[expose] public section

namespace Kleinberg2002

open scoped NNReal

variable {n : ℕ}

/-- The `(k, g)`-centroid clustering functions of a class `𝒟` of distance functions. -/
def IsCentroidClusteringOn (𝒟 : Set (DistanceFunction n)) (k : ℕ) (g : ℝ≥0 → ℝ≥0)
    (f : ClusteringFunction n) : Prop :=
  ∀ d ∈ 𝒟, IsCentroidPartition k g d (f d)

theorem coe_centroidCost (g : ℝ≥0 → ℝ≥0) (d : DistanceFunction n) (T : Finset (Fin n)) :
    (centroidCost g d T : ℝ) = ∑ i, (g (d.distTo i T) : ℝ) := by
  simp [centroidCost]

/-- An upper bound on the cost of `T`: the points of `U`, outside `T`, are at a distance at most `y` from
`T`, and the others at most `x`. -/
theorem centroidCost_le {g : ℝ≥0 → ℝ≥0} (hmono : Monotone g) {d : DistanceFunction n}
    {T U : Finset (Fin n)} (h : Disjoint T U) {x y : ℝ≥0} (hU : ∀ i ∈ U, d.distTo i T ≤ y)
    (hx : ∀ i ∉ T, i ∉ U → d.distTo i T ≤ x) :
    (centroidCost g d T : ℝ) ≤ T.card * g 0 + U.card * g y + (n - T.card - U.card) * g x := by
  have hs := Finset.sum_ite_mem_ite_mem_const h (g 0 : ℝ) (g y) (g x)
  rw [Fintype.card_fin] at hs
  rw [coe_centroidCost, ← hs]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h1 h2
  · rw [distTo_of_mem h1]
  · exact NNReal.coe_le_coe.2 (hmono (hU i h2))
  · exact NNReal.coe_le_coe.2 (hmono (hx i h1 h2))

/-- A lower bound on the cost of `T`: the points of `U`, outside `T`, are at a distance at least `y` from
`T`, and the others outside `T` at least `x`. -/
theorem le_centroidCost {g : ℝ≥0 → ℝ≥0} (hmono : Monotone g) {d : DistanceFunction n}
    {T U : Finset (Fin n)} (hT : T.Nonempty) (h : Disjoint T U) {x y : ℝ≥0}
    (hU : ∀ i ∈ U, ∀ t ∈ T, (y : ℝ) ≤ d.dist i t)
    (hx : ∀ i ∉ T, i ∉ U → ∀ t ∈ T, (x : ℝ) ≤ d.dist i t) :
    T.card * (g 0 : ℝ) + U.card * g y + (n - T.card - U.card) * g x ≤ centroidCost g d T := by
  have hs := Finset.sum_ite_mem_ite_mem_const h (g 0 : ℝ) (g y) (g x)
  rw [Fintype.card_fin] at hs
  rw [coe_centroidCost, ← hs]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h1 h2
  · exact NNReal.coe_le_coe.2 (hmono zero_le)
  · exact NNReal.coe_le_coe.2 (hmono (le_distTo hT (hU i h2)))
  · exact NNReal.coe_le_coe.2 (hmono (le_distTo hT (hx i h1 h2)))

/-- When the cost of `T` is less than `g(R)`, `T` contains each point at the distance `R` from the
others. -/
theorem mem_of_centroidCost_lt {g : ℝ≥0 → ℝ≥0} (hmono : Monotone g) {d : DistanceFunction n}
    {T : Finset (Fin n)} (hT : T.Nonempty) {R : ℝ≥0} (h : centroidCost g d T < g R) {z : Fin n}
    (hz : ∀ t, z ≠ t → d.dist z t = R) : z ∈ T := by
  by_contra hzT
  refine h.not_ge ((hmono (le_distTo hT fun t ht => ?_)).trans
    (Finset.single_le_sum (f := fun i => g (d.distTo i T)) (fun i _ => zero_le) (Finset.mem_univ z)))
  exact (hz t fun e => hzT (e ▸ ht)).ge

section Proof

variable {k s : ℕ} {g : ℝ≥0 → ℝ≥0} {ρ ε r q R : ℝ≥0} {hρ : 0 < ρ} {hε : 0 < ε} {hr : 0 < r} {hq : 0 < q}
  {hR : 0 < R}

/-- **Proof of Theorem 4.1** (`clm:first`). For the first distance function, the optimal choice of centroids
is one point from `X`, one point from `Y`, and each far point. -/
theorem centroids_first (hk : 2 ≤ k) (hs : 1 ≤ s) (hn : k + s + 2 ≤ n) (hmono : Monotone g) (hεr : ε ≤ r)
    (hrq : r < q) (hqR : q ≤ R) (hgq : g r < g q) (hgR : n * g q < g R) {T : Finset (Fin n)}
    (hT : T.card = k)
    (hmin : ∀ T' : Finset (Fin n), T'.card = k →
      centroidCost g (centroidDist n k s r ε r q R hr hε hr hq hR) T ≤
        centroidCost g (centroidDist n k s r ε r q R hr hε hr hq hR) T') :
    ∃ a b, block k s a = 0 ∧ block k s b = 1 ∧ ∀ i, i ∈ T ↔ 2 ≤ block k s i ∨ i = a ∨ i = b := by
  classical
  set d := centroidDist n k s r ε r q R hr hε hr hq hR with hd
  have hgq' : (g r : ℝ) < g q := NNReal.coe_lt_coe.2 hgq
  have hgR' : (n : ℝ) * g q < g R := by exact_mod_cast hgR
  have hg0 : (g 0 : ℝ) ≤ g q := NNReal.coe_le_coe.2 (hmono zero_le)
  have hgε : (g ε : ℝ) ≤ g r := NNReal.coe_le_coe.2 (hmono hεr)
  have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hkn : (k : ℝ) + s + 2 ≤ n := by exact_mod_cast hn
  -- the far points, the first point of `Y` and the first point of `X`
  let x : Fin n := ⟨k - 2 + s, by omega⟩
  let y : Fin n := ⟨k - 2, by omega⟩
  have hx : block k s x = 0 := block_eq_zero_iff.2 le_rfl
  have hy : block k s y = 1 := block_eq_one_iff.2 ⟨le_rfl, by simp only [y]; omega⟩
  let T₀ : Finset (Fin n) := insert x (Finset.univ.filter fun i => i.val < k - 1)
  have hT₀mem : ∀ i, i ∈ T₀ ↔ i = x ∨ i.val < k - 1 := fun i => by simp [T₀]
  have hT₀ : T₀.card = k := by
    rw [Finset.card_insert_of_notMem (by simp [x]; omega), Fin.card_filter_val_lt]
    omega
  have hle : (centroidCost g d T : ℝ) ≤ k * g 0 + (s - 1) * g ε + (n - k - (s - 1)) * g r := by
    refine (NNReal.coe_le_coe.2 (hmin T₀ hT₀)).trans ?_
    have h := centroidCost_le hmono (d := d) (T := T₀)
      (U := Finset.univ.filter fun i => k - 1 ≤ i.val ∧ i.val < k - 2 + s) (x := r) (y := ε)
      (Finset.disjoint_left.2 fun i hi hiU => by
        simp only [hT₀mem, Fin.ext_iff, x] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiU
        omega)
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact distTo_le (j := y) ((hT₀mem _).2 (Or.inr (by simp only [y]; omega)))
          (centroidDist_Y_le (block_eq_one_iff.2 (by omega)) hy))
      fun i hi hiU => by
        simp only [hT₀mem, Fin.ext_iff, x] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiU
        refine distTo_le (j := x) ((hT₀mem _).2 (Or.inl rfl)) (centroidDist_le_of_block_eq le_rfl hεr ?_)
        rw [hx, block_eq_zero_iff]
        omega
    rw [hT₀, Fin.card_filter_val_Ico (by omega), show k - 2 + s - (k - 1) = s - 1 by omega,
      Nat.cast_sub hs, Nat.cast_one] at h
    exact h
  have hcost : centroidCost g d T < g R := by
    have h1 : (k : ℝ) * g 0 ≤ k * g q := mul_le_mul_of_nonneg_left hg0 (Nat.cast_nonneg k)
    have h2 : ((s : ℝ) - 1) * g ε ≤ (s - 1) * g q :=
      mul_le_mul_of_nonneg_left (hgε.trans hgq'.le) (by linarith)
    have h3 : ((n : ℝ) - k - (s - 1)) * g r ≤ (n - k - (s - 1)) * g q :=
      mul_le_mul_of_nonneg_left hgq'.le (by linarith)
    exact NNReal.coe_lt_coe.1 (by linarith)
  have hfar : ∀ i, 2 ≤ block k s i → i ∈ T := fun z hz =>
    mem_of_centroidCost_lt hmono hTne hcost fun t ht => centroidDist_far ht hz
  -- without a centroid in `Y`, all its points are at the distance `q` from `T`
  obtain ⟨b, hbT, hb⟩ : ∃ b ∈ T, block k s b = 1 := by
    by_contra! H
    have h := le_centroidCost hmono (d := d) (T := T) (U := Finset.univ.filter fun i => block k s i = 1)
      hTne (Finset.disjoint_left.2 fun i hi hiU => H i hi (Finset.mem_filter.1 hiU).2) (x := r) (y := q)
      (fun i hi t ht => le_centroidDist_of_block_ne hqR fun e =>
        H t ht (e ▸ (Finset.mem_filter.1 hi).2))
      fun i hi hiU t ht => le_centroidDist_X le_rfl hrq.le hqR (by
        have h1 : block k s i ≠ 1 := fun h => hiU (by simp [h])
        have h2 : ¬ 2 ≤ block k s i := fun h => hi (hfar i h)
        omega) fun e => hi (e ▸ ht)
    rw [hT, card_Y (by omega)] at h
    have h1 : ((s : ℝ) - 1) * g ε ≤ (s - 1) * g q :=
      mul_le_mul_of_nonneg_left (hgε.trans hgq'.le) (by linarith)
    linarith
  -- without a centroid in `X`, all its points are at the distance `q` from `T`
  obtain ⟨a, haT, ha⟩ : ∃ a ∈ T, block k s a = 0 := by
    by_contra! H
    have h := le_centroidCost hmono (d := d) (T := T) (U := Finset.univ.filter fun i => block k s i = 0)
      hTne (Finset.disjoint_left.2 fun i hi hiU => H i hi (Finset.mem_filter.1 hiU).2) (x := ε) (y := q)
      (fun i hi t ht => le_centroidDist_of_block_ne hqR fun e =>
        H t ht (e ▸ (Finset.mem_filter.1 hi).2))
      fun i hi hiU t ht => le_centroidDist_Y (hεr.trans hrq.le) hqR (by
        have h1 : block k s i ≠ 0 := fun h => hiU (by simp [h])
        have h2 : ¬ 2 ≤ block k s i := fun h => hi (hfar i h)
        omega) fun e => hi (e ▸ ht)
    have hm : ((n - (k - 2 + s) : ℕ) : ℝ) = n - k + 2 - s := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hk]
      push_cast
      ring
    rw [hT, card_X, hm] at h
    have h1 : ((n : ℝ) - k + 1 - s) * g r ≤ (n - k + 1 - s) * g q :=
      mul_le_mul_of_nonneg_left hgq'.le (by linarith)
    linarith
  exact ⟨a, b, ha, hb, mem_iff_of_far hk hT hfar haT hbT (by omega) (by omega)
    fun e => by rw [e, hb] at ha; omega⟩

/-- For the first distance function, the clusters are the blocks. -/
theorem sameCluster_first (hk : 2 ≤ k) (hs : 1 ≤ s) (hn : k + s + 2 ≤ n) (hmono : Monotone g)
    (hεr : ε ≤ r) (hrq : r < q) (hqR : q ≤ R) (hgq : g r < g q) (hgR : n * g q < g R) {Γ : Partition n}
    (hΓ : IsCentroidPartition k g (centroidDist n k s r ε r q R hr hε hr hq hR) Γ) (i j : Fin n) :
    SameCluster Γ i j ↔ block k s i = block k s j := by
  obtain ⟨T, hT, hmin, c, hc, hcΓ⟩ := hΓ
  obtain ⟨a, b, ha, hb, hmem⟩ := centroids_first hk hs hn hmono hεr hrq hqR hgq hgR hT hmin
  -- each block has one centroid
  have hsurj : ∀ i, ∃ t ∈ T, block k s t = block k s i := fun i => by
    rcases Nat.lt_or_ge (block k s i) 2 with h | h
    · rcases (by omega : block k s i = 0 ∨ block k s i = 1) with h | h
      · exact ⟨a, (hmem a).2 (Or.inr (Or.inl rfl)), ha.trans h.symm⟩
      · exact ⟨b, (hmem b).2 (Or.inr (Or.inr rfl)), hb.trans h.symm⟩
    · exact ⟨i, (hmem i).2 (Or.inl h), rfl⟩
  have hinj : ∀ t ∈ T, ∀ t' ∈ T, block k s t = block k s t' → t = t' := fun t ht t' ht' h => by
    rcases (hmem t).1 ht with h1 | rfl | rfl
    · exact eq_of_block_eq h1 h
    all_goals
      rcases (hmem t').1 ht' with h2 | rfl | rfl
      · exact (eq_of_block_eq h2 h.symm).symm
      all_goals first | rfl | omega
  -- each point is assigned to the centroid of its block
  have hcb : ∀ i, block k s (c i) = block k s i := fun i => by
    by_contra hne
    obtain ⟨t, ht, hti⟩ := hsurj i
    have h1 := ((hc i).2 t ht).trans (centroidDist_le_of_block_eq le_rfl hεr hti.symm)
    have h2 := (le_centroidDist_of_block_ne hqR (Ne.symm hne)).trans h1
    exact absurd (NNReal.coe_le_coe.1 h2) (not_le.2 hrq)
  rw [hcΓ]
  constructor
  · intro h
    rw [← hcb i, ← hcb j, h]
  · intro h
    exact hinj _ (hc i).1 _ (hc j).1 (by rw [hcb, hcb, h])

/-- **Proof of Theorem 4.1** (`clm:second`). For the second distance function, the optimal choice of
centroids is one point from each half of `X`, and each far point. -/
theorem centroids_second (hk : 2 ≤ k) (hs : 1 ≤ s) (hs2 : s ≤ 2) (hn : k + s + 2 ≤ n) (hmono : Monotone g)
    (hρε : ρ < ε) (hεr : ε ≤ r) (hrq : r < q) (hqR : q ≤ R) (hg : g ρ + 2 * g q < 3 * g ε)
    (hgR : n * g q < g R) {T : Finset (Fin n)} (hT : T.card = k)
    (hmin : ∀ T' : Finset (Fin n), T'.card = k →
      centroidCost g (centroidDist n k s ρ ε r q R hρ hε hr hq hR) T ≤
        centroidCost g (centroidDist n k s ρ ε r q R hρ hε hr hq hR) T') :
    ∃ a b, (block k s a = 0 ∧ InFirstHalf k s a) ∧ (block k s b = 0 ∧ ¬ InFirstHalf k s b) ∧
      ∀ i, i ∈ T ↔ 2 ≤ block k s i ∨ i = a ∨ i = b := by
  classical
  set d := centroidDist n k s ρ ε r q R hρ hε hr hq hR with hd
  have hρr : ρ ≤ r := hρε.le.trans hεr
  have hεr' : (ε : ℝ) ≤ r := NNReal.coe_le_coe.2 hεr
  have hεq' : (ε : ℝ) ≤ q := NNReal.coe_le_coe.2 (hεr.trans hrq.le)
  have hg' : (g ρ : ℝ) + 2 * g q < 3 * g ε := by exact_mod_cast hg
  have hgR' : (n : ℝ) * g q < g R := by exact_mod_cast hgR
  have hgρ : (g ρ : ℝ) ≤ g ε := NNReal.coe_le_coe.2 (hmono hρε.le)
  have hgε : (g ε : ℝ) ≤ g q := NNReal.coe_le_coe.2 (hmono (hεr.trans hrq.le))
  have hg0 : (g 0 : ℝ) ≤ g q := NNReal.coe_le_coe.2 (hmono zero_le)
  have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
  have hkn : (k : ℝ) + s + 2 ≤ n := by exact_mod_cast hn
  -- the far points, the first point of `X` and the last one
  let x : Fin n := ⟨k - 2 + s, by omega⟩
  let z : Fin n := ⟨n - 1, by omega⟩
  have hx : block k s x = 0 := block_eq_zero_iff.2 le_rfl
  have hz : block k s z = 0 := block_eq_zero_iff.2 (by simp only [z]; omega)
  let T₁ : Finset (Fin n) := insert x (insert z (Finset.univ.filter fun i => i.val < k - 2))
  have hT₁mem : ∀ i, i ∈ T₁ ↔ i = x ∨ i = z ∨ i.val < k - 2 := fun i => by simp [T₁]
  have hT₁ : T₁.card = k := by
    rw [Finset.card_insert_of_notMem (by simp [x, z]; omega),
      Finset.card_insert_of_notMem (by simp [z]; omega), Fin.card_filter_val_lt]
    omega
  have hle : (centroidCost g d T : ℝ) ≤ k * g 0 + s * g q + (n - k - s) * g ρ := by
    refine (NNReal.coe_le_coe.2 (hmin T₁ hT₁)).trans ?_
    have h := centroidCost_le hmono (d := d) (T := T₁) (U := Finset.univ.filter fun i => block k s i = 1)
      (x := ρ) (y := q)
      (Finset.disjoint_left.2 fun i hi hiU => by
        have hi1 := (Finset.mem_filter.1 hiU).2
        rcases (hT₁mem i).1 hi with rfl | rfl | hi
        · omega
        · omega
        · have := two_le_block_iff (s := s).2 hi
          omega)
      (fun i hi => distTo_le (j := x) ((hT₁mem _).2 (Or.inl rfl))
        (centroidDist_XY (Finset.mem_filter.1 hi).2 hx).le)
      fun i hi hiU => by
        have h1 : block k s i ≠ 1 := fun h => hiU (by simp [h])
        have h2 : ¬ 2 ≤ block k s i := fun h => hi ((hT₁mem i).2 (Or.inr (Or.inr (two_le_block_iff.1 h))))
        have hi0 : block k s i = 0 := by omega
        by_cases hhalf : InFirstHalf k s i
        · refine distTo_le (j := x) ((hT₁mem _).2 (Or.inl rfl))
            (centroidDist_half_le hi0 hx (iff_of_true hhalf ?_))
          simp only [InFirstHalf, x]; omega
        · refine distTo_le (j := z) ((hT₁mem _).2 (Or.inr (Or.inl rfl)))
            (centroidDist_half_le hi0 hz (iff_of_false hhalf ?_))
          simp only [InFirstHalf, z]; omega
    rw [hT₁, card_Y (by omega)] at h
    exact h
  have hcost : centroidCost g d T < g R := by
    have h1 : (k : ℝ) * g 0 ≤ k * g q := mul_le_mul_of_nonneg_left hg0 (Nat.cast_nonneg k)
    have h2 : ((n : ℝ) - k - s) * g ρ ≤ (n - k - s) * g q :=
      mul_le_mul_of_nonneg_left (hgρ.trans hgε) (by linarith)
    exact NNReal.coe_lt_coe.1 (by linarith)
  have hfar : ∀ i, 2 ≤ block k s i → i ∈ T := fun z hz =>
    mem_of_centroidCost_lt hmono hTne hcost fun t ht => centroidDist_far ht hz
  -- at most `s` points outside `T` are at a distance at least `ε` from it
  have hfew : ∀ U : Finset (Fin n), Disjoint T U → (∀ i ∈ U, ∀ t ∈ T, (ε : ℝ) ≤ d.dist i t) →
      U.card ≤ s := fun U hTU hU => by
    by_contra! hcard
    have h := le_centroidCost hmono (d := d) hTne hTU (x := ρ) (y := ε) hU fun i hi _ t ht => by
      have hit : i ≠ t := fun e => hi (e ▸ ht)
      have h2 : ¬ 2 ≤ block k s i := fun h => hi (hfar i h)
      rcases (by omega : block k s i = 0 ∨ block k s i = 1) with h0 | h0
      · exact le_centroidDist_X hρr hrq.le hqR h0 hit
      · exact (NNReal.coe_le_coe.2 hρε.le).trans
          (le_centroidDist_Y (hεr.trans hrq.le) hqR h0 hit)
    rw [hT] at h
    have hcard' : (s : ℝ) + 1 ≤ U.card := by exact_mod_cast hcard
    have h1 : ((s : ℝ) + 1) * (g ε - g ρ) ≤ U.card * (g ε - g ρ) :=
      mul_le_mul_of_nonneg_right hcard' (by linarith)
    rcases (by omega : s = 1 ∨ s = 2) with rfl | rfl <;> push_cast at h h1 hle <;> linarith
  -- some centroid is in `X`, which has more than `s` points
  obtain ⟨t₀, ht₀T, ht₀⟩ : ∃ t ∈ T, block k s t = 0 := by
    by_contra! H
    have h := hfew (Finset.univ.filter fun i => block k s i = 0)
      (Finset.disjoint_left.2 fun i hi hiU => H i hi (Finset.mem_filter.1 hiU).2)
      fun i hi t ht => hεq'.trans (le_centroidDist_of_block_ne hqR fun e =>
        H t ht (e ▸ (Finset.mem_filter.1 hi).2))
    rw [card_X] at h
    omega
  -- so at most one centroid is in `Y`
  have hY : s ≤ (Finset.univ.filter fun i => block k s i = 1 ∧ i ∉ T).card + 1 := by
    have h1 : insert t₀ ((Finset.univ.filter fun i => 2 ≤ block k s i) ∪
        Finset.univ.filter fun i => block k s i = 1 ∧ i ∈ T) ⊆ T := fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with rfl | hi | hi
      exacts [ht₀T, hfar i hi, hi.2]
    have h2 := Finset.card_le_card h1
    rw [Finset.card_insert_of_notMem (by simp [ht₀]), Finset.card_union_of_disjoint
      (Finset.disjoint_filter.2 fun i _ h h' => by omega), card_far (by omega), hT] at h2
    have h3 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun i : Fin n =>
      block k s i = 1) (fun i => i ∈ T)
    rw [Finset.filter_filter, Finset.filter_filter, card_Y (by omega)] at h3
    omega
  -- a half of `X` without a centroid has two points at the distance `r` or more from `T`
  have hhalf : ∀ u v : Fin n, u ≠ v → block k s u = 0 → block k s v = 0 →
      (∀ t ∈ T, block k s t = 0 → ¬ (InFirstHalf k s u ↔ InFirstHalf k s t)) →
      (∀ t ∈ T, block k s t = 0 → ¬ (InFirstHalf k s v ↔ InFirstHalf k s t)) → False := by
    intro u v huv hu hv hut hvt
    have hdist : ∀ i, block k s i = 0 →
        (∀ t ∈ T, block k s t = 0 → ¬ (InFirstHalf k s i ↔ InFirstHalf k s t)) →
        ∀ t ∈ T, (ε : ℝ) ≤ d.dist i t := fun i hi0 hi t ht => by
      by_cases ht0 : block k s t = 0
      · rw [hd, centroidDist_halves hi0 ht0 (hi t ht ht0)]
        exact hεr'
      · exact hεq'.trans (le_centroidDist_of_block_ne hqR fun e => ht0 (e ▸ hi0))
    have h := hfew (insert u (insert v (Finset.univ.filter fun i => block k s i = 1 ∧ i ∉ T)))
      (Finset.disjoint_left.2 fun i hiT hi => by
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hi with rfl | rfl | hi
        exacts [hut _ hiT hu Iff.rfl, hvt _ hiT hv Iff.rfl, hi.2 hiT])
      fun i hi t ht => by
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hi with rfl | rfl | hi
        · exact hdist _ hu hut t ht
        · exact hdist _ hv hvt t ht
        · exact le_centroidDist_Y (hεr.trans hrq.le) hqR hi.1 fun e => hi.2 (e ▸ ht)
    rw [Finset.card_insert_of_notMem (by simp [huv, hu]), Finset.card_insert_of_notMem (by simp [hv])] at h
    omega
  obtain ⟨a, haT, ha⟩ : ∃ a ∈ T, block k s a = 0 ∧ InFirstHalf k s a := by
    by_contra! H
    refine hhalf x ⟨k - 2 + s + 1, by omega⟩ (by simp [x]) hx (block_eq_zero_iff.2 (by simp only; omega))
      ?_ ?_ <;>
    exact fun t ht ht0 h => H t ht ht0 (h.1 (by simp only [InFirstHalf, x]; omega))
  obtain ⟨b, hbT, hb⟩ : ∃ b ∈ T, block k s b = 0 ∧ ¬ InFirstHalf k s b := by
    by_contra! H
    refine hhalf z ⟨n - 2, by omega⟩ (by simp only [z, ne_eq, Fin.mk.injEq]; omega) hz
      (block_eq_zero_iff.2 (by simp only; omega)) ?_ ?_ <;>
    exact fun t ht ht0 h => absurd (h.2 (H t ht ht0)) (by simp only [InFirstHalf, z]; omega)
  exact ⟨a, b, ha, hb, mem_iff_of_far hk hT hfar haT hbT (by omega) (by omega)
    fun e => hb.2 (e ▸ ha.2)⟩

/-- For the second distance function, the clusters are not the blocks: the centroids of the two halves of
`X` are in different clusters. -/
theorem not_sameCluster_second (hk : 2 ≤ k) (hs : 1 ≤ s) (hs2 : s ≤ 2) (hn : k + s + 2 ≤ n)
    (hmono : Monotone g) (hρε : ρ < ε) (hεr : ε ≤ r) (hrq : r < q) (hqR : q ≤ R)
    (hg : g ρ + 2 * g q < 3 * g ε) (hgR : n * g q < g R) {Γ : Partition n}
    (hΓ : IsCentroidPartition k g (centroidDist n k s ρ ε r q R hρ hε hr hq hR) Γ) :
    ¬ ∀ i j, SameCluster Γ i j ↔ block k s i = block k s j := by
  intro hblocks
  obtain ⟨T, hT, hmin, c, hc, hcΓ⟩ := hΓ
  obtain ⟨a, b, ha, hb, hmem⟩ := centroids_second hk hs hs2 hn hmono hρε hεr hrq hqR hg hgR hT hmin
  have hab : c a = c b := (hcΓ a b).1 ((hblocks a b).2 (ha.1.trans hb.1.symm))
  rw [centroid_eq_self hc ((hmem a).2 (Or.inr (Or.inl rfl))),
    centroid_eq_self hc ((hmem b).2 (Or.inr (Or.inr rfl)))] at hab
  exact hb.2 (hab ▸ ha.2)

end Proof

/-- **Theorem 4.1 for metrics** (`rem:metric-4.1`), with the bound `n ≥ k + 3`. -/
theorem theorem4_1_metric {k : ℕ} (hk : 2 ≤ k) (hn : k + 3 ≤ n) {g : ℝ≥0 → ℝ≥0} (hg : Continuous g)
    (hmono : Monotone g) (hunb : ¬ BddAbove (Set.range g)) (f : ClusteringFunction n)
    (hf : IsCentroidClusteringOn {d | d.IsMetric} k g f) : ¬ ConsistentOn {d | d.IsMetric} f := by
  intro hcons
  obtain ⟨ρ, ε, r, q, R, hρ, hρε, hεr, hrq, hqR, hgq, hconst, hgR⟩ := exists_constants hg hmono hunb n
  have hε : 0 < ε := hρ.trans hρε
  have hr : 0 < r := hε.trans hεr
  have hq : 0 < q := hr.trans hrq
  have hR : 0 < R := hq.trans_le hqR
  -- the number of points of `Y`, with which `X` has an even number of points
  obtain ⟨s, hs, hs2, hsn⟩ : ∃ s, 1 ≤ s ∧ s ≤ 2 ∧ k + s + 2 ≤ n ∧ Even (n - (k - 2 + s)) := by
    rcases Nat.even_or_odd (n - (k - 2 + 1)) with h | h
    · exact ⟨1, le_rfl, one_le_two, by omega, h⟩
    · obtain ⟨m, hm⟩ := h
      exact ⟨2, one_le_two, le_rfl, by omega, m, by omega⟩
  have hm : (centroidDist n k s r ε r q R hr hε hr hq hR).IsMetric :=
    centroidDist_isMetric le_rfl hεr.le hrq.le hqR
  have hm' : (centroidDist n k s ρ ε r q R hρ hε hr hq hR).IsMetric :=
    centroidDist_isMetric (hρε.trans hεr).le hεr.le hrq.le hqR
  have h1 := sameCluster_first hk hs hsn.1 hmono hεr.le hrq hqR hgq hgR (hf _ hm)
  have h2 := hcons _ hm _ hm' (isTransformation_centroidDist (hρε.trans hεr).le h1)
  exact not_sameCluster_second hk hs hs2 hsn.1 hmono hρε hεr.le hrq hqR hconst hgR (hf _ hm') (h2 ▸ h1)

/-- **Theorem 4.1** (`thm:4.1`), with the bound `n ≥ k + 3`. -/
theorem not_consistent_of_isCentroidClustering {k : ℕ} (hk : 2 ≤ k) (hn : k + 3 ≤ n) {g : ℝ≥0 → ℝ≥0}
    (hg : Continuous g) (hmono : Monotone g) (hunb : ¬ BddAbove (Set.range g))
    (f : ClusteringFunction n) (hf : IsCentroidClustering k g f) : ¬ Consistent f := fun h =>
  theorem4_1_metric hk hn hg hmono hunb f (fun d _ => hf d) (h.on _)

/-- **Theorem 4.1** (`thm:4.1`). For every `k ≥ 2`, for `n` sufficiently large relative to `k`, and for
every continuous, nondecreasing and unbounded `g : ℝ⁺ → ℝ⁺`, no `(k, g)`-centroid clustering function
satisfies Consistency. -/
theorem theorem4_1 {k : ℕ} (hk : 2 ≤ k) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ g : ℝ≥0 → ℝ≥0, Continuous g → Monotone g → ¬ BddAbove (Set.range g) →
      ∀ f : ClusteringFunction n, IsCentroidClustering k g f → ¬ Consistent f :=
  ⟨k + 3, fun _ hn _ hg hmono hunb f hf =>
    not_consistent_of_isCentroidClustering hk hn hg hmono hunb f hf⟩

/-- **Section 4** (`rem:k-median`). The `k`-median function, with `g` the identity, does not satisfy
Consistency for `n ≥ k + 3`. -/
theorem kMedian_not_consistent {k : ℕ} (hk : 2 ≤ k) (hn : k + 3 ≤ n) (f : ClusteringFunction n)
    (hf : IsCentroidClustering k id f) : ¬ Consistent f :=
  not_consistent_of_isCentroidClustering hk hn continuous_id monotone_id
    (by simp) f hf

/-- **Section 4** (`rem:k-means`). The `k`-means function, with `g(d) = d²`, does not satisfy Consistency
for `n ≥ k + 3`. -/
theorem kMeans_not_consistent {k : ℕ} (hk : 2 ≤ k) (hn : k + 3 ≤ n) (f : ClusteringFunction n)
    (hf : IsCentroidClustering k (fun x => x ^ 2) f) : ¬ Consistent f := by
  refine not_consistent_of_isCentroidClustering hk hn (continuous_pow 2)
    (fun _ _ h => pow_le_pow_left₀ zero_le h 2) ?_ f hf
  rintro ⟨M, hM⟩
  have h1 : (M + 1) ^ 2 ≤ M := hM ⟨M + 1, rfl⟩
  have h2 : M + 1 ≤ (M + 1) ^ 2 := le_self_pow₀ le_add_self two_ne_zero
  exact absurd (h2.trans h1) (not_le.2 (lt_add_one M))

end Kleinberg2002
