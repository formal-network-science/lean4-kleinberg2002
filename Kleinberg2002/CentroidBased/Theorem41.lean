module

public import Kleinberg2002.Basic.Algebra.BigOperators.IteMem
public import Kleinberg2002.CentroidBased.Construction

/-! # Theorem 4.1: centroid-based clustering is not consistent

The proof follows the paper's sketch, which describes `k = 2`. For the first distance function, an
optimal set of `k` centroids has one point in `X`, the point of `Y` and each far point, so the clusters
are the blocks. The second distance function is a transformation of the first for these clusters. For it,
an optimal set of `k` centroids has one point in each half of `X` and each far point, so the clusters are
not the blocks. The far points extend the argument to `k > 2`. The bound is `n ≥ k + 3`: then each half of
`X` has at least two points. No smaller one is possible (`exists_consistent_iff`). -/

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

variable {k : ℕ} {g : ℝ≥0 → ℝ≥0} {ρ r q R : ℝ≥0} {hρ : 0 < ρ} {hr : 0 < r} {hq : 0 < q} {hR : 0 < R}

/-- **Proof of Theorem 4.1** (`clm:first`). For the first distance function, the optimal choice of centroids
is one point from `X`, the point of `Y` and each far point, and the clusters are the blocks. -/
theorem sameCluster_first (hk : 2 ≤ k) (hn : k + 3 ≤ n) (hmono : Monotone g) (hrq : r < q) (hqR : q ≤ R)
    (hgq : g r < g q) (hgR : n * g q < g R) {Γ : Partition n}
    (hΓ : IsCentroidPartition k g (centroidDist n k r r q R hr hr hq hR) Γ) (i j : Fin n) :
    SameCluster Γ i j ↔ block k i = block k j := by
  classical
  obtain ⟨T, hT, hmin, c, hc, hcΓ⟩ := hΓ
  set d := centroidDist n k r r q R hr hr hq hR with hd
  have hrq' : (r : ℝ) < q := NNReal.coe_lt_coe.2 hrq
  have hgq' : (g r : ℝ) < g q := NNReal.coe_lt_coe.2 hgq
  have hgR' : (n : ℝ) * g q < g R := by exact_mod_cast hgR
  have hg0 : (g 0 : ℝ) ≤ g r := NNReal.coe_le_coe.2 (hmono zero_le)
  have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
  -- the point of `Y`, the far points, and the first point of `X`
  let T₀ : Finset (Fin n) := Finset.univ.filter fun i => i.val < k
  have hT₀mem : ∀ i, i ∈ T₀ ↔ i.val < k := fun i => by simp [T₀]
  have hT₀ : T₀.card = k := by rw [Fin.card_filter_val_lt]; omega
  have hle : (centroidCost g d T : ℝ) ≤ k * g 0 + (n - k) * g r := by
    refine (NNReal.coe_le_coe.2 (hmin T₀ hT₀)).trans ?_
    have h := centroidCost_le hmono (d := d) (T := T₀) (U := ∅) (x := r) (y := 0)
      (Finset.disjoint_empty_right _) (by simp) fun i hi _ =>
        distTo_le (j := ⟨k - 1, by omega⟩) ((hT₀mem _).2 (by simp only; omega))
          (centroidDist_le_of_block_eq le_rfl (by
            rw [hT₀mem] at hi
            simp only [block]; split_ifs <;> omega))
    simpa [hT₀] using h
  have hcost : centroidCost g d T < g R := by
    have h1 : (k : ℝ) * g 0 ≤ k * g r := mul_le_mul_of_nonneg_left hg0 (Nat.cast_nonneg k)
    have h2 : (n : ℝ) * g r ≤ n * g q := mul_le_mul_of_nonneg_left hgq'.le (Nat.cast_nonneg n)
    exact NNReal.coe_lt_coe.1 (by linarith)
  have hfar : ∀ i, 2 ≤ block k i → i ∈ T := fun z hz =>
    mem_of_centroidCost_lt hmono hTne hcost fun t ht => centroidDist_far ht hz
  have hY : ∀ i, block k i = 1 → i ∈ T := by
    intro y hy
    by_contra hyT
    have h := le_centroidCost hmono (d := d) (T := T) (U := {y}) hTne
      (Finset.disjoint_singleton_right.2 hyT) (x := r) (y := q)
      (fun i hi t ht => by
        rw [Finset.mem_singleton.1 hi]
        exact le_centroidDist_of_block_ne hqR fun e =>
          hyT (eq_of_block_eq (by omega) e ▸ ht))
      fun i hi _ t ht => le_centroidDist le_rfl hrq.le hqR fun e => hi (e ▸ ht)
    rw [hT, Finset.card_singleton, Nat.cast_one] at h
    linarith
  have hsurj : ∀ m < k, ∃ t ∈ T, block k t = m := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · -- without a centroid in `X`, there would be only `k - 1`
      by_contra! H
      have hsub : T ⊆ Finset.univ.filter fun i : Fin n => i.val < k - 1 := fun t ht => by
        have := H t ht
        simp only [block] at this
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs at this <;> omega
      have := Finset.card_le_card hsub
      rw [Fin.card_filter_val_lt] at this
      omega
    · have hb : block k (⟨m - 1, by omega⟩ : Fin n) = m := by
        simp only [block]; split_ifs <;> omega
      refine ⟨_, ?_, hb⟩
      rcases Nat.lt_or_ge m 2 with h | h
      exacts [hY _ (by omega), hfar _ (by omega)]
  have hinj : Set.InjOn (block k) (T : Set (Fin n)) := by
    refine Finset.injOn_of_surjOn_of_card_le (t := Finset.range k) (block k) ?_ ?_ (by simp [hT])
    · intro i _
      simp only [Finset.coe_range, Set.mem_Iio, block]
      split_ifs <;> omega
    · intro m hm
      obtain ⟨t, ht, hm⟩ := hsurj m (by simpa using hm)
      exact ⟨t, ht, hm⟩
  -- each point is assigned to the centroid of its block
  have hcb : ∀ i, block k (c i) = block k i := by
    intro i
    by_contra hne'
    have hbk : block k i < k := by simp only [block]; split_ifs <;> omega
    obtain ⟨t, ht, hti⟩ := hsurj _ hbk
    have h1 : d.dist i (c i) ≤ r :=
      ((hc i).2 t ht).trans (centroidDist_le_of_block_eq le_rfl hti.symm)
    have h2 : (q : ℝ) ≤ d.dist i (c i) := le_centroidDist_of_block_ne hqR (Ne.symm hne')
    linarith
  rw [hcΓ]
  constructor
  · intro h
    rw [← hcb i, ← hcb j, h]
  · intro h
    exact hinj (hc i).1 (hc j).1 (by rw [hcb, hcb, h])

/-- **Proof of Theorem 4.1** (`clm:second`). For the second distance function, the optimal choice of
centroids is one point from each half of `X`, and each far point. -/
theorem centroids_second (hk : 2 ≤ k) (hn : k + 3 ≤ n) (hmono : Monotone g) (hρr : ρ < r) (hrq : r < q)
    (hqR : q ≤ R) (hg : g ρ + g q < 2 * g r) (hgR : n * g q < g R) {T : Finset (Fin n)}
    (hT : T.card = k)
    (hmin : ∀ T' : Finset (Fin n), T'.card = k →
      centroidCost g (centroidDist n k ρ r q R hρ hr hq hR) T ≤
        centroidCost g (centroidDist n k ρ r q R hρ hr hq hR) T') :
    ∃ a b, (block k a = 0 ∧ InFirstHalf k a) ∧ (block k b = 0 ∧ ¬ InFirstHalf k b) ∧
      ∀ i, i ∈ T ↔ 2 ≤ block k i ∨ i = a ∨ i = b := by
  classical
  set d := centroidDist n k ρ r q R hρ hr hq hR with hd
  have hrq' : (r : ℝ) < q := NNReal.coe_lt_coe.2 hrq
  have hg' : (g ρ : ℝ) + g q < 2 * g r := by exact_mod_cast hg
  have hgR' : (n : ℝ) * g q < g R := by exact_mod_cast hgR
  have hgρ : (g ρ : ℝ) ≤ g q := NNReal.coe_le_coe.2 (hmono (hρr.trans hrq).le)
  have hg0 : (g 0 : ℝ) ≤ g q := NNReal.coe_le_coe.2 (hmono zero_le)
  have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
  have hkn : (k : ℝ) + 3 ≤ n := by exact_mod_cast hn
  let y : Fin n := ⟨0, by omega⟩
  let z : Fin n := ⟨n - 1, by omega⟩
  -- the far points, the first point of `X` and the last one
  let T₁ : Finset (Fin n) := insert z ((Finset.univ.filter fun i => i.val < k).erase y)
  have hT₁mem : ∀ i, i ∈ T₁ ↔ i.val = n - 1 ∨ (i.val ≠ 0 ∧ i.val < k) := fun i => by
    simp [T₁, y, z, Fin.ext_iff]
  have hT₁ : T₁.card = k := by
    rw [Finset.card_insert_of_notMem (by simp [z]; omega),
      Finset.card_erase_of_mem (by simp [y]; omega), Fin.card_filter_val_lt]
    omega
  have hle : (centroidCost g d T : ℝ) ≤ k * g 0 + g q + (n - k - 1) * g ρ := by
    refine (NNReal.coe_le_coe.2 (hmin T₁ hT₁)).trans ?_
    have hkT : (⟨k - 1, by omega⟩ : Fin n) ∈ T₁ := (hT₁mem _).2 (Or.inr (by simp only; omega))
    have hzT : z ∈ T₁ := (hT₁mem _).2 (Or.inl rfl)
    have h := centroidCost_le hmono (d := d) (T := T₁) (U := {y}) (x := ρ) (y := q)
      (Finset.disjoint_singleton_right.2 fun h => by
        rcases (hT₁mem _).1 h with h | h <;> simp only [y] at h <;> omega)
      (fun i hi => by
        rw [Finset.mem_singleton.1 hi]
        refine distTo_le hkT (centroidDist_XY ?_ ?_).le <;>
          · simp only [block, y]; split_ifs <;> omega)
      fun i hi hiy => by
        rw [hT₁mem] at hi
        simp only [Finset.mem_singleton, Fin.ext_iff, y] at hiy
        have hi0 : block k i = 0 := by simp only [block]; split_ifs <;> omega
        by_cases hhalf : InFirstHalf k i
        · refine distTo_le hkT (centroidDist_half_le hi0 ?_ (iff_of_true hhalf ?_))
          · simp only [block]; split_ifs <;> omega
          · simp only [InFirstHalf]; omega
        · refine distTo_le hzT (centroidDist_half_le hi0 ?_ (iff_of_false hhalf ?_))
          · simp only [block, z]; split_ifs <;> omega
          · simp only [InFirstHalf, z]; omega
    rw [hT₁, Finset.card_singleton, Nat.cast_one, one_mul] at h
    exact h
  -- a half of `X` without a centroid has two points at a distance at least `r` from `T`
  have hhalf : ∀ u v : Fin n, u ≠ v → block k u = 0 → block k v = 0 →
      (∀ t ∈ T, block k t = 0 → ¬ (InFirstHalf k u ↔ InFirstHalf k t)) →
      (∀ t ∈ T, block k t = 0 → ¬ (InFirstHalf k v ↔ InFirstHalf k t)) → False := by
    intro u v huv hu hv hut hvt
    have hdist : ∀ i, block k i = 0 →
        (∀ t ∈ T, block k t = 0 → ¬ (InFirstHalf k i ↔ InFirstHalf k t)) →
        ∀ t ∈ T, (r : ℝ) ≤ d.dist i t := fun i hi0 hi t ht => by
      by_cases ht0 : block k t = 0
      · rw [hd, centroidDist_halves hi0 ht0 (hi t ht ht0)]
      · exact hrq'.le.trans (le_centroidDist_of_block_ne hqR fun e => ht0 (e ▸ hi0))
    have h := le_centroidCost hmono (d := d) (T := T) (U := {u, v}) hTne
      (by
        rw [Finset.disjoint_right]
        intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact fun h => hut _ h hu Iff.rfl
        · rw [Finset.mem_singleton.1 hi]
          exact fun h => hvt _ h hv Iff.rfl) (x := ρ) (y := r)
      (fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hdist _ hu hut
        · rw [Finset.mem_singleton.1 hi]
          exact hdist _ hv hvt)
      fun i hi _ t ht => le_centroidDist hρr.le hrq.le hqR fun e => hi (e ▸ ht)
    rw [hT, Finset.card_pair huv, Nat.cast_ofNat] at h
    linarith
  obtain ⟨a, haT, ha⟩ : ∃ a ∈ T, block k a = 0 ∧ InFirstHalf k a := by
    by_contra! H
    refine hhalf ⟨k - 1, by omega⟩ ⟨k, by omega⟩ (by simp only [ne_eq, Fin.mk.injEq]; omega)
      (by simp only [block]; split_ifs <;> omega) (by simp only [block]; split_ifs <;> omega) ?_ ?_ <;>
    exact fun t ht ht0 h => H t ht ht0 (h.1 (by simp only [InFirstHalf]; omega))
  obtain ⟨b, hbT, hb⟩ : ∃ b ∈ T, block k b = 0 ∧ ¬ InFirstHalf k b := by
    by_contra! H
    refine hhalf ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ (by simp only [ne_eq, Fin.mk.injEq]; omega)
      (by simp only [block]; split_ifs <;> omega) (by simp only [block]; split_ifs <;> omega) ?_ ?_ <;>
    exact fun t ht ht0 h => absurd (h.2 (H t ht ht0)) (by simp only [InFirstHalf]; omega)
  have hcost : centroidCost g d T < g R := by
    have h1 : (k : ℝ) * g 0 ≤ k * g q := mul_le_mul_of_nonneg_left hg0 (Nat.cast_nonneg k)
    have h2 : ((n : ℝ) - k - 1) * g ρ ≤ (n - k - 1) * g q :=
      mul_le_mul_of_nonneg_left hgρ (by linarith)
    exact NNReal.coe_lt_coe.1 (by linarith)
  have hfar : ∀ i, 2 ≤ block k i → i ∈ T := fun z hz =>
    mem_of_centroidCost_lt hmono hTne hcost fun t ht => centroidDist_far ht hz
  -- these are `k` points, so `T` has no other
  have hab : a ≠ b := fun e => hb.2 (e ▸ ha.2)
  have hF : (Finset.univ.filter fun i : Fin n => 2 ≤ block k i).card = k - 2 := by
    have h1 : ∀ i : Fin n, 2 ≤ block k i ↔ i ≠ y ∧ i.val < k - 1 := fun i => by
      simp only [block, ne_eq, Fin.ext_iff, y]; split_ifs <;> omega
    have h : (Finset.univ.filter fun i : Fin n => 2 ≤ block k i) =
        (Finset.univ.filter fun i : Fin n => i.val < k - 1).erase y := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, h1]
    rw [h, Finset.card_erase_of_mem (by simp [y]; omega), Fin.card_filter_val_lt]
    omega
  have hT' : insert a (insert b (Finset.univ.filter fun i : Fin n => 2 ≤ block k i)) = T := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with rfl | rfl | hi
      exacts [haT, hbT, hfar i hi]
    · rw [Finset.card_insert_of_notMem (by simp [hab, ha.1]), Finset.card_insert_of_notMem (by simp [hb.1]),
        hF, hT]
      omega
  refine ⟨a, b, ha, hb, fun i => ?_⟩
  rw [← hT']
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- For the second distance function, the clusters are not the blocks: the centroids of the two halves of
`X` are in different clusters. -/
theorem not_sameCluster_second (hk : 2 ≤ k) (hn : k + 3 ≤ n) (hmono : Monotone g) (hρr : ρ < r)
    (hrq : r < q) (hqR : q ≤ R) (hg : g ρ + g q < 2 * g r) (hgR : n * g q < g R) {Γ : Partition n}
    (hΓ : IsCentroidPartition k g (centroidDist n k ρ r q R hρ hr hq hR) Γ) :
    ¬ ∀ i j, SameCluster Γ i j ↔ block k i = block k j := by
  intro hblocks
  obtain ⟨T, hT, hmin, c, hc, hcΓ⟩ := hΓ
  obtain ⟨a, b, ha, hb, hmem⟩ := centroids_second hk hn hmono hρr hrq hqR hg hgR hT hmin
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
  obtain ⟨ρ, r, q, R, hρ, hρr, hrq, hqR, hgq, hconst, hgR⟩ := exists_constants hg hmono hunb n
  have hr : 0 < r := hρ.trans hρr
  have hq : 0 < q := hr.trans hrq
  have hR : 0 < R := hq.trans_le hqR
  have hm : (centroidDist n k r r q R hr hr hq hR).IsMetric := centroidDist_isMetric le_rfl hrq.le hqR
  have hm' : (centroidDist n k ρ r q R hρ hr hq hR).IsMetric :=
    centroidDist_isMetric hρr.le hrq.le hqR
  have h1 := sameCluster_first hk hn hmono hrq hqR hgq hgR (hf _ hm)
  have h2 := hcons _ hm _ hm' (isTransformation_centroidDist hρr.le h1)
  exact not_sameCluster_second hk hn hmono hρr hrq hqR hconst hgR (hf _ hm') (h2 ▸ h1)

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
