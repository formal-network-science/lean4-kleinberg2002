module

public import Kleinberg2002.Basic.Algebra.BigOperators.IteMem
public import Kleinberg2002.CentroidBased.Construction

/-! # Theorem 4.1: centroid-based clustering is not consistent

The proof follows the paper's sketch, which describes `k = 2`. For the first distance function, an
optimal set of `k` centroids has one point in `X`, one in `Y` and each far point, so the clusters are the
blocks. The second distance function is a transformation of the first for these clusters. For it, an
optimal set of `k` centroids has one point in each half of `X` and each far point, so the clusters are not
the blocks. The far points extend the argument to `k > 2`, and the bound is `n ≥ k + 6`. -/

@[expose] public section

namespace Kleinberg2002

open scoped NNReal

variable {n : ℕ}

/-- The `(k, g)`-centroid clustering functions of a class `𝒟` of distance functions. -/
def IsCentroidClusteringOn (𝒟 : Set (DistanceFunction n)) (k : ℕ) (g : ℝ≥0 → ℝ≥0)
    (f : ClusteringFunction n) : Prop :=
  ∀ d ∈ 𝒟, IsCentroidPartition k g d (f d)

theorem sum_ite_mem_fin (T : Finset (Fin n)) (a b : ℝ) :
    ∑ i, (if i ∈ T then a else b) = T.card * a + (n - T.card) * b := by
  rw [Finset.sum_ite_mem_const, Fintype.card_fin]

/-- The objective function, as a real number. -/
theorem coe_centroidCost (g : ℝ≥0 → ℝ≥0) (d : DistanceFunction n) (T : Finset (Fin n)) :
    (centroidCost g d T : ℝ) = ∑ i, (g (d.distTo i T) : ℝ) := by
  simp [centroidCost]

/-- A set of `k` points with a point in each of the `k` blocks has exactly one in each. -/
theorem injOn_block_of_surj {k : ℕ} (hk : 2 ≤ k) {T : Finset (Fin n)} (hT : T.card = k)
    (h : ∀ m < k, ∃ t ∈ T, block k t = m) : Set.InjOn (block k) (T : Set (Fin n)) := by
  refine Finset.injOn_of_surjOn_of_card_le (t := Finset.range k) (block k) ?_ ?_ (by simp [hT])
  · intro i _
    simp only [Finset.coe_range, Set.mem_Iio, block]
    split_ifs <;> omega
  · intro m hm
    obtain ⟨t, ht, hm⟩ := h m (by simpa using hm)
    exact ⟨t, ht, hm⟩

section Proof

variable {k : ℕ} {g : ℝ≥0 → ℝ≥0} {r ε q R : ℝ≥0} {hr : 0 < r} {hε : 0 < ε} {hq : 0 < q} {hR : 0 < R}

/-- **Proof of Theorem 4.1** (`clm:first`). For the first distance function, the optimal choice of centroids
is one point from `X`, one from `Y` and each far point, and the clusters are the blocks. -/
theorem sameCluster_first (hk : 2 ≤ k) (hn : k + 6 ≤ n) (hmono : Monotone g) (hεr : ε < r)
    (hrq : r < q) (hqR : q ≤ R) (hgε : g ε < g r) (hgR : (n : ℝ) * g r < g R) {Γ : Partition n}
    (hΓ : IsCentroidPartition k g (centroidDist n k r r ε q R hr hr hε hq hR) Γ) (i j : Fin n) :
    SameCluster Γ i j ↔ block k i = block k j := by
  classical
  obtain ⟨T, hT, hmin, c, hc, hcΓ⟩ := hΓ
  set d := centroidDist n k r r ε q R hr hr hε hq hR with hd
  have hrq' : (r : ℝ) < q := NNReal.coe_lt_coe.2 hrq
  have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
  have hG : ∀ {x y : ℝ≥0}, x ≤ y → (g x : ℝ) ≤ g y := fun h => NNReal.coe_le_coe.2 (hmono h)
  -- one point `k` of `X`, one point `k - 2` of `Y`, and the far points
  let T₀ : Finset (Fin n) := Finset.univ.filter fun i => i.val ≤ k - 2 ∨ i.val = k
  have hT₀mem : ∀ i, i ∈ T₀ ↔ i.val ≤ k - 2 ∨ i.val = k := fun i => by simp [T₀]
  have hT₀ : T₀.card = k := by
    have h := Finset.card_image_of_injective (Finset.univ : Finset (Fin k))
      (f := fun m : Fin k => (⟨if m.val ≤ k - 2 then m.val else k, by split_ifs <;> omega⟩ : Fin n))
      (fun a b hab => by
        simp only [Fin.mk.injEq] at hab
        apply Fin.ext
        split_ifs at hab <;> omega)
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [← h]
    congr 1
    ext i
    simp only [hT₀mem, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (hi | hi)
      · exact ⟨⟨i.val, by omega⟩, Fin.ext (by simp [hi])⟩
      · exact ⟨⟨k - 1, by omega⟩, Fin.ext (by simp only; split_ifs <;> omega)⟩
    · rintro ⟨m, rfl⟩
      simp only
      split_ifs with h
      exacts [Or.inl h, Or.inr rfl]
  -- the bound that the cost of `T₀` does not reach
  have hbound : (centroidCost g d T₀ : ℝ) < k * g 0 + (n - k) * g r := by
    have hle : ∀ i, d.distTo i T₀ ≤ r := fun i => by
      rcases lt_or_ge i.val (k - 1) with hi | hi
      · rw [distTo_of_mem ((hT₀mem i).2 (Or.inl (by omega)))]; exact zero_le
      · rcases lt_or_ge i.val k with hi' | hi'
        · refine distTo_le (j := ⟨k - 2, by omega⟩) ((hT₀mem _).2 (Or.inl le_rfl)) ?_
          refine centroidDist_le_of_block_eq le_rfl hεr.le ?_
          simp only [block]; split_ifs <;> omega
        · refine distTo_le (j := ⟨k, by omega⟩) ((hT₀mem _).2 (Or.inr rfl)) ?_
          refine centroidDist_le_of_block_eq le_rfl hεr.le ?_
          simp only [block]; split_ifs <;> omega
    rw [coe_centroidCost, ← hT₀, ← sum_ite_mem_fin T₀ (g 0) (g r)]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    · split_ifs with h
      · rw [distTo_of_mem h]
      · exact hG (hle i)
    · have h : (⟨k - 1, by omega⟩ : Fin n) ∉ T₀ := fun h => by
        rcases (hT₀mem _).1 h with h | h <;> simp only at h <;> omega
      rw [ite_eq_right h]
      refine lt_of_le_of_lt (hG (distTo_le (x := ε) (j := ⟨k - 2, by omega⟩)
        ((hT₀mem _).2 (Or.inl le_rfl)) (centroidDist_Y ?_ ?_ ?_).le)) (NNReal.coe_lt_coe.2 hgε)
      · simp only [ne_eq, Fin.mk.injEq]; omega
      · simp only [block]; split_ifs <;> omega
      · simp only [block]; split_ifs <;> omega
  have hlt : (centroidCost g d T : ℝ) < k * g 0 + (n - k) * g r :=
    (NNReal.coe_le_coe.2 (hmin T₀ hT₀)).trans_lt hbound
  -- a far point is a centroid
  have hfar : ∀ i, 2 ≤ block k i → i ∈ T := by
    intro z hz
    by_contra hzT
    have h1 : R ≤ d.distTo z T := le_distTo hTne fun t ht =>
      (centroidDist_far (fun e : z = t => hzT (e ▸ ht)) hz).ge
    have h2 : (g R : ℝ) ≤ centroidCost g d T := by
      rw [coe_centroidCost]
      exact (hG h1).trans (Finset.single_le_sum (f := fun i => (g (d.distTo i T) : ℝ))
        (fun i _ => (g _).coe_nonneg) (Finset.mem_univ z))
    have h3 : (g 0 : ℝ) ≤ g r := hG zero_le
    have h4 : (k : ℝ) * g 0 ≤ k * g r := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg k)
    linarith
  -- if every other point is at a distance at least `r` from `T`, the cost of `T` reaches the bound
  have hcontra : (∀ i ∉ T, ∀ t ∈ T, (r : ℝ) ≤ d.dist i t) → False := by
    intro h
    refine absurd hlt (not_lt.2 ?_)
    rw [coe_centroidCost, ← hT, ← sum_ite_mem_fin T (g 0) (g r)]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hi
    · rw [distTo_of_mem hi]
    · exact hG (le_distTo hTne (h i hi))
  have hne : ∀ i t, block k i ≠ block k t → (r : ℝ) ≤ d.dist i t := fun i t h =>
    hrq'.le.trans (le_centroidDist_of_block_ne hqR h)
  have hblock : ∀ i : Fin n, block k i = 0 ∨ block k i = 1 ∨ 2 ≤ block k i := fun i => by omega
  have hsurj : ∀ m < k, ∃ t ∈ T, block k t = m := by
    intro m hm
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · by_contra! H
      interval_cases m
      · -- no centroid in `X`: then `T` consists of `Y` and the far points
        have hsub : T = Finset.univ.filter fun i : Fin n => i.val < k := by
          refine Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_
          · have := H t ht
            simp only [block] at this
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs at this <;> omega
          · rw [hT, Fin.card_filter_val_lt]
            exact min_le_right _ _
        refine hcontra fun i hi t ht => hne i t fun e => H t ht (e ▸ ?_)
        rw [hsub, Finset.mem_filter] at hi
        simp only [block]
        split_ifs <;> simp_all
        omega
      · -- no centroid in `Y`
        refine hcontra fun i hi t ht => ?_
        rcases hblock i with h0 | h1 | h2
        · by_cases e : block k t = 0
          · have hit : i ≠ t := fun e => hi (e ▸ ht)
            rw [hd]
            simp [centroidDist, hit, h0, e]
          · exact hne i t fun e' => e (e' ▸ h0)
        · exact hne i t fun e => H t ht (e ▸ h1)
        · exact absurd (hfar i h2) hi
    · refine ⟨⟨m - 2, by omega⟩, hfar _ ?_, ?_⟩ <;>
      · simp only [block]; split_ifs <;> omega
  have hinj := injOn_block_of_surj hk hT hsurj
  -- each point is assigned to the centroid of its block
  have hcb : ∀ i, block k (c i) = block k i := by
    intro i
    by_contra hne'
    have hbk : block k i < k := by simp only [block]; split_ifs <;> omega
    obtain ⟨t, ht, hti⟩ := hsurj _ hbk
    have h1 : d.dist i (c i) ≤ r :=
      ((hc i).2 t ht).trans (centroidDist_le_of_block_eq le_rfl hεr.le hti.symm)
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
theorem centroids_second (hk : 2 ≤ k) (hn : k + 6 ≤ n) (hmono : Monotone g) (hrq : r < q)
    (hqR : q ≤ R) (hgR : (n : ℝ) * g r < g R)
    (hg : 2 * (g q : ℝ) + (n - 2) * g ε < 3 * g r + (n - 3) * g 0) {T : Finset (Fin n)}
    (hT : T.card = k)
    (hmin : ∀ T' : Finset (Fin n), T'.card = k →
      centroidCost g (centroidDist n k ε r ε q R hε hr hε hq hR) T ≤
        centroidCost g (centroidDist n k ε r ε q R hε hr hε hq hR) T') :
    ∃ a b, (block k a = 0 ∧ InFirstHalf k a) ∧ (block k b = 0 ∧ ¬ InFirstHalf k b) ∧
      ∀ i, i ∈ T ↔ 2 ≤ block k i ∨ i = a ∨ i = b := by
  classical
  set d := centroidDist n k ε r ε q R hε hr hε hq hR with hd
  have hrq' : (r : ℝ) < q := NNReal.coe_lt_coe.2 hrq
  have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
  have hG : ∀ {x y : ℝ≥0}, x ≤ y → (g x : ℝ) ≤ g y := fun h => NNReal.coe_le_coe.2 (hmono h)
  -- one centroid in each half of `X`, and the far points
  let T₁ : Finset (Fin n) := Finset.univ.filter fun i => i.val < k - 2 ∨ i.val = k ∨ i.val = n - 1
  have hT₁mem : ∀ i, i ∈ T₁ ↔ i.val < k - 2 ∨ i.val = k ∨ i.val = n - 1 := fun i => by simp [T₁]
  have hT₁ : T₁.card = k := by
    have h := Finset.card_image_of_injective (Finset.univ : Finset (Fin k))
      (f := fun m : Fin k => (⟨if m.val < k - 2 then m.val else if m.val = k - 2 then k else n - 1,
        by split_ifs <;> omega⟩ : Fin n))
      (fun a b hab => by
        simp only [Fin.mk.injEq] at hab
        apply Fin.ext
        split_ifs at hab <;> omega)
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [← h]
    congr 1
    ext i
    simp only [hT₁mem, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (hi | hi | hi)
      · exact ⟨⟨i.val, by omega⟩, Fin.ext (by simp [hi])⟩
      · exact ⟨⟨k - 2, by omega⟩, Fin.ext (by simp [hi])⟩
      · exact ⟨⟨k - 1, by omega⟩, Fin.ext (by simp only; split_ifs <;> omega)⟩
    · rintro ⟨m, rfl⟩
      simp only
      split_ifs with h h'
      exacts [Or.inl h, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  have hupper : (centroidCost g d T₁ : ℝ) ≤ 2 * g q + (n - 2) * g ε := by
    have hY : ({⟨k - 2, by omega⟩, ⟨k - 1, by omega⟩} : Finset (Fin n)).card = 2 :=
      Finset.card_pair (by simp only [ne_eq, Fin.mk.injEq]; omega)
    have h := sum_ite_mem_fin ({⟨k - 2, by omega⟩, ⟨k - 1, by omega⟩} : Finset (Fin n)) (g q : ℝ) (g ε)
    rw [hY, Nat.cast_ofNat] at h
    rw [← h, coe_centroidCost]
    have hkT : (⟨k, by omega⟩ : Fin n) ∈ T₁ := (hT₁mem _).2 (Or.inr (Or.inl rfl))
    have hnT : (⟨n - 1, by omega⟩ : Fin n) ∈ T₁ := (hT₁mem _).2 (Or.inr (Or.inr rfl))
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hi
    · refine hG (distTo_le hkT (centroidDist_XY ?_ ?_).le)
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi
        simp only [block]; split_ifs <;> omega
      · simp only [block]; split_ifs <;> omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hi
      rcases lt_or_ge i.val (k - 2) with hi' | hi'
      · rw [distTo_of_mem ((hT₁mem i).2 (Or.inl hi'))]
        exact hG zero_le
      · have hi0 : block k i = 0 := by simp only [block]; split_ifs <;> omega
        by_cases hhalf : InFirstHalf k i
        · refine hG (distTo_le hkT (centroidDist_half_le hi0 ?_ (iff_of_true hhalf ?_)))
          · simp only [block]; split_ifs <;> omega
          · simp only [InFirstHalf]; omega
        · refine hG (distTo_le hnT (centroidDist_half_le hi0 ?_ (iff_of_false hhalf ?_)))
          · simp only [block]; split_ifs <;> omega
          · simp only [InFirstHalf]; omega
  have hle : (centroidCost g d T : ℝ) ≤ centroidCost g d T₁ := NNReal.coe_le_coe.2 (hmin T₁ hT₁)
  -- a half of `X` without a centroid has three points at a distance at least `r` from `T`
  have hhalf : ∀ S : Finset (Fin n), S.card = 3 → (∀ i ∈ S, block k i = 0 ∧
      ∀ t ∈ T, block k t = 0 → ¬ (InFirstHalf k i ↔ InFirstHalf k t)) → False := by
    intro S hS hST
    have hlower : 3 * (g r : ℝ) + (n - 3) * g 0 ≤ centroidCost g d T := by
      have h := sum_ite_mem_fin S (g r : ℝ) (g 0)
      rw [hS, Nat.cast_ofNat] at h
      rw [← h, coe_centroidCost]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with hi
      · obtain ⟨hi0, hihalf⟩ := hST i hi
        refine hG (le_distTo hTne fun t ht => ?_)
        by_cases ht0 : block k t = 0
        · rw [hd, centroidDist_halves hi0 ht0 (hihalf t ht ht0)]
        · exact hrq'.le.trans (le_centroidDist_of_block_ne hqR fun e => ht0 (e ▸ hi0))
      · exact hG zero_le
    linarith
  obtain ⟨a, haT, ha⟩ : ∃ a ∈ T, block k a = 0 ∧ InFirstHalf k a := by
    by_contra! H
    refine hhalf {⟨k, by omega⟩, ⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩} ?_ ?_
    · rw [Finset.card_eq_three]
      exact ⟨_, _, _, by simp only [ne_eq, Fin.mk.injEq]; omega,
        by simp only [ne_eq, Fin.mk.injEq]; omega, by simp only [ne_eq, Fin.mk.injEq]; omega, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, ?_⟩ <;>
        exact ⟨by simp only [block]; split_ifs <;> omega,
          fun t ht ht0 h => H t ht ht0 (h.1 (by simp only [InFirstHalf]; omega))⟩
  obtain ⟨b, hbT, hb⟩ : ∃ b ∈ T, block k b = 0 ∧ ¬ InFirstHalf k b := by
    by_contra! H
    refine hhalf {⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 3, by omega⟩} ?_ ?_
    · rw [Finset.card_eq_three]
      exact ⟨_, _, _, by simp only [ne_eq, Fin.mk.injEq]; omega,
        by simp only [ne_eq, Fin.mk.injEq]; omega, by simp only [ne_eq, Fin.mk.injEq]; omega, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, ?_⟩ <;>
        exact ⟨by simp only [block]; split_ifs <;> omega,
          fun t ht ht0 h => absurd (h.2 (H t ht ht0)) (by simp only [InFirstHalf]; omega)⟩
  have hfar : ∀ i, 2 ≤ block k i → i ∈ T := by
    intro z hz
    by_contra hzT
    have h1 : R ≤ d.distTo z T := le_distTo hTne fun t ht =>
      (centroidDist_far (fun e : z = t => hzT (e ▸ ht)) hz).ge
    have h2 : (g R : ℝ) ≤ centroidCost g d T := by
      rw [coe_centroidCost]
      exact (hG h1).trans (Finset.single_le_sum (f := fun i => (g (d.distTo i T) : ℝ))
        (fun i _ => (g _).coe_nonneg) (Finset.mem_univ z))
    have h3 : ((n : ℝ) - 3) * g 0 ≤ (n - 3) * g r := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
      exact mul_le_mul_of_nonneg_left (hG zero_le) (by linarith)
    linarith
  -- these are `k` points, so `T` has no other
  have hab : a ≠ b := fun e => hb.2 (e ▸ ha.2)
  have hF : ∀ i : Fin n, 2 ≤ block k i ↔ i.val < k - 2 := fun i => by
    simp only [block]; split_ifs <;> omega
  have hT' : insert a (insert b (Finset.univ.filter fun i : Fin n => i.val < k - 2)) = T := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with rfl | rfl | hi
      exacts [haT, hbT, hfar i ((hF i).2 hi)]
    · have hb' : b ∉ Finset.univ.filter fun i : Fin n => i.val < k - 2 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hF]; omega
      have ha' : a ∉ insert b (Finset.univ.filter fun i : Fin n => i.val < k - 2) := by
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, ← hF, hab,
          false_or]
        omega
      rw [Finset.card_insert_of_notMem ha', Finset.card_insert_of_notMem hb', Fin.card_filter_val_lt,
        hT]
      omega
  refine ⟨a, b, ha, hb, fun i => ?_⟩
  rw [← hT', hF]
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- For the second distance function, the clusters are not the blocks: the centroids of the two halves of
`X` are in different clusters. -/
theorem not_sameCluster_second (hk : 2 ≤ k) (hn : k + 6 ≤ n) (hmono : Monotone g) (hrq : r < q)
    (hqR : q ≤ R) (hgR : (n : ℝ) * g r < g R)
    (hg : 2 * (g q : ℝ) + (n - 2) * g ε < 3 * g r + (n - 3) * g 0) {Γ : Partition n}
    (hΓ : IsCentroidPartition k g (centroidDist n k ε r ε q R hε hr hε hq hR) Γ) :
    ¬ ∀ i j, SameCluster Γ i j ↔ block k i = block k j := by
  intro hblocks
  obtain ⟨T, hT, hmin, c, hc, hcΓ⟩ := hΓ
  obtain ⟨a, b, ha, hb, hmem⟩ := centroids_second hk hn hmono hrq hqR hgR hg hT hmin
  have hab : c a = c b := (hcΓ a b).1 ((hblocks a b).2 (ha.1.trans hb.1.symm))
  rw [centroid_eq_self hc ((hmem a).2 (Or.inr (Or.inl rfl))),
    centroid_eq_self hc ((hmem b).2 (Or.inr (Or.inr rfl)))] at hab
  exact hb.2 (hab ▸ ha.2)

end Proof

/-- **Theorem 4.1 for metrics** (`rem:metric-4.1`), with the bound `n ≥ k + 6`. -/
theorem theorem4_1_metric {k : ℕ} (hk : 2 ≤ k) (hn : k + 6 ≤ n) {g : ℝ≥0 → ℝ≥0} (hg : Continuous g)
    (hmono : Monotone g) (hunb : ¬ BddAbove (Set.range g)) (f : ClusteringFunction n)
    (hf : IsCentroidClusteringOn {d | d.IsMetric} k g f) : ¬ ConsistentOn {d | d.IsMetric} f := by
  intro hcons
  obtain ⟨r, ε, q, R, hε, hεr, hrq, hqR, hgε, hgR, hconst⟩ :=
    exists_constants hg hmono hunb (n := n) (by omega)
  have hr : 0 < r := hε.trans hεr
  have hq : 0 < q := hr.trans hrq
  have hR : 0 < R := hq.trans_le hqR
  have hm : (centroidDist n k r r ε q R hr hr hε hq hR).IsMetric :=
    centroidDist_isMetric le_rfl hrq.le hqR hεr.le
  have hm' : (centroidDist n k ε r ε q R hε hr hε hq hR).IsMetric :=
    centroidDist_isMetric hεr.le hrq.le hqR hεr.le
  have h1 := sameCluster_first hk hn hmono hεr hrq hqR hgε hgR (hf _ hm)
  have h2 := hcons _ hm _ hm' (isTransformation_centroidDist hεr.le h1)
  exact not_sameCluster_second hk hn hmono hrq hqR hgR hconst (hf _ hm') (h2 ▸ h1)

/-- **Theorem 4.1** (`thm:4.1`), with the bound `n ≥ k + 6`. -/
theorem not_consistent_of_isCentroidClustering {k : ℕ} (hk : 2 ≤ k) (hn : k + 6 ≤ n) {g : ℝ≥0 → ℝ≥0}
    (hg : Continuous g) (hmono : Monotone g) (hunb : ¬ BddAbove (Set.range g))
    (f : ClusteringFunction n) (hf : IsCentroidClustering k g f) : ¬ Consistent f := fun h =>
  theorem4_1_metric hk hn hg hmono hunb f (fun d _ => hf d) (h.on _)

/-- **Theorem 4.1** (`thm:4.1`). For every `k ≥ 2`, for `n` sufficiently large relative to `k`, and for
every continuous, nondecreasing and unbounded `g : ℝ⁺ → ℝ⁺`, no `(k, g)`-centroid clustering function
satisfies Consistency. -/
theorem theorem4_1 {k : ℕ} (hk : 2 ≤ k) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ g : ℝ≥0 → ℝ≥0, Continuous g → Monotone g → ¬ BddAbove (Set.range g) →
      ∀ f : ClusteringFunction n, IsCentroidClustering k g f → ¬ Consistent f :=
  ⟨k + 6, fun _ hn _ hg hmono hunb f hf =>
    not_consistent_of_isCentroidClustering hk hn hg hmono hunb f hf⟩

/-- **Section 4** (`rem:k-median`). The `k`-median function, with `g` the identity, does not satisfy
Consistency for `n ≥ k + 6`. -/
theorem kMedian_not_consistent {k : ℕ} (hk : 2 ≤ k) (hn : k + 6 ≤ n) (f : ClusteringFunction n)
    (hf : IsCentroidClustering k id f) : ¬ Consistent f :=
  not_consistent_of_isCentroidClustering hk hn continuous_id monotone_id
    (by simp) f hf

/-- **Section 4** (`rem:k-means`). The `k`-means function, with `g(d) = d²`, does not satisfy Consistency
for `n ≥ k + 6`. -/
theorem kMeans_not_consistent {k : ℕ} (hk : 2 ≤ k) (hn : k + 6 ≤ n) (f : ClusteringFunction n)
    (hf : IsCentroidClustering k (fun x => x ^ 2) f) : ¬ Consistent f := by
  refine not_consistent_of_isCentroidClustering hk hn (continuous_pow 2)
    (fun _ _ h => pow_le_pow_left₀ zero_le h 2) ?_ f hf
  rintro ⟨M, hM⟩
  have h1 : (M + 1) ^ 2 ≤ M := hM ⟨M + 1, rfl⟩
  have h2 : M + 1 ≤ (M + 1) ^ 2 := le_self_pow₀ le_add_self two_ne_zero
  exact absurd (h2.trans h1) (not_le.2 (lt_add_one M))

end Kleinberg2002
