module

public import Kleinberg2002.CentroidBased.Theorem41
public import Kleinberg2002.Impossibility.KCluster

/-! # How large `n` must be in Theorem 4.1

Theorem 4.1 holds for `n` sufficiently large relative to `k`. The bound is `n ≥ k + 3`, whatever `g` is.
For `k ≤ n ≤ k + 2`, at most two points are not centroids, and a choice of centroids of least cost amounts
to the choice of the `n - k` shortest edges. So single-linkage with the `k`-cluster stopping condition is
a `(k, g)`-centroid clustering function, and it is consistent by Theorem 2.2 (a). The paper does not state
this. -/

@[expose] public section

namespace Kleinberg2002

open scoped NNReal

variable {n : ℕ}

/-- The value of `g` at the distance between two points. -/
def edgeCost (g : ℝ≥0 → ℝ≥0) (d : DistanceFunction n) (i j : Fin n) : ℝ≥0 := g ⟨d.dist i j, d.nonneg i j⟩

theorem edgeCost_le {g : ℝ≥0 → ℝ≥0} (hmono : Monotone g) {d : DistanceFunction n} {i j i' j' : Fin n}
    (h : d.dist i j ≤ d.dist i' j') : edgeCost g d i j ≤ edgeCost g d i' j' :=
  hmono h

/-- When `c` assigns each point to a closest element of `T`, the cost of `T` is that of the edges from the
other points to their centroids. -/
theorem centroidCost_eq {g : ℝ≥0 → ℝ≥0} {d : DistanceFunction n} {T : Finset (Fin n)}
    {c : Fin n → Fin n} (hc : ∀ i, c i ∈ T ∧ ∀ j ∈ T, d.dist i (c i) ≤ d.dist i j) :
    centroidCost g d T = T.card * g 0 + ∑ i ∈ Tᶜ, edgeCost g d i (c i) := by
  have hdist : ∀ i, d.distTo i T = ⟨d.dist i (c i), d.nonneg i (c i)⟩ := fun i =>
    le_antisymm (distTo_le (hc i).1 le_rfl) (le_distTo ⟨_, (hc i).1⟩ (hc i).2)
  rw [centroidCost, ← Finset.sum_add_sum_compl T]
  congr 1
  · rw [Finset.sum_congr rfl fun i hi => by rw [distTo_of_mem hi], Finset.sum_const, nsmul_eq_mul]
  · exact Finset.sum_congr rfl fun i _ => by rw [hdist, edgeCost]

/-- The points of `U` are assigned to closest points outside `U`, and the edges to them have the least
cost among the edges that join `n - k` points to points outside them. Then `c` is a result of
`(k, g)`-centroid clustering. -/
theorem isCentroidPartition_of_leaves {k : ℕ} {g : ℝ≥0 → ℝ≥0} {d : DistanceFunction n}
    (hk : 1 ≤ k) (hkn : k ≤ n) {U : Finset (Fin n)} (hU : U.card = n - k) {c : Fin n → Fin n}
    (hc0 : ∀ i ∉ U, c i = i) (hcU : ∀ i ∈ U, c i ∉ U)
    (hclose : ∀ i ∈ U, ∀ j ∉ U, d.dist i (c i) ≤ d.dist i j)
    (hmin : ∀ U' : Finset (Fin n), U'.card = n - k → ∀ c' : Fin n → Fin n, (∀ i ∈ U', c' i ∉ U') →
      ∑ i ∈ U, edgeCost g d i (c i) ≤ ∑ i ∈ U', edgeCost g d i (c' i)) :
    IsCentroidPartition k g d (ofLabel c) := by
  have hcard : ∀ T : Finset (Fin n), T.card = k → Tᶜ.card = n - k := fun T hT => by
    rw [Finset.card_compl, Fintype.card_fin, hT]
  have hT : Uᶜ.card = k := by
    rw [Finset.card_compl, Fintype.card_fin, hU]; omega
  have hc : ∀ i, c i ∈ Uᶜ ∧ ∀ j ∈ Uᶜ, d.dist i (c i) ≤ d.dist i j := fun i => by
    simp only [Finset.mem_compl]
    by_cases hi : i ∈ U
    · exact ⟨hcU i hi, hclose i hi⟩
    · rw [hc0 i hi, d.dist_self]
      exact ⟨hi, fun j _ => d.nonneg i j⟩
  refine ⟨Uᶜ, hT, fun T' hT' => ?_, c, hc, fun i j => sameCluster_ofLabel⟩
  have hne : T'.Nonempty := Finset.card_pos.1 (by omega)
  choose c' hc' hcmin using fun i => T'.exists_min_image (d.dist i) hne
  rw [centroidCost_eq hc, centroidCost_eq fun i => ⟨hc' i, hcmin i⟩, hT, hT', compl_compl]
  exact add_le_add_right (hmin T'ᶜ (hcard T' hT') c' fun i _ => by simpa using hc' i) _

/-- The partition by the first `m` edges, when each of them joins points with the same value of `c`, and
each point `i` is in the cluster of `c i`. -/
theorem linkage_eq_ofLabel {d : DistanceFunction n} {m : ℕ} {c : Fin n → Fin n}
    (h1 : ∀ e ∈ (edgeList d).take m, c e.1 = c e.2) (h2 : ∀ i, SameCluster (linkage d m) i (c i)) :
    linkage d m = ofLabel c := by
  refine le_antisymm (components_le fun i j hij => sameCluster_ofLabel.2 ?_)
    (le_iff_sameCluster.2 fun i j hij => ?_)
  · rcases (graphOf_adj.1 hij).2 with h | h
    exacts [h1 _ h, (h1 _ h).symm]
  · exact (h2 i).trans ((sameCluster_ofLabel.1 hij) ▸ (h2 j).symm)

/-- For `k ≤ n ≤ k + 2` and `g` nondecreasing, single-linkage with the `k`-cluster stopping condition is a
`(k, g)`-centroid clustering function. -/
theorem isCentroidClustering_kClusterStop {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hn : n ≤ k + 2)
    {g : ℝ≥0 → ℝ≥0} (hmono : Monotone g) :
    IsCentroidClustering k g (singleLinkage (kClusterStop k) : ClusteringFunction n) := by
  classical
  intro d
  suffices h : ∃ (m : ℕ) (c : Fin n → Fin n), linkage d m = ofLabel c ∧ IsCentroidPartition k g d (ofLabel c) by
    obtain ⟨m, c, h1, h2⟩ := h
    rwa [kClusterStop_eq hk hkn h1 h2.card]
  -- a pair of points is an edge, in one of the two orders
  have hedge : ∀ {P : Fin n → Fin n → Prop}, (∀ i j, P i j → P j i) →
      (∀ e ∈ edgeList d, P e.1 e.2) → ∀ i j, i ≠ j → P i j := fun hsymm h i j hij => by
    rcases lt_or_gt_of_ne hij with h' | h'
    exacts [h (i, j) (mem_edgeList.2 h'), hsymm _ _ (h (j, i) (mem_edgeList.2 h'))]
  have hpair := pairwise_edgeList d
  have hmem : ∀ e ∈ edgeList d, e.1 ≠ e.2 := fun e he => (mem_edgeList.1 he).ne
  have hcases : n - k = 0 ∨ n - k = 1 ∨ n - k = 2 := by omega
  rcases hcases with h0 | h0 | h0
  · -- every point is a centroid
    refine ⟨0, id, linkage_eq_ofLabel (by simp) fun i => SameCluster.refl _ _,
      isCentroidPartition_of_leaves (U := ∅) hk hkn (by simp [h0]) (by simp) (by simp) (by simp) ?_⟩
    simp
  · -- one point `a` is not a centroid, and `(a, b)` is the first edge
    have hlen : edgeList d ≠ [] := fun h => by
      have := (mem_edgeList (d := d) (e := (⟨0, by omega⟩, ⟨1, by omega⟩))).2 (by simp [Fin.lt_def])
      rw [h] at this
      simp at this
    obtain ⟨⟨a, b⟩, L, hL⟩ := List.exists_cons_of_ne_nil hlen
    rw [hL, List.pairwise_cons] at hpair
    have hab : a ≠ b := hmem (a, b) (by simp [hL])
    have hle : ∀ i j, i ≠ j → d.dist a b ≤ d.dist i j :=
      hedge (P := fun i j => d.dist a b ≤ d.dist i j) (fun i j h => d.symm i j ▸ h) fun e he => by
        rw [hL, List.mem_cons] at he
        rcases he with rfl | he
        exacts [le_rfl, dist_le_of_edgeKey_le (hpair.1 e he).le]
    have hca : Function.update id a b a = b := Function.update_self ..
    have hc : ∀ i, i ≠ a → Function.update id a b i = i := fun i hi => Function.update_of_ne hi ..
    refine ⟨1, Function.update id a b, linkage_eq_ofLabel ?_ fun i => ?_,
      isCentroidPartition_of_leaves (U := {a}) hk hkn (by simp [h0]) ?_ ?_ ?_ ?_⟩
    · simp [hL, hc b hab.symm]
    · by_cases hi : i = a
      · rw [hi, hca]
        exact sameCluster_linkage_of_mem (e := (a, b)) (by simp [hL])
      · rw [hc i hi]
    · exact fun i hi => hc i (by simpa using hi)
    · simp [hab.symm]
    · intro i hi j hj
      rw [Finset.mem_singleton] at hi hj
      rw [hi, hca]
      exact hle a j (Ne.symm hj)
    · intro U' hU' c' hc'
      obtain ⟨s, rfl⟩ := Finset.card_eq_one.1 (hU'.trans h0)
      rw [Finset.sum_singleton, Finset.sum_singleton, hca]
      exact edgeCost_le hmono (hle _ _ fun h => hc' s (by simp) (by simp [← h]))
  · -- two points `u` and `v` are not centroids, and `(u, x)` and `(v, y)` are the first two edges
    obtain ⟨⟨a, b⟩, ⟨a', b'⟩, L, hL⟩ : ∃ e e' L, edgeList d = e :: e' :: L := by
      have h1 := (mem_edgeList (d := d) (e := (⟨0, by omega⟩, ⟨1, by omega⟩))).2 (by simp [Fin.lt_def])
      have h2 := (mem_edgeList (d := d) (e := (⟨0, by omega⟩, ⟨2, by omega⟩))).2 (by simp [Fin.lt_def])
      rcases h : edgeList d with _ | ⟨e, _ | ⟨e', L⟩⟩
      · simp [h] at h1
      · rw [h, List.mem_singleton] at h1 h2
        simpa using h1.trans h2.symm
      · exact ⟨e, e', L, rfl⟩
    rw [hL, List.pairwise_cons, List.pairwise_cons] at hpair
    have hab : a < b := mem_edgeList.1 (show (a, b) ∈ edgeList d by simp [hL])
    have hab' : a' < b' := mem_edgeList.1 (show (a', b') ∈ edgeList d by simp [hL])
    have hne : ¬ (a = a' ∧ b = b') := fun h => by
      have h1 := hpair.1 (a', b') (by simp)
      rw [h.1, h.2] at h1
      exact lt_irrefl _ h1
    have hle : ∀ i j, i ≠ j → d.dist a b ≤ d.dist i j :=
      hedge (P := fun i j => d.dist a b ≤ d.dist i j) (fun i j h => d.symm i j ▸ h) fun e he => by
        rw [hL, List.mem_cons] at he
        rcases he with rfl | he
        exacts [le_rfl, dist_le_of_edgeKey_le (hpair.1 e he).le]
    have hle' : ∀ i j, i ≠ j → ¬ (i = a ∧ j = b) → ¬ (i = b ∧ j = a) →
        d.dist a' b' ≤ d.dist i j := by
      have h := hedge (P := fun i j => ¬ (i = a ∧ j = b) → ¬ (i = b ∧ j = a) →
        d.dist a' b' ≤ d.dist i j) (fun i j h h1 h2 => d.symm i j ▸ h (by tauto) (by tauto))
        fun e he h1 _ => by
          rw [hL, List.mem_cons, List.mem_cons] at he
          rcases he with rfl | rfl | he
          exacts [absurd ⟨rfl, rfl⟩ h1, le_rfl, dist_le_of_edgeKey_le (hpair.2.1 e he).le]
      exact h
    obtain ⟨u, v, x, y, huv, hxu, hxv, hyu, hyv, he, he'⟩ : ∃ u v x y : Fin n, u ≠ v ∧ x ≠ u ∧ x ≠ v ∧
        y ≠ u ∧ y ≠ v ∧ ((u = a ∧ x = b) ∨ (u = b ∧ x = a)) ∧
        ((v = a' ∧ y = b') ∨ (v = b' ∧ y = a')) := by
      by_cases h1 : a = a'
      · exact ⟨b, b', a, a', by grind⟩
      by_cases h2 : a = b'
      · exact ⟨b, a', a, b', by grind⟩
      by_cases h3 : b = a'
      · exact ⟨a, b', b, a', by grind⟩
      · exact ⟨a, a', b, b', by grind⟩
    have hux : d.dist u x = d.dist a b := by
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, d.symm _ _]
    have hvy : d.dist v y = d.dist a' b' := by
      rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, d.symm _ _]
    let c : Fin n → Fin n := fun i => if i = u then x else if i = v then y else i
    have hcu : c u = x := by simp [c]
    have hcv : c v = y := by simp [c, huv.symm]
    have hc : ∀ i, i ≠ u → i ≠ v → c i = i := fun i h1 h2 => by simp [c, h1, h2]
    refine ⟨2, c, linkage_eq_ofLabel ?_ fun i => ?_,
      isCentroidPartition_of_leaves (U := {u, v}) hk hkn (by rw [Finset.card_pair huv, h0]) ?_ ?_ ?_ ?_⟩
    · have h1 : c a = c b := by
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [by rw [hcu, hc _ hxu hxv], by rw [hcu, hc _ hxu hxv]]
      have h2 : c a' = c b' := by
        rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [by rw [hcv, hc _ hyu hyv], by rw [hcv, hc _ hyu hyv]]
      simp [hL, h1, h2]
    · have h1 : SameCluster (linkage d 2) a b := sameCluster_linkage_of_mem (e := (a, b)) (by simp [hL])
      have h2 : SameCluster (linkage d 2) a' b' :=
        sameCluster_linkage_of_mem (e := (a', b')) (by simp [hL])
      by_cases hi : i = u
      · rw [hi, hcu]
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h1, h1.symm]
      by_cases hi' : i = v
      · rw [hi', hcv]
        rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h2, h2.symm]
      · rw [hc i hi hi']
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hc i hi.1 hi.2
    · simp [hcu, hcv, hxu, hxv, hyu, hyv]
    · intro i hi j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi hj
      rcases hi with rfl | rfl
      · rw [hcu, hux]
        exact hle _ _ (Ne.symm hj.1)
      · rw [hcv, hvy]
        refine hle' _ _ (Ne.symm hj.2) ?_ ?_ <;> grind
    · intro U' hU' c' hc'
      obtain ⟨s, t, hst, rfl⟩ := Finset.card_eq_two.1 (hU'.trans h0)
      have hs := hc' s (by simp)
      have ht := hc' t (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs ht
      have e1 : ∀ i j, i ≠ j → edgeCost g d u x ≤ edgeCost g d i j := fun i j h =>
        edgeCost_le hmono (hux ▸ hle i j h)
      have e2 : ∀ i j, i ≠ j → ¬ (i = a ∧ j = b) → ¬ (i = b ∧ j = a) →
          edgeCost g d v y ≤ edgeCost g d i j := fun i j h h1 h2 =>
        edgeCost_le hmono (hvy ▸ hle' i j h h1 h2)
      rw [Finset.sum_pair huv, Finset.sum_pair hst, hcu, hcv]
      by_cases h : (s = a ∧ c' s = b) ∨ (s = b ∧ c' s = a)
      · exact add_le_add (e1 _ _ (Ne.symm hs.1)) (e2 _ _ (Ne.symm ht.2) (by grind) (by grind))
      · rw [add_comm (edgeCost g d u x)]
        exact add_le_add (e2 _ _ (Ne.symm hs.1) (by grind) (by grind)) (e1 _ _ (Ne.symm ht.2))

/-- **Theorem 4.1 with the exact bound** (`rem:threshold`). For `2 ≤ k ≤ n`, some `(k, g)`-centroid clustering
function on `n` points satisfies Consistency exactly when `n ≤ k + 2`. -/
theorem exists_consistent_iff {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {g : ℝ≥0 → ℝ≥0} (hg : Continuous g)
    (hmono : Monotone g) (hunb : ¬ BddAbove (Set.range g)) :
    (∃ f : ClusteringFunction n, IsCentroidClustering k g f ∧ Consistent f) ↔ n ≤ k + 2 := by
  constructor
  · rintro ⟨f, hf, hc⟩
    by_contra h
    exact not_consistent_of_isCentroidClustering hk (by omega) hg hmono hunb f hf hc
  · intro hn
    exact ⟨_, isCentroidClustering_kClusterStop (by omega) hkn hn hmono,
      (theorem2_2a (by omega) hkn).2⟩

end Kleinberg2002
