module

public import Kleinberg2002.Impossibility.SingleLinkage

/-! # Theorem 2.2 (a): the `k`-cluster stopping condition

Each edge lowers the number of components by at most one, so the number of components takes every
value from `n` down to `1`, and the `k`-cluster stopping condition is reached. Single-linkage with this
condition is scale-invariant and consistent, and its range is the set of all partitions into `k`
clusters. -/

@[expose] public section

namespace Kleinberg2002

open DistanceFunction

variable {n : ℕ}

/-- One more edge lowers the number of components by at most one. -/
theorem card_linkage_le_succ (d : DistanceFunction n) (m : ℕ) :
    (linkage d m).parts.card ≤ (linkage d (m + 1)).parts.card + 1 := by
  rcases lt_or_ge m (edgeList d).length with hm | hm
  · set e := (edgeList d)[m]
    obtain ⟨F, hF⟩ := exists_partMap (linkage_mono d m.le_succ)
    rw [← Finset.card_erase_add_one (part_mem_parts (linkage d m) e.1), add_le_add_iff_right]
    refine Finset.card_le_card_of_injOn F ?_ ?_
    · intro C hC
      obtain ⟨x, rfl⟩ := exists_part_eq (Finset.mem_of_mem_erase hC)
      rw [hF]
      exact part_mem_parts _ _
    · intro C hC D hD hCD
      have hC' := Finset.ne_of_mem_erase hC
      have hD' := Finset.ne_of_mem_erase hD
      obtain ⟨x, rfl⟩ := exists_part_eq (Finset.mem_of_mem_erase hC)
      obtain ⟨y, rfl⟩ := exists_part_eq (Finset.mem_of_mem_erase hD)
      rw [hF, hF, ← sameCluster_iff_part_eq, sameCluster_linkage_succ hm] at hCD
      rcases hCD with h | ⟨h, -⟩ | ⟨-, h⟩
      · exact sameCluster_iff_part_eq.1 h
      · exact absurd (sameCluster_iff_part_eq.1 h) hC'
      · exact absurd (sameCluster_iff_part_eq.1 h.symm) hD'
  · have : linkage d (m + 1) = linkage d m := by
      rw [linkage, linkage, List.take_of_length_le hm, List.take_of_length_le (hm.trans m.le_succ)]
    rw [this]
    exact Nat.le_succ _

/-- All the edges give one cluster. -/
theorem linkage_length (d : DistanceFunction n) :
    linkage d (edgeList d).length = (⊤ : Partition n) := by
  have key : ∀ i j : Fin n, i < j → SameCluster (linkage d (edgeList d).length) i j :=
    fun i j hij => sameCluster_linkage_of_mem (e := (i, j))
      (by rw [List.take_length]; exact mem_edgeList.2 hij)
  refine eq_of_sameCluster_iff fun i j => iff_of_true ?_ sameCluster_top
  rcases lt_trichotomy i j with h | rfl | h
  exacts [key i j h, SameCluster.refl _ _, (key j i h).symm]

/-- For `1 ≤ k ≤ n`, the subgraph has `k` components after some number of edges. -/
theorem exists_card_linkage_eq {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (d : DistanceFunction n) :
    ∃ m, (linkage d m).parts.card = k := by
  have hex : ∃ m, (linkage d m).parts.card ≤ k :=
    ⟨_, by rwa [linkage_length, card_top (hk.trans hkn)]⟩
  classical
  refine ⟨Nat.find hex, le_antisymm (Nat.find_spec hex) ?_⟩
  rcases h : Nat.find hex with _ | m
  · rwa [linkage_zero, card_bot]
  · have h1 : ¬ (linkage d m).parts.card ≤ k := Nat.find_min hex (h ▸ m.lt_succ_self)
    have h2 := card_linkage_le_succ d m
    omega

/-- **Section 2** (`def:k-cluster`). The `k`-cluster stopping condition is reached when there are at least
`k ≥ 1` points: single-linkage with it has `k` clusters. -/
theorem card_kClusterStop {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (d : DistanceFunction n) :
    (singleLinkage (kClusterStop k) d).parts.card = k :=
  Nat.sInf_mem (s := {m | (linkage d m).parts.card = k}) (exists_card_linkage_eq hk hkn d)

/-- If the first `m` edges give a partition `Γ` into `k` clusters, `Γ` is the result with the `k`-cluster
stopping condition. -/
theorem kClusterStop_eq {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {d : DistanceFunction n} {m : ℕ}
    {Γ : Partition n} (hm : linkage d m = Γ) (hΓ : Γ.parts.card = k) :
    singleLinkage (kClusterStop k) d = Γ := by
  have hcard := card_kClusterStop hk hkn d
  rw [singleLinkage_eq_linkage] at hcard ⊢
  subst hm
  rcases le_total (kClusterStop k d) m with h | h
  · exact eq_of_le_of_card_eq (linkage_mono d h) (hcard.trans hΓ.symm)
  · exact (eq_of_le_of_card_eq (linkage_mono d h) (hΓ.trans hcard.symm)).symm

/-- **Theorem 2.2 (a)** (`thm:2.2a`). For any `k ≥ 1` and `n ≥ k`, single-linkage with the `k`-cluster
stopping condition satisfies Scale-Invariance and Consistency. -/
theorem theorem2_2a {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ScaleInvariant (singleLinkage (kClusterStop k) : ClusteringFunction n) ∧
      Consistent (singleLinkage (kClusterStop k) : ClusteringFunction n) := by
  classical
  constructor
  · intro d α hα
    have h : kClusterStop k (d.scale α hα) = kClusterStop k d := by
      simp only [kClusterStop, edgeList_scale]
    rw [singleLinkage_eq_linkage, linkage_scale, h, singleLinkage_eq_linkage]
  · intro d d' hd
    set Γ := singleLinkage (kClusterStop k) d with hΓ
    -- the edges of `d'` before the first one between two clusters of `Γ`
    set L := (edgeList d').takeWhile fun e => SameCluster Γ e.1 e.2 with hL
    refine kClusterStop_eq hk hkn (m := L.length) ?_ (card_kClusterStop hk hkn d)
    have hpre : (edgeList d').take L.length = L :=
      (List.prefix_iff_eq_take.1 (List.takeWhile_prefix _)).symm
    rw [linkage, hpre]
    refine le_antisymm (components_le fun i j hij => ?_) ?_
    · have hmem : ∀ e ∈ L, SameCluster Γ e.1 e.2 := fun e he => by
        simpa using List.mem_takeWhile_imp he
      rcases (graphOf_adj.1 hij).2 with h | h
      exacts [hmem _ h, (hmem _ h).symm]
    · -- an edge added for `d` precedes each edge between two clusters of `Γ`, for `d` and for `d'`
      rw [hΓ]
      refine components_mono (graphOf_mono fun e he => ?_)
      have he' := mem_edgeList.1 (List.mem_of_mem_take he)
      rw [hL, List.mem_takeWhile_iff_of_pairwise_lt (pairwise_edgeList d')]
      refine ⟨mem_edgeList.2 he', fun x hx hxe => decide_eq_true ?_⟩
      by_contra hne
      have hex : edgeKey d e < edgeKey d x :=
        List.key_lt_of_mem_take_of_notMem (pairwise_edgeList d) he
          (mem_edgeList.2 (mem_edgeList.1 hx)) fun h => hne (sameCluster_linkage_of_mem h)
      have h1 := hd.1 _ _ (sameCluster_linkage_of_mem he)
      have h2 := hd.2 _ _ hne
      rw [edgeKey_le_iff] at hxe
      rw [← not_le, edgeKey_le_iff] at hex
      rcases hxe with hxe | ⟨hxe, hlex⟩
      · exact hex (Or.inl (by linarith))
      · by_cases heq : d.dist x.1 x.2 = d.dist e.1 e.2
        · exact hex (Or.inr ⟨heq, hlex⟩)
        · exact hex (Or.inl (lt_of_le_of_ne (by linarith) heq))

/-- **Theorem 2.2 (a) for metrics** (`rem:metric-2.2a`). -/
theorem theorem2_2a_metric {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ScaleInvariantOn {d | d.IsMetric} (singleLinkage (kClusterStop k) : ClusteringFunction n) ∧
      ConsistentOn {d | d.IsMetric} (singleLinkage (kClusterStop k) : ClusteringFunction n) :=
  ⟨(theorem2_2a hk hkn).1.on _, (theorem2_2a hk hkn).2.on _⟩

/-- **Section 3** (`rem:k-range`). The range of single-linkage with the `k`-cluster stopping condition is
the set of all partitions into `k` sets, also when the distance functions are required to be metrics. -/
theorem range_kClusterStop {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Set.range (singleLinkage (kClusterStop k) : ClusteringFunction n) = {Γ | Γ.parts.card = k} ∧
      (singleLinkage (kClusterStop k) : ClusteringFunction n) '' {d | d.IsMetric} =
        {Γ | Γ.parts.card = k} := by
  have h1 : Set.range (singleLinkage (kClusterStop k) : ClusteringFunction n) ⊆
      {Γ | Γ.parts.card = k} := by
    rintro _ ⟨d, rfl⟩
    exact card_kClusterStop hk hkn d
  have h2 : {Γ : Partition n | Γ.parts.card = k} ⊆
      (singleLinkage (kClusterStop k) : ClusteringFunction n) '' {d | d.IsMetric} := by
    intro Γ hΓ
    refine ⟨twoLevel Γ 1 2 one_pos two_pos, twoLevel_isMetric Γ _ _ one_le_two, ?_⟩
    refine kClusterStop_eq hk hkn (m := distanceStop 1 (twoLevel Γ 1 2 one_pos two_pos)) ?_ hΓ
    refine singleLinkage_distanceStop_eq fun i j => ⟨fun h => ?_, twoLevel_le_of_same _ _⟩
    by_contra hij
    rw [twoLevel_ne _ _ hij] at h
    norm_num at h
  exact ⟨h1.antisymm (h2.trans (Set.image_subset_range _ _)),
    ((Set.image_subset_range _ _).trans h1).antisymm h2⟩

/-- **Section 3** (`rem:k-range-antichain`). The partitions into `k` sets form an antichain. -/
theorem isAntichain_card_eq (k : ℕ) : IsAntichain (· ≤ ·) {Γ : Partition n | Γ.parts.card = k} :=
  fun _ h _ h' hne hle => hne (eq_of_le_of_card_eq hle (h.trans h'.symm))

/-- **Section 2** (`rem:tradeoff-k`). The `k`-cluster stopping condition does not produce all possible
partitions. -/
theorem not_rich_kClusterStop {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hn : 2 ≤ n) :
    ¬ Rich (singleLinkage (kClusterStop k) : ClusteringFunction n) := by
  intro h
  rw [Rich, (range_kClusterStop hk hkn).1, Set.eq_univ_iff_forall] at h
  have h1 := h ⊥
  have h2 := h (⊤ : Partition n)
  simp only [Set.mem_ofPred_eq, card_bot, card_top (hk.trans hkn)] at h1 h2
  omega

end Kleinberg2002
