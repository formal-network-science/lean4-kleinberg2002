module

public import Kleinberg2002.Basic.Combinatorics.SimpleGraph.SupEdge
public import Kleinberg2002.Basic.Data.List.TakeWhile
public import Kleinberg2002.Impossibility.Distances

/-! # Section 2: single-linkage

The order in which single-linkage adds the edges, the pair of clusters that each edge merges, and the
clusters with the distance-`r` stopping condition: the components of the graph of the distances at
most `r`. -/

@[expose] public section

namespace Kleinberg2002

variable {n : ℕ}

/-! ### The order of the edges -/

/-- The key that orders the edges: the weight, then the pair of points. -/
def edgeKey (d : DistanceFunction n) (e : Fin n × Fin n) : ℝ ×ₗ (Fin n ×ₗ Fin n) :=
  toLex (d.dist e.1 e.2, toLex e)

theorem edgeKey_le_iff {d : DistanceFunction n} {e e' : Fin n × Fin n} :
    edgeKey d e ≤ edgeKey d e' ↔ d.dist e.1 e.2 < d.dist e'.1 e'.2 ∨
      d.dist e.1 e.2 = d.dist e'.1 e'.2 ∧ toLex e ≤ toLex e' := by
  simp [edgeKey, Prod.Lex.toLex_le_toLex]

theorem edgeKey_injective (d : DistanceFunction n) : Function.Injective (edgeKey d) :=
  fun e e' h => by simpa [edgeKey] using congrArg (fun w => ofLex (ofLex w).2) h

theorem dist_le_of_edgeKey_le {d : DistanceFunction n} {e e' : Fin n × Fin n}
    (h : edgeKey d e ≤ edgeKey d e') : d.dist e.1 e.2 ≤ d.dist e'.1 e'.2 := by
  rcases edgeKey_le_iff.1 h with h | h
  exacts [h.le, h.1.le]

theorem mem_edgeList {d : DistanceFunction n} {e : Fin n × Fin n} : e ∈ edgeList d ↔ e.1 < e.2 := by
  obtain ⟨i, j⟩ := e
  simp [edgeList]

/-- The edges are in increasing order of their keys. -/
theorem pairwise_edgeList (d : DistanceFunction n) :
    (edgeList d).Pairwise fun e e' => edgeKey d e < edgeKey d e' := by
  classical
  have key : ∀ w ∈ ((Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2).image
      fun e => toLex (d.dist e.1 e.2, toLex e)).sort, edgeKey d (ofLex (ofLex w).2) = w := by
    intro w hw
    rw [Finset.mem_sort, Finset.mem_image] at hw
    obtain ⟨e, -, rfl⟩ := hw
    rfl
  rw [edgeList, List.pairwise_map]
  refine (Finset.sortedLT_sort _).pairwise.imp_of_mem fun {a b} ha hb hab => ?_
  convert! hab
  · exact key a (by convert! ha)
  · exact key b (by convert! hb)

theorem nodup_edgeList (d : DistanceFunction n) : (edgeList d).Nodup :=
  (pairwise_edgeList d).imp fun {_ _} h => by rintro rfl; exact lt_irrefl _ h

/-- The order of the edges does not depend on the unit of length. -/
theorem edgeList_scale (d : DistanceFunction n) (α : ℝ) (hα : 0 < α) :
    edgeList (d.scale α hα) = edgeList d := by
  have hle : ∀ e e', edgeKey (d.scale α hα) e < edgeKey (d.scale α hα) e' →
      edgeKey d e < edgeKey d e' := fun e e' h => by
    rw [← not_le, edgeKey_le_iff] at h ⊢
    simpa [mul_lt_mul_iff_right₀ hα, hα.ne'] using h
  refine List.Perm.eq_of_pairwise (le := fun e e' => edgeKey d e < edgeKey d e')
    (fun a b _ _ h h' => absurd h h'.not_gt)
    ((pairwise_edgeList _).imp fun {e e'} h => hle e e' h) (pairwise_edgeList d) ?_
  exact (List.perm_ext_iff_of_nodup (nodup_edgeList _) (nodup_edgeList _)).2 fun e => by
    rw [mem_edgeList, mem_edgeList]

/-! ### The graph of the first edges -/

theorem graphOf_adj {L : List (Fin n × Fin n)} {i j : Fin n} :
    (graphOf L).Adj i j ↔ i ≠ j ∧ ((i, j) ∈ L ∨ (j, i) ∈ L) := by
  simp [graphOf]

theorem graphOf_mono {L L' : List (Fin n × Fin n)} (h : ∀ e ∈ L, e ∈ L') : graphOf L ≤ graphOf L' :=
  fun i j hij => by
    rw [graphOf_adj] at hij ⊢
    exact ⟨hij.1, hij.2.imp (h _) (h _)⟩

theorem graphOf_append_singleton (L : List (Fin n × Fin n)) (e : Fin n × Fin n) :
    graphOf (L ++ [e]) = graphOf L ⊔ SimpleGraph.edge e.1 e.2 := by
  ext i j
  rw [SimpleGraph.sup_adj, graphOf_adj, graphOf_adj, SimpleGraph.edge_adj]
  simp only [List.mem_append, List.mem_singleton, Prod.ext_iff]
  tauto

/-- The partition into the components of the graph of the first `m` edges. -/
noncomputable def linkage (d : DistanceFunction n) (m : ℕ) : Partition n :=
  components (graphOf ((edgeList d).take m))

theorem singleLinkage_eq_linkage (stop : DistanceFunction n → ℕ) (d : DistanceFunction n) :
    singleLinkage stop d = linkage d (stop d) := rfl

theorem linkage_scale (d : DistanceFunction n) (α : ℝ) (hα : 0 < α) (m : ℕ) :
    linkage (d.scale α hα) m = linkage d m := by
  rw [linkage, edgeList_scale, linkage]

theorem linkage_mono (d : DistanceFunction n) : Monotone (linkage d) := fun _ _ h =>
  components_mono (graphOf_mono fun _ he => (List.take_subset_take_left _ h) he)

/-- The points of an edge among the first `m` are in the same cluster. -/
theorem sameCluster_linkage_of_mem {d : DistanceFunction n} {m : ℕ} {e : Fin n × Fin n}
    (h : e ∈ (edgeList d).take m) : SameCluster (linkage d m) e.1 e.2 :=
  sameCluster_components.2 (SimpleGraph.Adj.reachable
    (graphOf_adj.2 ⟨(mem_edgeList.1 (List.mem_of_mem_take h)).ne, Or.inl h⟩))

theorem linkage_zero (d : DistanceFunction n) : linkage d 0 = ⊥ :=
  le_bot_iff.1 (components_le fun i j hij => by simp [graphOf_adj] at hij)

/-- The components after one more edge. -/
theorem sameCluster_linkage_succ {d : DistanceFunction n} {m : ℕ} (hm : m < (edgeList d).length)
    {x y : Fin n} :
    SameCluster (linkage d (m + 1)) x y ↔ SameCluster (linkage d m) x y ∨
      (SameCluster (linkage d m) x (edgeList d)[m].1 ∧ SameCluster (linkage d m) (edgeList d)[m].2 y) ∨
      (SameCluster (linkage d m) x (edgeList d)[m].2 ∧ SameCluster (linkage d m) (edgeList d)[m].1 y) := by
  simp only [linkage, sameCluster_components]
  rw [List.take_succ_eq_append_getElem hm, graphOf_append_singleton, SimpleGraph.reachable_sup_edge_iff]

/-- **Section 2** (`rem:linkage`). Single-linkage repeatedly merges the pair of clusters whose distance to
one another, measured from their closest points, is minimum. After `m` edges, let `(i, j)` be the next
edge. No two points of different clusters are closer than `i` and `j`. If `i` and `j` are in the same
cluster, the edge changes nothing; otherwise it merges their two clusters and no others. -/
theorem linkage_merges_closest (d : DistanceFunction n) (m : ℕ) (hm : m < (edgeList d).length) :
    (∀ x y, ¬ SameCluster (linkage d m) x y →
      d.dist (edgeList d)[m].1 (edgeList d)[m].2 ≤ d.dist x y) ∧
    (SameCluster (linkage d m) (edgeList d)[m].1 (edgeList d)[m].2 →
      linkage d (m + 1) = linkage d m) ∧
    ∀ x y, SameCluster (linkage d (m + 1)) x y ↔ SameCluster (linkage d m) x y ∨
      (SameCluster (linkage d m) x (edgeList d)[m].1 ∧
        SameCluster (linkage d m) (edgeList d)[m].2 y) ∨
      (SameCluster (linkage d m) x (edgeList d)[m].2 ∧
        SameCluster (linkage d m) (edgeList d)[m].1 y) := by
  refine ⟨?_, fun h => ?_, fun x y => sameCluster_linkage_succ hm⟩
  · have key : ∀ x y : Fin n, x < y → ¬ SameCluster (linkage d m) x y →
        d.dist (edgeList d)[m].1 (edgeList d)[m].2 ≤ d.dist x y := by
      intro x y hxy hne
      have hmem : (x, y) ∈ edgeList d := mem_edgeList.2 hxy
      have hnot : (x, y) ∉ (edgeList d).take m := fun h => hne (sameCluster_linkage_of_mem h)
      have hp := pairwise_edgeList d
      rw [← List.take_append_drop m (edgeList d), List.mem_append] at hmem
      have hdrop := hmem.resolve_left hnot
      rw [List.drop_eq_getElem_cons hm] at hdrop
      rw [← List.take_append_drop m (edgeList d), List.pairwise_append,
        List.drop_eq_getElem_cons hm, List.pairwise_cons] at hp
      rcases List.mem_cons.1 hdrop with h | h
      · rw [← h]
      · exact dist_le_of_edgeKey_le (hp.2.1.1 _ h).le
    intro x y hne
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact key x y hxy hne
    · exact absurd (SameCluster.refl _ _) hne
    · rw [d.symm x y]
      exact key y x hxy fun h => hne h.symm
  · refine eq_of_sameCluster_iff fun x y => ?_
    rw [sameCluster_linkage_succ hm]
    constructor
    · rintro (h' | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h'
      · exact h1.trans (h.trans h2)
      · exact h1.trans (h.symm.trans h2)
    · exact Or.inl

/-! ### The distance-`r` stopping condition -/

/-- The first edges, up to the distance-`r` stopping condition, are those of weight at most `r`. -/
theorem mem_take_distanceStop {r : ℝ} {d : DistanceFunction n} {e : Fin n × Fin n} :
    e ∈ (edgeList d).take (distanceStop r d) ↔ e.1 < e.2 ∧ d.dist e.1 e.2 ≤ r := by
  classical
  have h : (edgeList d).take (distanceStop r d) =
      (edgeList d).takeWhile fun e => d.dist e.1 e.2 ≤ r := by
    rw [distanceStop]
    exact (List.prefix_iff_eq_take.1 (List.takeWhile_prefix _)).symm
  rw [h, List.mem_takeWhile_iff_of_pairwise_lt (pairwise_edgeList d), mem_edgeList]
  simp only [decide_eq_true_eq]
  exact and_congr_right fun he => ⟨fun H => H e (mem_edgeList.2 he) le_rfl,
    fun H y _ hy => (dist_le_of_edgeKey_le hy).trans H⟩

/-- Up to the distance-`r` stopping condition, two points are joined when they are at a distance at most
`r`. -/
theorem graphOf_distanceStop_adj {r : ℝ} {d : DistanceFunction n} {a b : Fin n} :
    (graphOf ((edgeList d).take (distanceStop r d))).Adj a b ↔ a ≠ b ∧ d.dist a b ≤ r := by
  simp only [graphOf_adj, mem_take_distanceStop, d.symm b a]
  constructor
  · rintro ⟨h, h' | h'⟩ <;> exact ⟨h, h'.2⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, h.lt_or_gt.imp (⟨·, h'⟩) (⟨·, h'⟩)⟩

/-- **Section 2** (`def:distance-r`). With the distance-`r` stopping condition, two points are in the same
cluster exactly when a chain of points at successive distances at most `r` joins them. -/
theorem sameCluster_distanceStop (r : ℝ) (d : DistanceFunction n) (i j : Fin n) :
    SameCluster (singleLinkage (distanceStop r) d) i j ↔
      Relation.ReflTransGen (fun a b => d.dist a b ≤ r) i j := by
  rw [singleLinkage, sameCluster_components, SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · exact Relation.ReflTransGen.mono (fun a b h => (graphOf_distanceStop_adj.1 h).2) i j
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      by_cases hne : b = c
      · exact hne ▸ ih
      · exact ih.tail (graphOf_distanceStop_adj.2 ⟨hne, hbc⟩)

theorem sameCluster_of_dist_le {r : ℝ} {d : DistanceFunction n} {i j : Fin n} (h : d.dist i j ≤ r) :
    SameCluster (singleLinkage (distanceStop r) d) i j :=
  (sameCluster_distanceStop r d i j).2 (Relation.ReflTransGen.single h)

/-- The clusters with the distance-`r` stopping condition refine every partition whose different
clusters are at distances larger than `r`. -/
theorem singleLinkage_distanceStop_le {r : ℝ} {d : DistanceFunction n} {Γ : Partition n}
    (h : ∀ i j, d.dist i j ≤ r → SameCluster Γ i j) : singleLinkage (distanceStop r) d ≤ Γ := by
  refine le_iff_sameCluster.2 fun i j hij => ?_
  rw [sameCluster_distanceStop] at hij
  induction hij with
  | refl => exact SameCluster.refl _ _
  | tail _ hbc ih => exact ih.trans (h _ _ hbc)

/-- If the distances are at most `r` within the clusters of `Γ` and larger than `r` between them, the
clusters with the distance-`r` stopping condition are those of `Γ`. -/
theorem singleLinkage_distanceStop_eq {r : ℝ} {d : DistanceFunction n} {Γ : Partition n}
    (h : ∀ i j, d.dist i j ≤ r ↔ SameCluster Γ i j) : singleLinkage (distanceStop r) d = Γ :=
  le_antisymm (singleLinkage_distanceStop_le fun i j => (h i j).1)
    (le_iff_sameCluster.2 fun i j hij => sameCluster_of_dist_le ((h i j).2 hij))

/-- Changing the unit of length changes `r`. -/
theorem singleLinkage_distanceStop_scale (r : ℝ) (d : DistanceFunction n) (α : ℝ) (hα : 0 < α) :
    singleLinkage (distanceStop (α * r)) (d.scale α hα) = singleLinkage (distanceStop r) d := by
  refine eq_of_sameCluster_iff fun i j => ?_
  simp only [sameCluster_distanceStop, DistanceFunction.scale_dist, mul_le_mul_iff_right₀ hα]

end Kleinberg2002
