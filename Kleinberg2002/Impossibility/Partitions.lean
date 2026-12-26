module

public import Kleinberg2002.Defs

/-! # Partitions and the relation of being in the same cluster

A partition is determined by the relation `SameCluster`, refinement is inclusion of these relations,
and the clusters of `components G` are the connected components of `G`. -/

@[expose] public section

namespace Kleinberg2002

variable {n : ℕ}

theorem sameCluster_iff_mem_part {Γ : Partition n} {i j : Fin n} :
    SameCluster Γ i j ↔ i ∈ Γ.part j :=
  Γ.mem_part_iff_exists.symm

theorem sameCluster_iff_part_eq {Γ : Partition n} {i j : Fin n} :
    SameCluster Γ i j ↔ Γ.part i = Γ.part j := by
  rw [sameCluster_iff_mem_part, Γ.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)]

@[refl] theorem SameCluster.refl (Γ : Partition n) (i : Fin n) : SameCluster Γ i i :=
  sameCluster_iff_part_eq.2 rfl

@[symm] theorem SameCluster.symm {Γ : Partition n} {i j : Fin n} (h : SameCluster Γ i j) :
    SameCluster Γ j i :=
  sameCluster_iff_part_eq.2 (sameCluster_iff_part_eq.1 h).symm

theorem SameCluster.trans {Γ : Partition n} {i j k : Fin n} (h : SameCluster Γ i j)
    (h' : SameCluster Γ j k) : SameCluster Γ i k :=
  sameCluster_iff_part_eq.2 ((sameCluster_iff_part_eq.1 h).trans (sameCluster_iff_part_eq.1 h'))

theorem sameCluster_comm {Γ : Partition n} {i j : Fin n} : SameCluster Γ i j ↔ SameCluster Γ j i :=
  ⟨SameCluster.symm, SameCluster.symm⟩

/-- Refinement of partitions is inclusion of the relations `SameCluster`. -/
theorem le_iff_sameCluster {Γ Γ' : Partition n} :
    Γ ≤ Γ' ↔ ∀ i j, SameCluster Γ i j → SameCluster Γ' i j := by
  constructor
  · rintro h i j ⟨C, hC, hi, hj⟩
    obtain ⟨D, hD, hCD⟩ := h hC
    exact ⟨D, hD, hCD hi, hCD hj⟩
  · intro h C hC
    obtain ⟨i, hi⟩ := Γ.nonempty_of_mem_parts hC
    refine ⟨Γ'.part i, Γ'.part_mem.2 (Finset.mem_univ i), fun j hj => ?_⟩
    exact sameCluster_iff_mem_part.1 (h j i ⟨C, hC, hj, hi⟩)

theorem eq_of_sameCluster_iff {Γ Γ' : Partition n}
    (h : ∀ i j, SameCluster Γ i j ↔ SameCluster Γ' i j) : Γ = Γ' :=
  le_antisymm (le_iff_sameCluster.2 fun i j => (h i j).1) (le_iff_sameCluster.2 fun i j => (h i j).2)

/-- In the partition `⊥` each point forms its own cluster. -/
theorem sameCluster_bot {i j : Fin n} : SameCluster (⊥ : Partition n) i j ↔ i = j := by
  constructor
  · rintro ⟨C, hC, hi, hj⟩
    obtain ⟨a, -, rfl⟩ := Finpartition.mem_bot_iff.1 hC
    rw [Finset.mem_singleton] at hi hj
    rw [hi, hj]
  · rintro rfl
    exact SameCluster.refl _ _

/-- A partition other than `⊥` has a cluster with two points. -/
theorem exists_sameCluster_of_ne_bot {Γ : Partition n} (h : Γ ≠ ⊥) :
    ∃ i j, i ≠ j ∧ SameCluster Γ i j := by
  by_contra! H
  refine h (eq_of_sameCluster_iff fun i j => ?_)
  rw [sameCluster_bot]
  constructor
  · intro hij
    by_contra hne
    exact H i j hne hij
  · rintro rfl
    exact SameCluster.refl _ _

open Classical in
/-- The partition with one cluster. -/
noncomputable def oneCluster (n : ℕ) : Partition n := Finpartition.ofSetoid ⊤

open Classical in
theorem sameCluster_ofSetoid {s : Setoid (Fin n)} {i j : Fin n} :
    SameCluster (Finpartition.ofSetoid s : Partition n) i j ↔ s i j := by
  rw [sameCluster_comm, sameCluster_iff_mem_part, Finpartition.mem_part_ofSetoid_iff_rel]

theorem sameCluster_oneCluster {i j : Fin n} : SameCluster (oneCluster n) i j :=
  sameCluster_ofSetoid.2 trivial

open Classical in
/-- The partition of the points by the values of a function. -/
noncomputable def ofLabel {β : Type*} (c : Fin n → β) : Partition n :=
  Finpartition.ofSetoid (Setoid.ker c)

theorem sameCluster_ofLabel {β : Type*} {c : Fin n → β} {i j : Fin n} :
    SameCluster (ofLabel c) i j ↔ c i = c j :=
  sameCluster_ofSetoid

/-- The least point of the cluster of `i`. -/
def leastPoint (Γ : Partition n) (i : Fin n) : Fin n :=
  (Γ.part i).min' ⟨i, Γ.mem_part (Finset.mem_univ i)⟩

theorem sameCluster_leastPoint (Γ : Partition n) (i : Fin n) : SameCluster Γ (leastPoint Γ i) i :=
  sameCluster_iff_mem_part.2 (Finset.min'_mem _ _)

theorem leastPoint_eq_iff {Γ : Partition n} {i j : Fin n} :
    leastPoint Γ i = leastPoint Γ j ↔ SameCluster Γ i j := by
  constructor
  · intro h
    exact (sameCluster_leastPoint Γ i).symm.trans (h ▸ sameCluster_leastPoint Γ j)
  · intro h
    simp only [leastPoint, sameCluster_iff_part_eq.1 h]

/-- The clusters of `components G` are the connected components of `G`. -/
theorem sameCluster_components {G : SimpleGraph (Fin n)} {i j : Fin n} :
    SameCluster (components G) i j ↔ G.Reachable i j :=
  sameCluster_ofSetoid

theorem components_mono {G H : SimpleGraph (Fin n)} (h : G ≤ H) : components G ≤ components H :=
  le_iff_sameCluster.2 fun _ _ hij =>
    sameCluster_components.2 ((sameCluster_components.1 hij).mono h)

/-- If every edge of `G` joins two points of the same cluster of `Γ`, the components of `G` refine
`Γ`. -/
theorem components_le {G : SimpleGraph (Fin n)} {Γ : Partition n}
    (h : ∀ i j, G.Adj i j → SameCluster Γ i j) : components G ≤ Γ := by
  refine le_iff_sameCluster.2 fun i j hij => ?_
  obtain ⟨w⟩ := sameCluster_components.1 hij
  induction w with
  | nil => exact SameCluster.refl _ _
  | cons hadj p ih => exact (h _ _ hadj).trans (ih (sameCluster_components.2 ⟨p⟩))

theorem exists_part_eq {Γ : Partition n} {C : Finset (Fin n)} (hC : C ∈ Γ.parts) :
    ∃ i, Γ.part i = C := by
  obtain ⟨i, hi⟩ := Γ.nonempty_of_mem_parts hC
  exact ⟨i, Γ.part_eq_of_mem hC hi⟩

theorem part_mem_parts (Γ : Partition n) (i : Fin n) : Γ.part i ∈ Γ.parts :=
  Γ.part_mem.2 (Finset.mem_univ i)

/-- When `Γ` is a refinement of `Γ'`, the cluster of a point in `Γ` determines its cluster in `Γ'`. -/
theorem exists_partMap {Γ Γ' : Partition n} (h : Γ ≤ Γ') :
    ∃ F : Finset (Fin n) → Finset (Fin n), ∀ i, F (Γ.part i) = Γ'.part i := by
  classical
  refine ⟨fun C => if hC : C.Nonempty then Γ'.part hC.choose else ∅, fun i => ?_⟩
  have hne : (Γ.part i).Nonempty := ⟨i, Γ.mem_part (Finset.mem_univ i)⟩
  simp only [dite_eq_left hne]
  exact sameCluster_iff_part_eq.1
    (le_iff_sameCluster.1 h _ _ (sameCluster_iff_mem_part.2 hne.choose_spec))

/-- A partition is a refinement of one with as many clusters only if the two are equal. -/
theorem eq_of_le_of_card_eq {Γ Γ' : Partition n} (h : Γ ≤ Γ')
    (hcard : Γ.parts.card = Γ'.parts.card) : Γ = Γ' := by
  obtain ⟨F, hF⟩ := exists_partMap h
  have hinj : Set.InjOn F Γ.parts := by
    refine Finset.injOn_of_surjOn_of_card_le (t := Γ'.parts) F ?_ ?_ hcard.le
    · intro C hC
      obtain ⟨i, rfl⟩ := exists_part_eq hC
      rw [hF]
      exact part_mem_parts Γ' i
    · intro C hC
      obtain ⟨i, rfl⟩ := exists_part_eq hC
      exact ⟨Γ.part i, part_mem_parts Γ i, hF i⟩
  refine eq_of_sameCluster_iff fun i j => ⟨le_iff_sameCluster.1 h i j, fun hij => ?_⟩
  rw [sameCluster_iff_part_eq] at hij ⊢
  exact hinj (part_mem_parts Γ i) (part_mem_parts Γ j) (by rw [hF, hF, hij])

theorem card_bot : (⊥ : Partition n).parts.card = n := by simp

theorem card_oneCluster (hn : 1 ≤ n) : (oneCluster n).parts.card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨(oneCluster n).part ⟨0, hn⟩, Finset.eq_singleton_iff_unique_mem.2
    ⟨part_mem_parts _ _, fun C hC => ?_⟩⟩
  obtain ⟨i, rfl⟩ := exists_part_eq hC
  exact sameCluster_iff_part_eq.1 sameCluster_oneCluster

/-- A partition other than `oneCluster` has two points in different clusters. -/
theorem exists_not_sameCluster {Γ : Partition n} (h : Γ ≠ oneCluster n) :
    ∃ i j, ¬ SameCluster Γ i j := by
  by_contra! H
  exact h (eq_of_sameCluster_iff fun i j => iff_of_true (H i j) sameCluster_oneCluster)

/-- A partition in which consecutive points are in the same cluster has one cluster. -/
theorem eq_oneCluster_of_consecutive {Γ : Partition n}
    (h : ∀ i j : Fin n, i.val + 1 = j.val → SameCluster Γ i j) : Γ = oneCluster n := by
  have key : ∀ (m : ℕ) (i j : Fin n), i.val + m = j.val → SameCluster Γ i j := by
    intro m
    induction m with
    | zero => exact fun i j hij => Fin.ext hij ▸ SameCluster.refl _ _
    | succ m ih =>
      intro i j hij
      have hlt := j.isLt
      exact (ih i ⟨i.val + m, by omega⟩ rfl).trans (h _ _ (by simp only; omega))
  refine eq_of_sameCluster_iff fun i j => iff_of_true ?_ sameCluster_oneCluster
  rcases le_total i.val j.val with hij | hij
  · exact key (j.val - i.val) i j (by omega)
  · exact (key (i.val - j.val) j i (by omega)).symm

theorem bot_ne_oneCluster (hn : 2 ≤ n) : (⊥ : Partition n) ≠ oneCluster n := fun h => by
  have := congrArg (fun Γ : Partition n => Γ.parts.card) h
  simp only [card_bot, card_oneCluster (one_le_two.trans hn)] at this
  omega

end Kleinberg2002
