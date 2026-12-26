module

public import Kleinberg2002.Impossibility.Distances
public import Mathlib.Order.PiLex

/-! # The `A`-sum-of-pairs clustering function

The function that minimizes the sum of the distances within clusters over an antichain `A` of
partitions, with ties broken lexicographically. It is scale-invariant and consistent, and its range is
`A`. -/

@[expose] public section

namespace Kleinberg2002

open DistanceFunction

variable {n : ℕ}

open Classical in
/-- The pairs `i < j` of points in the same cluster of `Γ`. -/
noncomputable def samePairs (Γ : Partition n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧ SameCluster Γ e.1 e.2

theorem mem_samePairs {Γ : Partition n} {e : Fin n × Fin n} :
    e ∈ samePairs Γ ↔ e.1 < e.2 ∧ SameCluster Γ e.1 e.2 := by
  simp [samePairs]

/-- The objective function `Φ_d(Γ)`: the sum of the distances between all pairs of points in the same
cluster of `Γ`. -/
noncomputable def pairSum (d : DistanceFunction n) (Γ : Partition n) : ℝ :=
  ∑ e ∈ samePairs Γ, d.dist e.1 e.2

/-- The word of a partition: the `i`-th letter is the least point of the cluster of `i`. Ties between
partitions are broken by the lexicographic order of their words. -/
def word (Γ : Partition n) : Lex (Fin n → Fin n) := toLex (leastPoint Γ)

theorem word_injective : Function.Injective (word (n := n)) := fun Γ Γ' h =>
  eq_of_sameCluster_iff fun i j => by
    have h' : leastPoint Γ = leastPoint Γ' := toLex.injective h
    rw [← leastPoint_eq_iff, ← leastPoint_eq_iff, h']

/-- The key that the `A`-sum-of-pairs function minimizes: the objective function, then the word. -/
noncomputable def pairSumKey (d : DistanceFunction n) (Γ : Partition n) : ℝ ×ₗ Lex (Fin n → Fin n) :=
  toLex (pairSum d Γ, word Γ)

theorem pairSumKey_le_iff {d : DistanceFunction n} {Γ Γ' : Partition n} :
    pairSumKey d Γ ≤ pairSumKey d Γ' ↔
      pairSum d Γ < pairSum d Γ' ∨ pairSum d Γ = pairSum d Γ' ∧ word Γ ≤ word Γ' := by
  simp [pairSumKey, Prod.Lex.toLex_le_toLex]

/-- The `A`-sum-of-pairs function: the partition in `A` that minimizes the sum of all distances between
pairs of points in the same cluster, ties broken lexicographically. -/
noncomputable def sumOfPairs (A : Set (Partition n)) (hne : A.Nonempty) : ClusteringFunction n :=
  fun d => (Set.exists_min_image A (pairSumKey d) A.toFinite hne).choose

variable {A : Set (Partition n)} {hne : A.Nonempty}

theorem sumOfPairs_mem (d : DistanceFunction n) : sumOfPairs A hne d ∈ A :=
  (Set.exists_min_image A (pairSumKey d) A.toFinite hne).choose_spec.1

theorem sumOfPairs_le (d : DistanceFunction n) {Γ : Partition n} (hΓ : Γ ∈ A) :
    pairSumKey d (sumOfPairs A hne d) ≤ pairSumKey d Γ :=
  (Set.exists_min_image A (pairSumKey d) A.toFinite hne).choose_spec.2 Γ hΓ

theorem sumOfPairs_eq {d : DistanceFunction n} {Γ : Partition n} (hΓ : Γ ∈ A)
    (h : ∀ Γ' ∈ A, pairSumKey d Γ ≤ pairSumKey d Γ') : sumOfPairs A hne d = Γ := by
  have heq := le_antisymm (sumOfPairs_le (hne := hne) d hΓ) (h _ (sumOfPairs_mem d))
  exact word_injective (congrArg (fun w => (ofLex w).2) heq)

/-- `Φ_{α · d}(Γ) = α Φ_d(Γ)`. -/
theorem pairSum_scale (d : DistanceFunction n) (α : ℝ) (hα : 0 < α) (Γ : Partition n) :
    pairSum (d.scale α hα) Γ = α * pairSum d Γ := by
  simp only [pairSum, scale_dist, Finset.mul_sum]

theorem scaleInvariant_sumOfPairs : ScaleInvariant (sumOfPairs A hne) := fun d α hα => by
  refine sumOfPairs_eq (sumOfPairs_mem d) fun Γ hΓ => ?_
  have h := sumOfPairs_le (hne := hne) d hΓ
  rw [pairSumKey_le_iff] at h ⊢
  simpa only [pairSum_scale, mul_lt_mul_iff_right₀ hα, mul_right_inj' hα.ne'] using h

/-- **Proof of Theorem 3.2** (`clm:delta`). If `d'` is a `Γ`-transformation of `d`, the change
`Δ(Γ') = Φ_d(Γ') - Φ_{d'}(Γ')` of the objective function is largest for `Γ' = Γ`. -/
theorem pairSum_sub_le {d d' : DistanceFunction n} {Γ : Partition n} (h : IsTransformation Γ d d')
    (Γ' : Partition n) : pairSum d Γ' - pairSum d' Γ' ≤ pairSum d Γ - pairSum d' Γ := by
  classical
  simp only [pairSum, ← Finset.sum_sub_distrib]
  calc ∑ e ∈ samePairs Γ', (d.dist e.1 e.2 - d'.dist e.1 e.2)
      = ∑ e ∈ samePairs Γ' with SameCluster Γ e.1 e.2, (d.dist e.1 e.2 - d'.dist e.1 e.2) +
          ∑ e ∈ samePairs Γ' with ¬ SameCluster Γ e.1 e.2, (d.dist e.1 e.2 - d'.dist e.1 e.2) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ ∑ e ∈ samePairs Γ' with SameCluster Γ e.1 e.2, (d.dist e.1 e.2 - d'.dist e.1 e.2) :=
        add_le_of_nonpos_right (Finset.sum_nonpos fun e he =>
          sub_nonpos.2 (h.2 _ _ (Finset.mem_filter.1 he).2))
    _ ≤ ∑ e ∈ samePairs Γ, (d.dist e.1 e.2 - d'.dist e.1 e.2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e he _ => ?_
        · rw [Finset.mem_filter, mem_samePairs] at he
          exact mem_samePairs.2 ⟨he.1.1, he.2⟩
        · exact sub_nonneg.2 (h.1 _ _ (mem_samePairs.1 he).2)

theorem consistent_sumOfPairs : Consistent (sumOfPairs A hne) := fun d d' hd => by
  refine sumOfPairs_eq (sumOfPairs_mem d) fun Γ hΓ => ?_
  have h := sumOfPairs_le (hne := hne) d hΓ
  have hΔ := pairSum_sub_le hd Γ
  rw [pairSumKey_le_iff] at h ⊢
  rcases h with h | ⟨h, hw⟩
  · exact Or.inl (by linarith)
  · rcases (show pairSum d' (sumOfPairs A hne d) ≤ pairSum d' Γ by linarith).lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', hw⟩

/-- **Proof of Theorem 3.2** (`clm:range`). When `A` is an antichain, each `Γ ∈ A` is the output for a
metric: the distances are smaller than `n⁻³` within the clusters of `Γ` and `1` between them, so that
`Φ_d(Γ') < 1` only for the refinements `Γ'` of `Γ`. -/
theorem exists_isMetric_sumOfPairs_eq (hA : IsAntichain (· ≤ ·) A) {Γ : Partition n} (hΓ : Γ ∈ A) :
    ∃ d : DistanceFunction n, d.IsMetric ∧ sumOfPairs A hne d = Γ := by
  set ε : ℝ := 1 / (n + 1) ^ 3 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hsmall : pairSum (twoLevel Γ ε 1 hε0 one_pos) Γ < 1 := by
    have h1 : pairSum (twoLevel Γ ε 1 hε0 one_pos) Γ ≤ (samePairs Γ).card • ε :=
      Finset.sum_le_card_nsmul _ _ _ fun e he => twoLevel_le_of_same _ _ (mem_samePairs.1 he).2
    have h2 : ((samePairs Γ).card : ℝ) ≤ n * n := by
      have : (samePairs Γ).card ≤ n * n := by
        simpa using Finset.card_le_univ (samePairs Γ)
      exact_mod_cast this
    have h3 : (n : ℝ) * n * ε < 1 := by
      rw [hε, mul_one_div, div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [mul_nonneg this this, mul_nonneg (mul_nonneg this this) this]
    rw [nsmul_eq_mul] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_right h2 hε0.le)).trans_lt h3
  refine ⟨_, twoLevel_isMetric Γ hε0 one_pos hε1, ?_⟩
  -- only the refinements of `Γ` have a value smaller than `1`
  have hrefine : ∀ Γ', pairSum (twoLevel Γ ε 1 hε0 one_pos) Γ' < 1 → Γ' ≤ Γ := by
    intro Γ' h
    refine le_iff_sameCluster.2 fun i j hij => ?_
    by_contra hne
    have key : ∀ i j : Fin n, i < j → SameCluster Γ' i j → ¬ SameCluster Γ i j → False := by
      intro i j hlt hij hne
      have := Finset.single_le_sum
        (f := fun e : Fin n × Fin n => (twoLevel Γ ε 1 hε0 one_pos).dist e.1 e.2)
        (fun e _ => (twoLevel Γ ε 1 hε0 one_pos).nonneg e.1 e.2)
        (mem_samePairs.2 ⟨hlt, hij⟩ : (i, j) ∈ samePairs Γ')
      simp only [twoLevel_ne hε0 one_pos hne] at this
      exact absurd h this.not_gt
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · exact key i j hlt hij hne
    · exact hne (SameCluster.refl _ _)
    · exact key j i hlt hij.symm fun h => hne h.symm
  have hle := sumOfPairs_le (hne := hne) (twoLevel Γ ε 1 hε0 one_pos) hΓ
  have hle' : pairSum (twoLevel Γ ε 1 hε0 one_pos)
      (sumOfPairs A hne (twoLevel Γ ε 1 hε0 one_pos)) < 1 := by
    rw [pairSumKey_le_iff] at hle
    rcases hle with h | ⟨h, -⟩ <;> linarith
  exact hA.eq (sumOfPairs_mem _) hΓ (hrefine _ hle')

/-- **Theorem 3.2, the clustering function** (`rem:sum-of-pairs`). For an antichain `A`, the
`A`-sum-of-pairs function satisfies Scale-Invariance and Consistency, and its range is `A`. The case of a
single partition, which the paper sets aside as trivial, needs no separate argument. -/
theorem sumOfPairs_spec (hA : IsAntichain (· ≤ ·) A) (hne : A.Nonempty) :
    ScaleInvariant (sumOfPairs A hne) ∧ Consistent (sumOfPairs A hne) ∧
      Set.range (sumOfPairs A hne) = A := by
  refine ⟨scaleInvariant_sumOfPairs, consistent_sumOfPairs, Set.Subset.antisymm ?_ fun Γ hΓ => ?_⟩
  · rintro _ ⟨d, rfl⟩
    exact sumOfPairs_mem d
  · obtain ⟨d, -, hd⟩ := exists_isMetric_sumOfPairs_eq (hne := hne) hA hΓ
    exact ⟨d, hd⟩

/-- **Proof of Theorem 3.2** (`rem:all-partitions`). Over all partitions, the objective function is
minimized by the partition in which each point forms its own cluster, and by no other. -/
theorem pairSum_bot_lt (d : DistanceFunction n) {Γ : Partition n} (hΓ : Γ ≠ ⊥) :
    pairSum d ⊥ < pairSum d Γ := by
  have h0 : pairSum d ⊥ = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    obtain ⟨h1, h2⟩ := mem_samePairs.1 he
    exact absurd (sameCluster_bot.1 h2) h1.ne
  rw [h0]
  refine Finset.sum_pos (fun e he => d.dist_pos (mem_samePairs.1 he).1.ne) ?_
  obtain ⟨i, j, hne, hij⟩ := exists_sameCluster_of_ne_bot hΓ
  rcases hne.lt_or_gt with h | h
  exacts [⟨(i, j), mem_samePairs.2 ⟨h, hij⟩⟩, ⟨(j, i), mem_samePairs.2 ⟨h, hij.symm⟩⟩]

end Kleinberg2002
