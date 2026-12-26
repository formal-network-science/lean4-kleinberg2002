module

public import Kleinberg2002.Impossibility.Distances

/-! # Section 5: Refinement-Consistency

The relaxations of Consistency, and the analogue of Theorem 2.1 for Refinement-Consistency. The paper
states the analogue without a proof. The proof here is the argument that M. Ackerman, S. Ben-David and
D. Loker (*Towards Property-Based Classification of Clustering Paradigms*, NIPS 2010, Theorem 1) give for
outer-consistency, another relaxation of Consistency: if `f(d₀)` is the partition into single points,
every distance function `d` has a multiple `α · d` that is at least `d₀` between any two points, so
`f(α · d)` is a refinement of the partition into single points, and `f` is constant. It also gives a
short proof of Theorem 2.1, `theorem2_1_of_refinementConsistent`, without the antichains of Theorem 3.1;
the paper's proof is `theorem2_1`. -/

@[expose] public section

namespace Kleinberg2002

open DistanceFunction

variable {n : ℕ} {f : ClusteringFunction n}

/-- **Section 5** (`rem:relaxation`). Refinement-Consistency is a relaxation of Consistency. -/
theorem Consistent.refinementConsistent (h : Consistent f) : RefinementConsistent f :=
  fun d d' hd => (h d d' hd).le

/-- **Section 5** (`rem:further-relaxation`). The weaker variant is a relaxation of
Refinement-Consistency. -/
theorem RefinementConsistent.weaklyConsistent (h : RefinementConsistent f) : WeaklyConsistent f :=
  fun d d' hd => Or.inl (h d d' hd)

/-- Refinement-Consistency on the class `𝒟`. -/
def RefinementConsistentOn (𝒟 : Set (DistanceFunction n)) (f : ClusteringFunction n) : Prop :=
  ∀ d ∈ 𝒟, ∀ d' ∈ 𝒟, IsTransformation (f d) d d' → f d' ≤ f d

theorem RefinementConsistent.on (h : RefinementConsistent f) (𝒟 : Set (DistanceFunction n)) :
    RefinementConsistentOn 𝒟 f := fun d _ d' _ => h d d'

/-- The impossibility on every class of distance functions that is closed under scaling. -/
theorem refinementConsistentOn_impossibility (hn : 2 ≤ n) {𝒟 : Set (DistanceFunction n)}
    (hscale : ∀ d ∈ 𝒟, ∀ (α : ℝ) (hα : 0 < α), d.scale α hα ∈ 𝒟) :
    ¬ (ScaleInvariantOn 𝒟 f ∧ RichOn 𝒟 f ∧ RefinementConsistentOn 𝒟 f) := by
  rintro ⟨hs, hr, hc⟩
  obtain ⟨d₀, hd₀, h₀⟩ : (⊥ : Partition n) ∈ f '' 𝒟 := hr ▸ Set.mem_univ _
  have hconst : ∀ d ∈ 𝒟, f d = ⊥ := by
    intro d hd
    obtain ⟨_, b, -, -, -, hb⟩ := exists_bounds d₀ ⊥
    obtain ⟨a, _, ha, -, hle, -⟩ := exists_bounds d (⊤ : Partition n)
    -- `α a ≥ b`
    have hα : 0 < max b 1 / a := div_pos (lt_max_of_lt_right one_pos) ha
    have htrans : IsTransformation (f d₀) d₀ (d.scale _ hα) := by
      rw [h₀]
      constructor
      · intro i j hij
        rw [sameCluster_bot.1 hij, DistanceFunction.dist_self, DistanceFunction.dist_self]
      · intro i j hij
        have hne : i ≠ j := fun h => hij (sameCluster_bot.2 h)
        calc d₀.dist i j ≤ max b 1 := (hb i j hij).trans (le_max_left _ _)
          _ = max b 1 / a * a := by field_simp
          _ ≤ max b 1 / a * d.dist i j :=
            mul_le_mul_of_nonneg_left (hle i j hne sameCluster_top) hα.le
    have h1 := hc d₀ hd₀ _ (hscale d hd _ hα) htrans
    rw [h₀, le_bot_iff] at h1
    rw [← hs d hd _ hα (hscale d hd _ hα), h1]
  obtain ⟨d, hd, h⟩ : (⊤ : Partition n) ∈ f '' 𝒟 := hr ▸ Set.mem_univ _
  exact bot_ne_top_of_two_le hn ((hconst d hd).symm.trans h)

/-- **Section 5** (`thm:refinement`). There is no clustering function on `n ≥ 2` points that satisfies
Scale-Invariance, Richness and Refinement-Consistency. -/
theorem refinementConsistent_impossibility (hn : 2 ≤ n) (f : ClusteringFunction n) :
    ¬ (ScaleInvariant f ∧ Rich f ∧ RefinementConsistent f) := by
  rintro ⟨hs, hr, hc⟩
  exact refinementConsistentOn_impossibility (𝒟 := Set.univ) hn (fun _ _ _ _ => trivial)
    ⟨hs.on _, by rwa [RichOn, Set.image_univ], hc.on _⟩

/-- Theorem 2.1 by another argument than the paper's, that of Ackerman, Ben-David and Loker (2010), which
does not use Theorem 3.1. -/
theorem theorem2_1_of_refinementConsistent (hn : 2 ≤ n) (f : ClusteringFunction n) :
    ¬ (ScaleInvariant f ∧ Rich f ∧ Consistent f) := fun ⟨hs, hr, hc⟩ =>
  refinementConsistent_impossibility hn f ⟨hs, hr, hc.refinementConsistent⟩

/-- **Section 5** (`thm:refinement-metric`). The same for clustering functions defined on the metrics. -/
theorem refinementConsistent_impossibility_metric (hn : 2 ≤ n) (f : ClusteringFunction n) :
    ¬ (ScaleInvariantOn {d | d.IsMetric} f ∧ RichOn {d | d.IsMetric} f ∧
      RefinementConsistentOn {d | d.IsMetric} f) :=
  refinementConsistentOn_impossibility hn fun _ hd α hα => IsMetric.scale hd α hα

end Kleinberg2002
