module

public import Kleinberg2002.CentroidBased.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # The two distance functions of the proof of Theorem 4.1

The points are divided into a set `X` of `n - k` points, a set `Y` of two points and `k - 2` single
points far from all others. For `k = 2` this is the paper's construction, with `γ m = 2`. The distance
is `r` in `X`, `ε < r` in `Y`, and `q = r + δ > r` between `X` and `Y`. For the second distance function,
`X` is divided into two halves, and the distance within each half is reduced to `ε`. The paper takes
halves of equal size; when `n - k` is odd, their sizes differ by one here. -/

@[expose] public section

namespace Kleinberg2002

open scoped NNReal

variable {n : ℕ}

/-- The block of a point: `0` for `X`, the points `i ≥ k`; `1` for `Y`, the points `k - 2` and `k - 1`; and a
block of its own for each point before. -/
def block (k : ℕ) (i : Fin n) : ℕ := if i.val < k - 2 then i.val + 2 else if i.val < k then 1 else 0

/-- Among the points of `X`, those of its first half. -/
def InFirstHalf (k : ℕ) (i : Fin n) : Prop := i.val < k + (n - k) / 2

open Classical in
/-- The distance function with the distances `ρ` within each half of `X`, `r` between its halves, `ε` in
`Y`, `q` between `X` and `Y`, and `R` from the far points. -/
noncomputable def centroidDist (n k : ℕ) (ρ r ε q R : ℝ≥0) (hρ : 0 < ρ) (hr : 0 < r) (hε : 0 < ε)
    (hq : 0 < q) (hR : 0 < R) : DistanceFunction n where
  dist i j := if i = j then 0 else if block k i = block k j then
      if block k i = 0 then if InFirstHalf k i ↔ InFirstHalf k j then ρ else r else ε
    else if block k i ≤ 1 ∧ block k j ≤ 1 then q else R
  nonneg i j := by split_ifs <;> positivity
  eq_zero_iff i j := by
    split_ifs with h <;> simp [h, hρ.ne', hr.ne', hε.ne', hq.ne', hR.ne']
  symm i j := by
    by_cases h : block k i = block k j
    · simp only [eq_comm (a := i), h, iff_comm (a := InFirstHalf k i)]
    · simp only [eq_comm (a := i), h, Ne.symm h, and_comm (a := block k i ≤ 1), ite_false]

section Dist

variable {k : ℕ} {ρ r ε q R : ℝ≥0} {hρ : 0 < ρ} {hr : 0 < r} {hε : 0 < ε} {hq : 0 < q} {hR : 0 < R}
  {i j : Fin n}

local notation "D" => centroidDist n k ρ r ε q R hρ hr hε hq hR

theorem centroidDist_le_of_block_eq (hρr : ρ ≤ r) (hεr : ε ≤ r) (h : block k i = block k j) :
    (D).dist i j ≤ r := by
  have h1 : (ρ : ℝ) ≤ r := NNReal.coe_le_coe.2 hρr
  have h2 : (ε : ℝ) ≤ r := NNReal.coe_le_coe.2 hεr
  simp only [centroidDist, h, ite_true]
  split_ifs <;> first | exact r.coe_nonneg | assumption | exact le_rfl

theorem le_centroidDist_of_block_ne (hqR : q ≤ R) (h : block k i ≠ block k j) : q ≤ (D).dist i j := by
  have h1 : (q : ℝ) ≤ R := NNReal.coe_le_coe.2 hqR
  have hij : i ≠ j := fun e => h (e ▸ rfl)
  simp only [centroidDist, h, hij, ite_false]
  split_ifs
  exacts [le_rfl, h1]

theorem centroidDist_Y (hij : i ≠ j) (hi : block k i = 1) (hj : block k j = 1) :
    (D).dist i j = ε := by
  simp [centroidDist, hij, hi, hj]

theorem centroidDist_XY (hi : block k i = 1) (hj : block k j = 0) : (D).dist i j = q := by
  have hij : i ≠ j := fun e => by simp [e, hj] at hi
  simp [centroidDist, hij, hi, hj]

theorem centroidDist_halves (hi : block k i = 0) (hj : block k j = 0)
    (h : ¬ (InFirstHalf k i ↔ InFirstHalf k j)) : (D).dist i j = r := by
  have hij : i ≠ j := fun e => h (e ▸ Iff.rfl)
  simp [centroidDist, hij, hi, hj, h]

theorem centroidDist_half_le (hi : block k i = 0) (hj : block k j = 0)
    (h : InFirstHalf k i ↔ InFirstHalf k j) : (D).dist i j ≤ ρ := by
  by_cases hij : i = j
  · simp [hij]
  · simp [centroidDist, hij, hi, hj, h]

theorem block_eq_of_two_le (h2 : 2 ≤ block k i) (h : block k i = block k j) : i = j := by
  apply Fin.ext
  simp only [block] at h h2
  split_ifs at h h2 <;> omega

theorem centroidDist_far (hij : i ≠ j) (hi : 2 ≤ block k i) : (D).dist i j = R := by
  have h : block k i ≠ block k j := fun h => hij (block_eq_of_two_le hi h)
  have h' : ¬ (block k i ≤ 1 ∧ block k j ≤ 1) := fun h => by omega
  simp only [centroidDist, hij, h, h', ite_false]

theorem centroidDist_isMetric (hρr : ρ ≤ r) (hrq : r ≤ q) (hqR : q ≤ R) (hεr : ε ≤ r) :
    (D).IsMetric := by
  have h1 : (ρ : ℝ) ≤ r := NNReal.coe_le_coe.2 hρr
  have h2 : (r : ℝ) ≤ q := NNReal.coe_le_coe.2 hrq
  have h3 : (q : ℝ) ≤ R := NNReal.coe_le_coe.2 hqR
  have h4 : (ε : ℝ) ≤ r := NNReal.coe_le_coe.2 hεr
  refine DistanceFunction.isMetric_of_ultra fun i j l => ?_
  by_cases hij : i = j
  · subst hij; simp
  by_cases hjl : j = l
  · subst hjl; simp
  by_cases hil : i = l
  · subst hil; simp [(D).nonneg i j]
  rw [le_max_iff]
  -- the cases by the blocks of the three points
  by_cases e1 : block k i = block k j
  · by_cases e2 : block k j = block k l
    · have e3 := e1.trans e2
      simp only [centroidDist, hij, hjl, hil, e1, e2, ite_true, ite_false]
      split_ifs <;> first
        | (left; linarith)
        | (right; linarith)
        | (exfalso; tauto)
    · right
      simp only [centroidDist, hjl, hil, e2, e1, ite_false]
      exact le_rfl
  · by_cases e2 : block k j = block k l
    · left
      simp only [centroidDist, hij, hil, e1, ← e2, ite_false]
      exact le_rfl
    · by_cases e3 : block k i = block k l
      · left
        exact (centroidDist_le_of_block_eq hρr hεr e3).trans
          (h2.trans (le_centroidDist_of_block_ne hqR e1))
      · simp only [centroidDist, hij, hjl, hil, e1, e2, e3, ite_false]
        split_ifs <;> first
          | (left; linarith)
          | (right; linarith)
          | (exfalso; omega)

end Dist

/-- For the partition into blocks, reducing the distances within the halves of `X` is a
transformation. -/
theorem isTransformation_centroidDist {k : ℕ} {ρ r ε q R : ℝ≥0} {hρ : 0 < ρ} {hr : 0 < r} {hε : 0 < ε}
    {hq : 0 < q} {hR : 0 < R} (hρr : ρ ≤ r) {Γ : Partition n}
    (hΓ : ∀ i j, SameCluster Γ i j ↔ block k i = block k j) :
    IsTransformation Γ (centroidDist n k r r ε q R hr hr hε hq hR)
      (centroidDist n k ρ r ε q R hρ hr hε hq hR) := by
  have h1 : (ρ : ℝ) ≤ r := NNReal.coe_le_coe.2 hρr
  constructor
  · intro i j hij
    rw [hΓ] at hij
    simp only [centroidDist, hij, ite_true, ite_self]
    split_ifs <;> first | exact le_rfl | exact h1
  · intro i j hij
    rw [hΓ] at hij
    simp only [centroidDist, hij, ite_false]
    exact le_rfl

/-- The constants of the proof: `g(r) > g(0)`, `ε` close to `0`, `q > r` close to `r`, and `R` large. -/
theorem exists_constants {g : ℝ≥0 → ℝ≥0} (hg : Continuous g) (hmono : Monotone g)
    (hunb : ¬ BddAbove (Set.range g)) (hn : 3 ≤ n) :
    ∃ r ε q R : ℝ≥0, 0 < ε ∧ ε < r ∧ r < q ∧ q ≤ R ∧ g ε < g r ∧ (n : ℝ) * g r < g R ∧
      2 * (g q : ℝ) + (n - 2) * g ε < 3 * g r + (n - 3) * g 0 := by
  have hunb' : ∀ M : ℝ≥0, ∃ x, M < g x := fun M => by
    by_contra! H
    exact hunb ⟨M, by rintro _ ⟨x, rfl⟩; exact H x⟩
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨r, hr⟩ := hunb' (g 0)
  have hr0 : 0 < r := pos_iff_ne_zero.2 fun h => by simp [h] at hr
  have ha : (0 : ℝ) < g r - g 0 := sub_pos.2 (NNReal.coe_lt_coe.2 hr)
  have hG : Continuous fun x => (g x : ℝ) := NNReal.continuous_coe.comp hg
  obtain ⟨ε, ⟨hε, hεr⟩, hε0⟩ : ∃ ε : ℝ≥0, ((g ε : ℝ) < g 0 + (g r - g 0) / (2 * n) ∧ ε < r) ∧
      0 < ε := by
    have h1 : ∀ᶠ x in nhdsWithin (0 : ℝ≥0) (Set.Ioi 0),
        (g x : ℝ) < g 0 + (g r - g 0) / (2 * n) ∧ x < r :=
      nhdsWithin_le_nhds ((hG.continuousAt.eventually_lt_const
        (lt_add_of_pos_right _ (by positivity))).and (Iio_mem_nhds hr0))
    exact (h1.and self_mem_nhdsWithin).exists
  obtain ⟨q, hq, hrq⟩ : ∃ q : ℝ≥0, (g q : ℝ) < g r + (g r - g 0) / 4 ∧ r < q := by
    have h1 : ∀ᶠ x in nhdsWithin r (Set.Ioi r), (g x : ℝ) < g r + (g r - g 0) / 4 :=
      nhdsWithin_le_nhds (hG.continuousAt.eventually_lt_const
        (lt_add_of_pos_right _ (by positivity)))
    exact (h1.and self_mem_nhdsWithin).exists
  obtain ⟨R, hR⟩ := hunb' (n * g r)
  have hεn : (n - 2) * (g ε : ℝ) ≤ (n - 2) * (g 0 + (g r - g 0) / (2 * n)) :=
    mul_le_mul_of_nonneg_left hε.le (by linarith)
  have hhalf : ((n : ℝ) - 2) * ((g r - g 0) / (2 * n)) ≤ (g r - g 0) / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  refine ⟨r, ε, q, max R q, hε0, hεr, hrq, le_max_right _ _, ?_, ?_, by linarith⟩
  · rw [← NNReal.coe_lt_coe]
    have : (g r - g 0 : ℝ) / (2 * n) < g r - g 0 := div_lt_self ha (by linarith)
    linarith
  · have h1 : (n * g r : ℝ≥0) < g (max R q) := hR.trans_le (hmono (le_max_left _ _))
    exact_mod_cast NNReal.coe_lt_coe.2 h1

end Kleinberg2002
