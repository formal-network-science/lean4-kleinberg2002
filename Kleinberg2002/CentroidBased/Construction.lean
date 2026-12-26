module

public import Kleinberg2002.CentroidBased.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # The two distance functions of the proof of Theorem 4.1

The points are divided into a set `X` of `n - k + 1` points, a set `Y` of one point, and `k - 2` single
points far from all others. For `k = 2` this is the paper's construction with `γ m = 1`: as `Y` has one
point, the distance `ε` within `Y` does not occur. The distance is `r` in `X`, and `q = r + δ > r` between
`X` and `Y`. For the second distance function, `X` is divided into two halves, and the distance within
each half is reduced to `ρ`, the paper's `r'`. The paper takes halves of equal size; when `X` has an odd
number of points, their sizes differ by one here. -/

@[expose] public section

namespace Kleinberg2002

open scoped NNReal

variable {n : ℕ}

/-- The block of a point: `0` for `X`, the points from the `k`-th on, `1` for the point of `Y`, which is the
first, and a block of its own for each of the far points between them. -/
def block (k : ℕ) (i : Fin n) : ℕ := if i.val < k - 1 then i.val + 1 else 0

/-- Among the points of `X`, those of its first half. -/
def InFirstHalf (k : ℕ) (i : Fin n) : Prop := i.val < k - 1 + (n - k + 1) / 2

open Classical in
/-- The distance function with the distances `ρ` within each half of `X`, `r` between its halves, `q`
between `X` and `Y`, and `R` from the far points. -/
noncomputable def centroidDist (n k : ℕ) (ρ r q R : ℝ≥0) (hρ : 0 < ρ) (hr : 0 < r) (hq : 0 < q)
    (hR : 0 < R) : DistanceFunction n where
  dist i j := if i = j then 0 else if block k i = block k j then
      if InFirstHalf k i ↔ InFirstHalf k j then ρ else r
    else if block k i ≤ 1 ∧ block k j ≤ 1 then q else R
  nonneg i j := by split_ifs <;> positivity
  eq_zero_iff i j := by
    split_ifs with h <;> simp [h, hρ.ne', hr.ne', hq.ne', hR.ne']
  symm i j := by
    by_cases h : block k i = block k j
    · simp only [eq_comm (a := i), h, iff_comm (a := InFirstHalf k i)]
    · simp only [eq_comm (a := i), h, Ne.symm h, and_comm (a := block k i ≤ 1), ite_false]

theorem eq_of_block_eq {k : ℕ} {i j : Fin n} (hi : block k i ≠ 0) (h : block k i = block k j) :
    i = j := by
  apply Fin.ext
  simp only [block] at h hi
  split_ifs at h hi <;> omega

section Dist

variable {k : ℕ} {ρ r q R : ℝ≥0} {hρ : 0 < ρ} {hr : 0 < r} {hq : 0 < q} {hR : 0 < R} {i j : Fin n}

local notation "D" => centroidDist n k ρ r q R hρ hr hq hR

theorem centroidDist_le_of_block_eq (hρr : ρ ≤ r) (h : block k i = block k j) :
    (D).dist i j ≤ r := by
  have h1 : (ρ : ℝ) ≤ r := NNReal.coe_le_coe.2 hρr
  simp only [centroidDist, h, ite_true]
  split_ifs <;> first | exact r.coe_nonneg | assumption | exact le_rfl

theorem le_centroidDist_of_block_ne (hqR : q ≤ R) (h : block k i ≠ block k j) : q ≤ (D).dist i j := by
  have h1 : (q : ℝ) ≤ R := NNReal.coe_le_coe.2 hqR
  have hij : i ≠ j := fun e => h (e ▸ rfl)
  simp only [centroidDist, h, hij, ite_false]
  split_ifs
  exacts [le_rfl, h1]

theorem le_centroidDist (hρr : ρ ≤ r) (hrq : r ≤ q) (hqR : q ≤ R) (hij : i ≠ j) :
    ρ ≤ (D).dist i j := by
  by_cases h : block k i = block k j
  · have h1 : (ρ : ℝ) ≤ r := NNReal.coe_le_coe.2 hρr
    simp only [centroidDist, hij, h, ite_true, ite_false]
    split_ifs
    exacts [le_rfl, h1]
  · exact (NNReal.coe_le_coe.2 (hρr.trans hrq)).trans (le_centroidDist_of_block_ne hqR h)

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

theorem centroidDist_far (hij : i ≠ j) (hi : 2 ≤ block k i) : (D).dist i j = R := by
  have h : block k i ≠ block k j := fun h => hij (eq_of_block_eq (by omega) h)
  have h' : ¬ (block k i ≤ 1 ∧ block k j ≤ 1) := fun h => by omega
  simp only [centroidDist, hij, h, h', ite_false]

theorem centroidDist_isMetric (hρr : ρ ≤ r) (hrq : r ≤ q) (hqR : q ≤ R) : (D).IsMetric := by
  have h1 : (ρ : ℝ) ≤ r := NNReal.coe_le_coe.2 hρr
  have h2 : (r : ℝ) ≤ q := NNReal.coe_le_coe.2 hrq
  have h3 : (q : ℝ) ≤ R := NNReal.coe_le_coe.2 hqR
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
        exact (centroidDist_le_of_block_eq hρr e3).trans
          (h2.trans (le_centroidDist_of_block_ne hqR e1))
      · simp only [centroidDist, hij, hjl, hil, e1, e2, e3, ite_false]
        split_ifs <;> first
          | (left; linarith)
          | (right; linarith)
          | (exfalso; omega)

end Dist

/-- For the partition into blocks, reducing the distances within the halves of `X` is a
transformation. -/
theorem isTransformation_centroidDist {k : ℕ} {ρ r q R : ℝ≥0} {hρ : 0 < ρ} {hr : 0 < r} {hq : 0 < q}
    {hR : 0 < R} (hρr : ρ ≤ r) {Γ : Partition n}
    (hΓ : ∀ i j, SameCluster Γ i j ↔ block k i = block k j) :
    IsTransformation Γ (centroidDist n k r r q R hr hr hq hR) (centroidDist n k ρ r q R hρ hr hq hR) := by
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

/-- The constants of the proof. The distance `r` is the largest with `g(r) = g(0) + 1`, so that `g` is
larger than `g(r)` just after `r`; `ρ` is close to `0`, `q > r` close to `r`, and `R` large. -/
theorem exists_constants {g : ℝ≥0 → ℝ≥0} (hg : Continuous g) (hmono : Monotone g)
    (hunb : ¬ BddAbove (Set.range g)) (n : ℕ) :
    ∃ ρ r q R : ℝ≥0, 0 < ρ ∧ ρ < r ∧ r < q ∧ q ≤ R ∧ g r < g q ∧ g ρ + g q < 2 * g r ∧
      n * g q < g R := by
  have hunb' : ∀ M : ℝ≥0, ∃ x, M < g x := fun M => by
    by_contra! H
    exact hunb ⟨M, by rintro _ ⟨x, rfl⟩; exact H x⟩
  obtain ⟨M, hM⟩ := hunb' (g 0 + 1)
  have hbdd : BddAbove {x | g x ≤ g 0 + 1} :=
    ⟨M, fun x hx => le_of_not_ge fun h => (hM.trans_le (hmono h)).not_ge hx⟩
  have hmem : sSup {x | g x ≤ g 0 + 1} ∈ {x | g x ≤ g 0 + 1} :=
    (isClosed_le hg continuous_const).csSup_mem ⟨0, by simp⟩ hbdd
  set r := sSup {x | g x ≤ g 0 + 1} with hr
  have hafter : ∀ x, r < x → g 0 + 1 < g x := fun x hx =>
    lt_of_not_ge fun h => (le_csSup hbdd h).not_gt hx
  have hgr : g r = g 0 + 1 := by
    refine le_antisymm hmem (ge_of_tendsto (hg.continuousWithinAt (s := Set.Ioi r)).tendsto ?_)
    exact eventually_mem_nhdsWithin.mono fun x hx => (hafter x hx).le
  have hr0 : 0 < r := pos_iff_ne_zero.2 fun h => by simp [h] at hgr
  have half : (0 : ℝ≥0) < 1 / 2 := by positivity
  obtain ⟨ρ, ⟨hgρ, hρr⟩, hρ0⟩ : ∃ ρ : ℝ≥0, (g ρ < g 0 + 1 / 2 ∧ ρ < r) ∧ 0 < ρ := by
    have h1 : ∀ᶠ x in nhdsWithin (0 : ℝ≥0) (Set.Ioi 0), g x < g 0 + 1 / 2 ∧ x < r :=
      nhdsWithin_le_nhds ((hg.continuousAt.eventually_lt_const
        (lt_add_of_pos_right _ half)).and (Iio_mem_nhds hr0))
    exact (h1.and self_mem_nhdsWithin).exists
  obtain ⟨q, hgq, hrq⟩ : ∃ q : ℝ≥0, g q < g r + 1 / 2 ∧ r < q := by
    have h1 : ∀ᶠ x in nhdsWithin r (Set.Ioi r), g x < g r + 1 / 2 :=
      nhdsWithin_le_nhds (hg.continuousAt.eventually_lt_const (lt_add_of_pos_right _ half))
    exact (h1.and self_mem_nhdsWithin).exists
  obtain ⟨R, hR⟩ := hunb' (n * g q)
  refine ⟨ρ, r, q, max R q, hρ0, hρr, hrq, le_max_right _ _, hgr ▸ hafter q hrq, ?_,
    hR.trans_le (hmono (le_max_left _ _))⟩
  rw [hgr] at hgq ⊢
  rw [← NNReal.coe_lt_coe] at hgρ hgq ⊢
  push_cast at hgρ hgq ⊢
  linarith

end Kleinberg2002
