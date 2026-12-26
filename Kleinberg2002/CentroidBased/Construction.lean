module

public import Kleinberg2002.Basic.Data.Fintype.Fin
public import Kleinberg2002.CentroidBased.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # The two distance functions of the proof of Theorem 4.1

The points are divided into a set `X` of `m` points, a set `Y` of `s` points, and `k - 2` single points
far from all others. The paper describes `k = 2`, where there are no far points, and writes `γ m` for `s`.
The distance is `r` in `X`, `ε < r` in `Y`, and `q = r + δ > r` between `X` and `Y`. For the second distance
function, `X` is divided into two halves, and the distance within each half is reduced to `ρ`, the paper's
`r'`. The halves have equal size when `m` is even (`card_halves`). The proof takes `s = 1` or `s = 2`,
whichever makes `m` even. -/

@[expose] public section

namespace Kleinberg2002

open scoped NNReal

variable {n : ℕ}

/-! ### The blocks -/

/-- The block of a point. The first `k - 2` points are the far points, each a block of its own. The next `s`
are the block `1`, which is `Y`, and the others the block `0`, which is `X`. -/
def block (k s : ℕ) (i : Fin n) : ℕ :=
  if i.val < k - 2 then i.val + 2 else if i.val < k - 2 + s then 1 else 0

/-- Among the points of `X`, those of its first half. -/
def InFirstHalf (k s : ℕ) (i : Fin n) : Prop := i.val < k - 2 + s + (n - (k - 2 + s)) / 2

theorem block_eq_zero_iff {k s : ℕ} {i : Fin n} : block k s i = 0 ↔ k - 2 + s ≤ i.val := by
  simp only [block]; split_ifs <;> simp <;> omega

theorem block_eq_one_iff {k s : ℕ} {i : Fin n} :
    block k s i = 1 ↔ k - 2 ≤ i.val ∧ i.val < k - 2 + s := by
  simp only [block]; split_ifs <;> simp <;> omega

theorem two_le_block_iff {k s : ℕ} {i : Fin n} : 2 ≤ block k s i ↔ i.val < k - 2 := by
  simp only [block]; split_ifs <;> simp <;> omega

theorem eq_of_block_eq {k s : ℕ} {i j : Fin n} (hi : 2 ≤ block k s i) (h : block k s i = block k s j) :
    i = j := by
  apply Fin.ext
  simp only [block] at h hi
  split_ifs at h hi <;> omega

theorem card_X {k s : ℕ} :
    (Finset.univ.filter fun i : Fin n => block k s i = 0).card = n - (k - 2 + s) := by
  rw [← Fin.card_filter_val_Ico le_rfl]
  exact congrArg _ (Finset.filter_congr fun i _ => by rw [block_eq_zero_iff]; omega)

theorem card_Y {k s : ℕ} (h : k - 2 + s ≤ n) :
    (Finset.univ.filter fun i : Fin n => block k s i = 1).card = s := by
  rw [Finset.filter_congr fun i _ => block_eq_one_iff, Fin.card_filter_val_Ico h]
  omega

theorem card_far {k s : ℕ} (h : k - 2 ≤ n) :
    (Finset.univ.filter fun i : Fin n => 2 ≤ block k s i).card = k - 2 := by
  rw [← Nat.sub_zero (k - 2), ← Fin.card_filter_val_Ico h]
  exact congrArg _ (Finset.filter_congr fun i _ => by rw [two_le_block_iff]; omega)

open Classical in
/-- The two halves of `X` have equal size when `X` has an even number of points. -/
theorem card_halves {k s : ℕ} (h : Even (n - (k - 2 + s))) :
    (Finset.univ.filter fun i : Fin n => block k s i = 0 ∧ InFirstHalf k s i).card =
      (Finset.univ.filter fun i : Fin n => block k s i = 0 ∧ ¬ InFirstHalf k s i).card := by
  obtain ⟨m, hm⟩ := h
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [Finset.filter_false_of_mem, Finset.filter_false_of_mem] <;>
    · intro i _
      rw [block_eq_zero_iff]
      omega
  · have h1 : ∀ i : Fin n, block k s i = 0 ∧ InFirstHalf k s i ↔
        k - 2 + s ≤ i.val ∧ i.val < k - 2 + s + m := fun i => by
      rw [block_eq_zero_iff, InFirstHalf]; omega
    have h2 : ∀ i : Fin n, block k s i = 0 ∧ ¬ InFirstHalf k s i ↔
        k - 2 + s + m ≤ i.val ∧ i.val < n := fun i => by
      rw [block_eq_zero_iff, InFirstHalf]; omega
    simp only [h1, h2]
    rw [Fin.card_filter_val_Ico (by omega), Fin.card_filter_val_Ico le_rfl]
    omega

/-- A set of `k` points that contains the far points and two other points has no other element. -/
theorem mem_iff_of_far {k s : ℕ} (hk : 2 ≤ k) {T : Finset (Fin n)} (hT : T.card = k)
    (hfar : ∀ i, 2 ≤ block k s i → i ∈ T) {a b : Fin n} (haT : a ∈ T) (hbT : b ∈ T)
    (ha : block k s a < 2) (hb : block k s b < 2) (hab : a ≠ b) (i : Fin n) :
    i ∈ T ↔ 2 ≤ block k s i ∨ i = a ∨ i = b := by
  have hkn : k ≤ n := by simpa [hT] using Finset.card_le_univ T
  have hT' : insert a (insert b (Finset.univ.filter fun i : Fin n => 2 ≤ block k s i)) = T := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with rfl | rfl | hi
      exacts [haT, hbT, hfar i hi]
    · rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem (by simp [hb]),
        card_far (by omega), hT]
      omega
  rw [← hT']
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-! ### The distances -/

open Classical in
/-- The distance function with the distances `ρ` within each half of `X`, `r` between its halves, `ε`
within `Y`, `q` between `X` and `Y`, and `R` from the far points. -/
noncomputable def centroidDist (n k s : ℕ) (ρ ε r q R : ℝ≥0) (hρ : 0 < ρ) (hε : 0 < ε) (hr : 0 < r)
    (hq : 0 < q) (hR : 0 < R) : DistanceFunction n where
  dist i j := if i = j then 0 else if block k s i = block k s j then
      if block k s j = 0 then if InFirstHalf k s i ↔ InFirstHalf k s j then ρ else r else ε
    else if block k s i ≤ 1 ∧ block k s j ≤ 1 then q else R
  nonneg i j := by split_ifs <;> positivity
  eq_zero_iff i j := by
    split_ifs with h <;> simp [h, hρ.ne', hε.ne', hr.ne', hq.ne', hR.ne']
  symm i j := by
    by_cases h : block k s i = block k s j
    · simp only [eq_comm (a := i), h, iff_comm (a := InFirstHalf k s i)]
    · simp only [eq_comm (a := i), h, Ne.symm h, and_comm (a := block k s i ≤ 1), ite_false]

section Dist

variable {k s : ℕ} {ρ ε r q R : ℝ≥0} {hρ : 0 < ρ} {hε : 0 < ε} {hr : 0 < r} {hq : 0 < q} {hR : 0 < R}
  {i j : Fin n}

local notation "D" => centroidDist n k s ρ ε r q R hρ hε hr hq hR

theorem centroidDist_le_of_block_eq (hρr : ρ ≤ r) (hεr : ε ≤ r) (h : block k s i = block k s j) :
    (D).dist i j ≤ r := by
  have h1 : (ρ : ℝ) ≤ r := NNReal.coe_le_coe.2 hρr
  have h2 : (ε : ℝ) ≤ r := NNReal.coe_le_coe.2 hεr
  simp only [centroidDist, h, ite_true]
  split_ifs <;> first | exact r.coe_nonneg | assumption | exact le_rfl

theorem le_centroidDist_of_block_ne (hqR : q ≤ R) (h : block k s i ≠ block k s j) :
    q ≤ (D).dist i j := by
  have h1 : (q : ℝ) ≤ R := NNReal.coe_le_coe.2 hqR
  have hij : i ≠ j := fun e => h (e ▸ rfl)
  simp only [centroidDist, h, hij, ite_false]
  split_ifs
  exacts [le_rfl, h1]

/-- The distances from a point of `X`. -/
theorem le_centroidDist_X (hρr : ρ ≤ r) (hrq : r ≤ q) (hqR : q ≤ R) (hi : block k s i = 0)
    (hij : i ≠ j) : ρ ≤ (D).dist i j := by
  have h1 : (ρ : ℝ) ≤ r := NNReal.coe_le_coe.2 hρr
  by_cases h : block k s i = block k s j
  · simp only [centroidDist, hij, h, h ▸ hi, ite_true, ite_false]
    split_ifs
    exacts [le_rfl, h1]
  · exact (NNReal.coe_le_coe.2 (hρr.trans hrq)).trans (le_centroidDist_of_block_ne hqR h)

/-- The distances from a point of `Y`. -/
theorem le_centroidDist_Y (hεq : ε ≤ q) (hqR : q ≤ R) (hi : block k s i = 1) (hij : i ≠ j) :
    ε ≤ (D).dist i j := by
  by_cases h : block k s i = block k s j
  · have hj : block k s j ≠ 0 := by omega
    simp only [centroidDist, hij, h, hj, ite_true, ite_false]
    exact le_rfl
  · exact (NNReal.coe_le_coe.2 hεq).trans (le_centroidDist_of_block_ne hqR h)

theorem centroidDist_Y_le (hi : block k s i = 1) (hj : block k s j = 1) : (D).dist i j ≤ ε := by
  by_cases hij : i = j
  · simp [hij]
  · simp [centroidDist, hij, hi, hj]

theorem centroidDist_XY (hi : block k s i = 1) (hj : block k s j = 0) : (D).dist i j = q := by
  have hij : i ≠ j := fun e => by simp [e, hj] at hi
  simp [centroidDist, hij, hi, hj]

theorem centroidDist_halves (hi : block k s i = 0) (hj : block k s j = 0)
    (h : ¬ (InFirstHalf k s i ↔ InFirstHalf k s j)) : (D).dist i j = r := by
  have hij : i ≠ j := fun e => h (e ▸ Iff.rfl)
  simp [centroidDist, hij, hi, hj, h]

theorem centroidDist_half_le (hi : block k s i = 0) (hj : block k s j = 0)
    (h : InFirstHalf k s i ↔ InFirstHalf k s j) : (D).dist i j ≤ ρ := by
  by_cases hij : i = j
  · simp [hij]
  · simp [centroidDist, hij, hi, hj, h]

theorem centroidDist_far (hij : i ≠ j) (hi : 2 ≤ block k s i) : (D).dist i j = R := by
  have h : block k s i ≠ block k s j := fun h => hij (eq_of_block_eq hi h)
  have h' : ¬ (block k s i ≤ 1 ∧ block k s j ≤ 1) := fun h => by omega
  simp only [centroidDist, hij, h, h', ite_false]

theorem centroidDist_isMetric (hρr : ρ ≤ r) (hεr : ε ≤ r) (hrq : r ≤ q) (hqR : q ≤ R) :
    (D).IsMetric := by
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
  by_cases e1 : block k s i = block k s j
  · by_cases e2 : block k s j = block k s l
    · have e3 := e1.trans e2
      simp only [centroidDist, hij, hjl, hil, e1, e2, ite_true, ite_false]
      split_ifs <;> first
        | (left; linarith)
        | (right; linarith)
        | (exfalso; tauto)
    · right
      simp only [centroidDist, hjl, hil, e2, e1, ite_false]
      exact le_rfl
  · by_cases e2 : block k s j = block k s l
    · left
      simp only [centroidDist, hij, hil, e1, ← e2, ite_false]
      exact le_rfl
    · by_cases e3 : block k s i = block k s l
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
theorem isTransformation_centroidDist {k s : ℕ} {ρ ε r q R : ℝ≥0} {hρ : 0 < ρ} {hε : 0 < ε} {hr : 0 < r}
    {hq : 0 < q} {hR : 0 < R} (hρr : ρ ≤ r) {Γ : Partition n}
    (hΓ : ∀ i j, SameCluster Γ i j ↔ block k s i = block k s j) :
    IsTransformation Γ (centroidDist n k s r ε r q R hr hε hr hq hR)
      (centroidDist n k s ρ ε r q R hρ hε hr hq hR) := by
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

/-- The constants of the proof, with `g(r) < g(q)` for the first distance function, `g(ρ) + 2 g(q) < 3 g(ε)`
for the second, and `n g(q) < g(R)` for the far points. The distance `r` is the largest with
`g(r) = g(0) + 1`, so that `g` is larger than `g(r)` just after `r`; `ε < r` and `q > r` are close to `r`,
`ρ` is close to `0`, and `R` is large. -/
theorem exists_constants {g : ℝ≥0 → ℝ≥0} (hg : Continuous g) (hmono : Monotone g)
    (hunb : ¬ BddAbove (Set.range g)) (n : ℕ) :
    ∃ ρ ε r q R : ℝ≥0, 0 < ρ ∧ ρ < ε ∧ ε < r ∧ r < q ∧ q ≤ R ∧ g r < g q ∧ g ρ + 2 * g q < 3 * g ε ∧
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
  have h8 : (0 : ℝ≥0) < 1 / 8 := by positivity
  have h78 : g 0 + 7 / 8 < g r := by
    rw [hgr]
    exact add_lt_add_right (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num) _
  obtain ⟨ε, hgε, hεr⟩ : ∃ ε : ℝ≥0, g 0 + 7 / 8 < g ε ∧ ε < r := by
    have : (nhdsWithin r (Set.Iio r)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hr0⟩
    have h1 : ∀ᶠ x in nhdsWithin r (Set.Iio r), g 0 + 7 / 8 < g x :=
      nhdsWithin_le_nhds (hg.continuousAt.eventually_const_lt h78)
    exact (h1.and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := pos_iff_ne_zero.2 fun h => by
    rw [h] at hgε
    exact absurd hgε (not_lt.2 (le_add_of_nonneg_right zero_le))
  obtain ⟨ρ, ⟨hgρ, hρε⟩, hρ0⟩ : ∃ ρ : ℝ≥0, (g ρ < g 0 + 1 / 8 ∧ ρ < ε) ∧ 0 < ρ := by
    have h1 : ∀ᶠ x in nhdsWithin (0 : ℝ≥0) (Set.Ioi 0), g x < g 0 + 1 / 8 ∧ x < ε :=
      nhdsWithin_le_nhds ((hg.continuousAt.eventually_lt_const
        (lt_add_of_pos_right _ h8)).and (Iio_mem_nhds hε0))
    exact (h1.and self_mem_nhdsWithin).exists
  obtain ⟨q, hgq, hrq⟩ : ∃ q : ℝ≥0, g q < g r + 1 / 8 ∧ r < q := by
    have h1 : ∀ᶠ x in nhdsWithin r (Set.Ioi r), g x < g r + 1 / 8 :=
      nhdsWithin_le_nhds (hg.continuousAt.eventually_lt_const (lt_add_of_pos_right _ h8))
    exact (h1.and self_mem_nhdsWithin).exists
  obtain ⟨R, hR⟩ := hunb' (n * g q)
  refine ⟨ρ, ε, r, q, max R q, hρ0, hρε, hεr, hrq, le_max_right _ _, hgr ▸ hafter q hrq, ?_,
    hR.trans_le (hmono (le_max_left _ _))⟩
  rw [hgr] at hgq
  rw [← NNReal.coe_lt_coe] at hgρ hgq hgε ⊢
  push_cast at hgρ hgq hgε ⊢
  linarith

end Kleinberg2002
