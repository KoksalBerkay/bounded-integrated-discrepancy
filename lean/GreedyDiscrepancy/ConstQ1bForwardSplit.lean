import GreedyDiscrepancy.ConstQ1bTree

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Finset

/-- The Dirichlet energy of the affine interpolant of the two endpoint values. -/
noncomputable def q1bSecantEnergy (f : ℝ → ℝ) (l r : ℝ) : ℝ :=
  (f r - f l)^2 / (2 * (r - l))

/-- The value at the new node minus the old affine interpolant. -/
noncomputable def q1bSecantDefect (f : ℝ → ℝ) (l y r : ℝ) : ℝ :=
  f y - ((r-y)*f l + (y-l)*f r)/(r-l)

noncomputable def q1bForwardSplit (f : ℝ → ℝ) (l y r : ℝ) : ℝ :=
  (r-l) * q1bSecantDefect f l y r ^ 2 / (2 * (y-l) * (r-y))

theorem q1b_secant_energy_split (f : ℝ → ℝ) {l y r : ℝ} (hl : l < y) (hr : y < r) :
    q1bSecantEnergy f l y + q1bSecantEnergy f y r - q1bSecantEnergy f l r =
      q1bForwardSplit f l y r := by
  have h₁ : y-l ≠ 0 := sub_ne_zero.mpr hl.ne.symm
  have h₂ : r-y ≠ 0 := sub_ne_zero.mpr hr.ne.symm
  have h₃ : r-l ≠ 0 := sub_ne_zero.mpr (hl.trans hr).ne.symm
  unfold q1bSecantEnergy q1bForwardSplit q1bSecantDefect
  field_simp
  ring

theorem q1b_forward_split_nonneg (f : ℝ → ℝ) {l y r : ℝ} (hl : l < y) (hr : y < r) :
    0 ≤ q1bForwardSplit f l y r := by
  have := sub_pos.mpr (hl.trans hr)
  have := sub_pos.mpr hl
  have := sub_pos.mpr hr
  unfold q1bForwardSplit
  positivity

/-- Rewriting the split credit as cubic mesh loss times a squared rate. -/
theorem q1b_forward_cubic_charge {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (j sag : ℝ) :
    (u+v) * (j*u*v-sag)^2 / (2*u*v) =
      ((u+v)^3-u^3-v^3)/6 * (j-sag/(u*v))^2 := by
  field_simp
  ring

/-- If the normalized sag is at most twice the elapsed time, the cubic mesh
loss bounds the charge with no factor depending on the split proportions. -/
theorem q1b_forward_cubic_cap {u v j sag : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hs₀ : 0 ≤ sag) (hs₁ : sag ≤ 2*j*u*v) :
    (u+v) * (j*u*v-sag)^2 / (2*u*v) ≤ ((u+v)^3-u^3-v^3)/6 * j^2 := by
  have huv : 0 < u*v := mul_pos hu hv
  have hl : 0 ≤ sag/(u*v) := div_nonneg hs₀ huv.le
  have hh : sag/(u*v) ≤ 2*j := (div_le_iff₀ huv).2 (by linarith only [hs₁])
  have hsq : (j-sag/(u*v))^2 ≤ j^2 := by
    have hp := mul_nonneg hl (sub_nonneg.mpr hh)
    nlinarith only [hp]
  have hcube : 0 ≤ ((u+v)^3-u^3-v^3)/6 := by
    have e : ((u+v)^3-u^3-v^3)/6 = (u+v)*u*v/2 := by ring
    rw [e]
    positivity
  rw [q1b_forward_cubic_charge hu hv]
  exact mul_le_mul_of_nonneg_left hsq hcube

/-- The tree is any prescribed forward gap partition. There is no requirement
that its leaves be gaps of the old potential. -/
theorem Q1bGapTree.secant_telescope (f : ℝ → ℝ) {l r : ℝ} (T : Q1bGapTree l r) :
    T.sumSplits (q1bForwardSplit f) =
      T.sumLeaves (q1bSecantEnergy f) - q1bSecantEnergy f l r := by
  induction T with
  | leaf h => simp [sumSplits, sumLeaves]
  | fork L R ihL ihR =>
    rw [sumSplits, sumLeaves, ihL, ihR, ← q1b_secant_energy_split f L.ordered R.ordered]
    ring

theorem Q1bGapTree.secant_telescope_periodic (f : ℝ → ℝ) (a : ℝ)
    (hf : f (a+1) = f a) (T : Q1bGapTree a (a+1)) :
    T.sumSplits (q1bForwardSplit f) = T.sumLeaves (q1bSecantEnergy f) := by
  rw [T.secant_telescope f]
  simp [q1bSecantEnergy, hf]

/-- The slope split identity with a separate mean-height increment. -/
theorem q1b_forward_split_area_balance {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (j sag : ℝ) :
    let defect := j*u*v-sag
    (u+v)*defect^2/(2*u*v) =
      j*((u+v)*defect/2) - ((u+v)*sag/2)*(defect/(u*v)) := by
  dsimp only
  field_simp

/-- Algebraic form of the clip update at each spatial point. -/
theorem q1b_forward_clipping_update (P r β C : ℝ) :
    r - min r (P-β) = max (β-(P-r)) 0 ∧
      P+C-min r (P-β) = max (P-r) β+C := by
  rcases le_total r (P-β) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), max_eq_left (by linarith)]
    constructor <;> ring
  · rw [min_eq_right h, max_eq_left (by linarith), max_eq_right (by linarith)]
    constructor <;> ring

/-- Complete the square for a clipping component after integration by parts. -/
theorem q1b_forward_clipping_complete_square (area derivSq parabolaSlopeSq cross v g : ℝ)
    (hcross : cross = 2*area) (hpar : parabolaSlopeSq = g^3/3) :
    2*v*area-derivSq/2 =
      v^2*g^3/6-(derivSq-2*v*cross+v^2*parabolaSlopeSq)/2 := by
  rw [hcross, hpar]
  ring

/-- Finite weighted drop identity, with the start of the window arbitrary. -/
theorem q1b_forward_weighted_drop (b : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ range m, ((i : ℝ)+1)*(b i - b (i+1))) =
      (∑ i ∈ range m, b i) - (m : ℝ)*b m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [sum_range_succ, ih, Nat.cast_succ]
    ring

/-- The loss from refining an interpolation gap is the length-weighted
variance of the refined secants about their common coarse secant. -/
theorem q1b_forward_overlay_variance {ι : Type*} [Fintype ι] (w s : ι → ℝ) (m v : ℝ)
    (hm : (∑ i, w i * s i) = m * ∑ i, w i) :
    (∑ i, w i * (s i - v)^2) =
      (∑ i, w i * (s i - m)^2) + (m-v)^2 * ∑ i, w i := by
  have hzero : (∑ i, w i * (s i - m)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, mul_comm (w _) m, ← mul_sum, hm, sub_self]
  calc
    _ = ∑ i, (w i*(s i-m)^2+2*(m-v)*(w i*(s i-m))+(m-v)^2*w i) := by
      refine sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hzero]; ring

end GreedyDiscrepancy.Circle

#print axioms GreedyDiscrepancy.Circle.q1b_secant_energy_split
#print axioms GreedyDiscrepancy.Circle.Q1bGapTree.secant_telescope
#print axioms GreedyDiscrepancy.Circle.q1b_forward_cubic_cap
#print axioms GreedyDiscrepancy.Circle.q1b_forward_clipping_complete_square

#print axioms GreedyDiscrepancy.Circle.q1b_forward_overlay_variance
