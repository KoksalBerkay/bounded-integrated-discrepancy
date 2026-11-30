import GreedyDiscrepancy.ConstQ1bDetail

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Fourier Real

private lemma sinc_four_two_mul_le (x : ℝ) : sinc (2*x)^4 ≤ sinc x^4 := by
  have h : sinc (2*x) = sinc x * cos x := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [sinc_of_ne_zero (mul_ne_zero (by norm_num) hx), sinc_of_ne_zero hx,
        sin_two_mul]
      field_simp
  rw [h, mul_pow]
  have hc : cos x^4 ≤ 1 := by
    have ha := pow_le_pow_left₀ (abs_nonneg (cos x)) (abs_cos_le_one x) 4
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, pow_mul, sq_abs] at ha
    simpa only [← pow_mul, one_pow] using ha
  exact mul_le_of_le_one_right (by positivity) hc

private lemma tentW_quarter_le_succ (j k : ℕ) :
    tentW (dyScale j) k / 4 ≤ tentW (dyScale (j+1)) k := by
  have hd : dyScale j = 2 * dyScale (j+1) := by
    unfold dyScale
    rw [pow_succ (2 : ℝ) (j+1)]
    field_simp
  unfold tentW
  rw [hd, show π * ((k : ℝ)+1) * (2 * dyScale (j+1)) =
    2 * (π * ((k : ℝ)+1) * dyScale (j+1)) by ring]
  calc
    _ = dyScale (j+1)^2 * sinc (2 * (π * ((k : ℝ)+1) * dyScale (j+1)))^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sinc_four_two_mul_le _) (sq_nonneg _)

private lemma detail_band_summable (xs : List ℝ) (j : ℕ) :
    Summable (fun k => tentW (dyScale j) k * (CS k xs^2 + SN k xs^2)) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (tentW_nonneg _ _) (by positivity))
    (fun k => ?_) ((summable_tentW_dy j).mul_right (2 * (xs.length : ℝ)^2))
  have hc := pow_le_pow_left₀ (abs_nonneg _) (abs_CS_le k xs) 2
  have hn := pow_le_pow_left₀ (abs_nonneg _) (abs_SN_le k xs) 2
  rw [sq_abs] at hc hn
  exact mul_le_mul_of_nonneg_left (by linarith) (tentW_nonneg _ _)

/-- The fine-scale weight dominates one quarter of the coarse-scale weight. -/
theorem q1bDetail_nonneg (xs : List ℝ) (j : ℕ) : 0 ≤ q1bDetail xs j := by
  unfold q1bDetail hScale
  rw [sub_nonneg, ← tsum_div_const]
  refine ((detail_band_summable xs j).div_const 4).tsum_le_tsum
    (fun k => ?_) (detail_band_summable xs (j+1))
  calc
    _ = (tentW (dyScale j) k / 4) * (CS k xs^2 + SN k xs^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (tentW_quarter_le_succ j k) (by positivity)

/-- The detail series recovers the full energy together with the coarsest band. -/
theorem energy_eq_detail_sum (xs : List ℝ) :
    energy xs = 4/3 * (hScale (dyScale 0) xs + ∑' j, q1bDetail xs j) := by
  let a : ℕ → ℝ := fun j => hScale (dyScale j) xs
  have hs : Summable a := (scale_identity xs).summable
  have ht : Summable (fun j => a (j+1)) := (summable_nat_add_iff 1).2 hs
  have he : (∑' j, a j) = energy xs := (scale_identity xs).tsum_eq
  have htail : a 0 + (∑' j, a (j+1)) = energy xs := by
    simpa only [Finset.sum_range_one, he] using hs.sum_add_tsum_nat_add 1
  change energy xs = 4/3 * (a 0 + ∑' j, (a (j+1) - a j / 4))
  rw [ht.tsum_sub (hs.div_const 4), tsum_div_const, he]
  linarith

/-- The binary detail is constant in the upper half of the folded phase interval. -/
theorem q1b_binary_detail_eq {xs : List ℝ} (hx : GreedyFrom B2 [] xs) (j : ℕ)
    (h : 1/4 ≤ phase xs.length (j+1)) : q1bDetail xs j = 1/24 := by
  unfold q1bDetail
  rw [q1b_hScale_binary_phase (j+1) hx, q1b_hScale_binary_phase j hx,
    phase_fold_succ xs.length j, min_eq_right (by linarith)]
  unfold gS
  ring

/-- The binary detail is linear up to folded phase one quarter. -/
theorem q1b_binary_detail_eq_small {xs : List ℝ} (hx : GreedyFrom B2 [] xs) (j : ℕ)
    (h : phase xs.length (j+1) ≤ 1/4) : q1bDetail xs j = phase xs.length (j+1) / 6 := by
  unfold q1bDetail
  rw [q1b_hScale_binary_phase (j+1) hx, q1b_hScale_binary_phase j hx,
    phase_fold_succ xs.length j, min_eq_left (by linarith)]
  unfold gS
  ring

end GreedyDiscrepancy.Circle
