import GreedyDiscrepancy.EnergySharpCover

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Finset MeasureTheory

noncomputable def stopLoss (N : ℕ) (z : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ range N, max (z i - t) 0

private lemma continuous_stopLoss (N : ℕ) (z : ℕ → ℝ) : Continuous (stopLoss N z) :=
  continuous_finsetSum _ fun _ _ => (continuous_const.sub continuous_id).max continuous_const

private lemma stopLoss_eq_sum_filter (N : ℕ) (z : ℕ → ℝ) (t : ℝ) :
    stopLoss N z t = ∑ i ∈ (range N).filter (fun i => t < z i), (z i - t) := by
  unfold stopLoss
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : t < z i
  · simp [hi, max_eq_left (sub_nonneg.mpr hi.le)]
  · simp [hi, max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))]

private lemma integral_stopLoss_term {a b z : ℝ} (haz : a ≤ z) (hzb : z ≤ b) :
    (∫ t in a..b, max (z - t) 0) = (z - a) ^ 2 / 2 := by
  have hc : Continuous (fun t : ℝ => max (z - t) 0) :=
    (continuous_const.sub continuous_id).max continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a z)
    (hc.intervalIntegrable z b)]
  have hl : (∫ t in a..z, max (z - t) 0) = ∫ t in a..z, (z - t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le haz] at ht
    exact max_eq_left (sub_nonneg.mpr ht.2)
  have hr : (∫ t in z..b, max (z - t) 0) = ∫ _t in z..b, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hzb] at ht
    exact max_eq_right (sub_nonpos.mpr ht.1)
  rw [hl, hr, intervalIntegral.integral_sub (f := fun _ : ℝ => z) (g := fun t : ℝ => t)
    intervalIntegrable_const (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

private lemma integral_stopLoss_term_le {a b z : ℝ} (hab : a ≤ b) (hzb : z ≤ b) :
    (∫ t in a..b, max (z - t) 0) ≤ (z - a) ^ 2 / 2 := by
  rcases le_total a z with haz | hza
  · exact (integral_stopLoss_term haz hzb).le
  · have h : (∫ t in a..b, max (z - t) 0) = ∫ _t in a..b, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      exact max_eq_right (sub_nonpos.mpr (hza.trans ht.1))
    rw [h]
    simp only [intervalIntegral.integral_zero]
    positivity

private lemma sum_centered_sq (N : ℕ) (z : ℕ → ℝ) (a : ℝ) (hz : ∑ i ∈ range N, z i = 0) :
    ∑ i ∈ range N, (z i - a) ^ 2 / 2 = (∑ i ∈ range N, z i ^ 2) / 2 + N * a ^ 2 / 2 := by
  simp_rw [show ∀ x : ℝ, (x - a) ^ 2 / 2 = x ^ 2 / 2 - a * x + a ^ 2 / 2 by intro x; ring]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum, hz]
  simp only [mul_zero, sub_zero, sum_const, card_range, nsmul_eq_mul]
  ring

/-- A bound for a discrete second moment from prefix integrals of a comparator and
an exponential upper tail. The comparator entries are supplied in mesh order. -/
theorem sum_sq_div_le_of_prefix_control {N : ℕ} (hN : 0 < N) (z c : ℕ → ℝ)
    {η R : ℝ} (hR : 0 ≤ R)
    (hz0 : ∑ i ∈ range N, z i = 0) (hc0 : ∑ i ∈ range N, c i = 0)
    (hzlo : ∀ i ∈ range N, -3 ≤ z i)
    (hprefix : ∀ S ⊆ range N, ∑ i ∈ S, z i ≤ (∑ i ∈ range S.card, c i) + N * η)
    (htail : ∀ t ≥ R, stopLoss N z t ≤ (N : ℝ) * (3 / 2 * Real.exp (-t / 3))) :
    (∑ i ∈ range N, z i ^ 2) / (2 * N) ≤
      (∑ i ∈ range N, c i ^ 2) / (2 * N) + (R + 3) * η + 9 / 2 * Real.exp (-R / 3) := by
  classical
  let U := R + (∑ i ∈ range N, |z i|) + ∑ i ∈ range N, |c i|
  have hU (f : ℕ → ℝ) (i : ℕ) (hi : i ∈ range N) : f i ≤ ∑ j ∈ range N, |f j| :=
    (le_abs_self _).trans (single_le_sum (fun j _ => abs_nonneg (f j)) hi)
  have hzs (i : ℕ) (hi : i ∈ range N) : z i ≤ U := by
    have := hU z i hi
    dsimp only [U]
    linarith only [this, hR, sum_nonneg (s := range N) (fun j _ => abs_nonneg (c j))]
  have hcs (i : ℕ) (hi : i ∈ range N) : c i ≤ U := by
    have := hU c i hi
    dsimp only [U]
    linarith only [this, hR, sum_nonneg (s := range N) (fun j _ => abs_nonneg (z j))]
  have hRU : R ≤ U := by
    dsimp only [U]
    linarith only [sum_nonneg (s := range N) (fun j _ => abs_nonneg (c j)),
      sum_nonneg (s := range N) (fun j _ => abs_nonneg (z j))]
  have hpoint (t : ℝ) : stopLoss N z t ≤ stopLoss N c t + N * η := by
    let S := (range N).filter (fun i => t < z i)
    have hs : S ⊆ range N := filter_subset _ _
    have hcard : S.card ≤ N := (card_le_card hs).trans_eq (card_range _)
    have hcmp : (∑ i ∈ range S.card, (c i - t)) ≤ stopLoss N c t := calc
      _ ≤ ∑ i ∈ range S.card, max (c i - t) 0 :=
        sum_le_sum fun _ _ => le_max_left _ _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hcard) fun _ _ _ => le_max_right _ _
    rw [stopLoss_eq_sum_filter]
    change (∑ i ∈ S, (z i - t)) ≤ _
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hcmp
    linarith only [hprefix S hs, hcmp]
  have hcint : (∫ t in (-3 : ℝ)..U, stopLoss N c t) ≤
      (∑ i ∈ range N, c i ^ 2) / 2 + (N : ℝ) * (-3) ^ 2 / 2 := by
    unfold stopLoss
    rw [intervalIntegral.integral_finsetSum (fun i _ =>
      ((continuous_const.sub continuous_id : Continuous (fun t : ℝ => c i - t)).max
        continuous_const).intervalIntegrable _ _), ← sum_centered_sq N c (-3) hc0]
    exact sum_le_sum fun i hi => integral_stopLoss_term_le (by linarith) (hcs i hi)
  have hzint : (∫ t in (-3 : ℝ)..U, stopLoss N z t) =
      (∑ i ∈ range N, z i ^ 2) / 2 + (N : ℝ) * (-3) ^ 2 / 2 := by
    unfold stopLoss
    rw [intervalIntegral.integral_finsetSum (fun i _ =>
      ((continuous_const.sub continuous_id : Continuous (fun t : ℝ => z i - t)).max
        continuous_const).intervalIntegrable _ _), ← sum_centered_sq N z (-3) hz0]
    exact sum_congr rfl fun i hi => integral_stopLoss_term (hzlo i hi) (hzs i hi)
  have htrunc : (∫ t in (-3 : ℝ)..R, stopLoss N z t) ≤
      (∫ t in (-3 : ℝ)..U, stopLoss N c t) + (R + 3) * (N * η) := by
    have hmono : (∫ t in (-3 : ℝ)..R, stopLoss N c t) ≤ ∫ t in (-3 : ℝ)..U, stopLoss N c t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((continuous_stopLoss N c).intervalIntegrable (-3) R)
        ((continuous_stopLoss N c).intervalIntegrable R U)]
      have hh := intervalIntegral.integral_nonneg (μ := volume) hRU (fun t _ =>
        sum_nonneg (s := range N) (fun i _ => le_max_right (c i - t) 0))
      change 0 ≤ ∫ t in R..U, stopLoss N c t at hh
      linarith only [hh]
    calc
      _ ≤ ∫ t in (-3 : ℝ)..R, (stopLoss N c t + N * η) :=
        intervalIntegral.integral_mono_on (by linarith)
          ((continuous_stopLoss N z).intervalIntegrable _ _)
          (((continuous_stopLoss N c).add continuous_const).intervalIntegrable _ _) fun t _ => hpoint t
      _ ≤ _ := by
        rw [intervalIntegral.integral_add ((continuous_stopLoss N c).intervalIntegrable _ _)
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
        linarith only [hmono]
  have hexp : (∫ t in R..U, stopLoss N z t) ≤ (N : ℝ) * (9 / 2 * Real.exp (-R / 3)) := by
    calc
      _ ≤ ∫ t in R..U, (N : ℝ) * (3 / 2 * Real.exp (-t / 3)) := by
        apply intervalIntegral.integral_mono_on hRU ((continuous_stopLoss N z).intervalIntegrable _ _)
          ((by fun_prop : Continuous (fun t : ℝ => (N : ℝ) * (3 / 2 * Real.exp (-t / 3)))).intervalIntegrable _ _)
        exact fun t ht => htail t ht.1
      _ ≤ _ := by
        have hf : (fun t : ℝ => Real.exp (-t / 3)) =
            fun t => Real.exp ((-1 / 3) * t) := by
          funext t
          congr 1
          ring
        rw [show (fun t : ℝ => N * (3 / 2 * Real.exp (-t / 3))) =
            (fun t : ℝ => N * (3 / 2 * Real.exp ((-1 / 3) * t))) by
          funext t
          exact congrArg (fun x : ℝ => N * (3 / 2 * x)) (congrFun hf t)]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : (-1 / 3 : ℝ) ≠ 0), integral_exp]
        simp only [smul_eq_mul]
        have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Real.exp_pos ((-1 / 3) * U)).le
        rw [show (-1 / 3 : ℝ) * R = -R / 3 by ring]
        norm_num at hp ⊢
        nlinarith only [hp]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_stopLoss N z).intervalIntegrable (-3) R)
    ((continuous_stopLoss N z).intervalIntegrable R U)] at hzint
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  simp_rw [show ∀ x : ℝ, x / (2 * N) = (x / 2) / N by intro x; ring]
  apply (div_le_iff₀ hNp).mpr
  rw [add_mul, add_mul, div_mul_cancel₀ _ hNp.ne']
  nlinarith only [hzint, hcint, htrunc, hexp]

end GreedyDiscrepancy.Circle
