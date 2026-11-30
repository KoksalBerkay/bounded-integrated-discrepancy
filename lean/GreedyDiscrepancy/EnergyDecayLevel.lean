import GreedyDiscrepancy.EnergyDecayEnvelope
import GreedyDiscrepancy.EnergyDecayMoment
import GreedyDiscrepancy.EnergyDecayProfile
import Mathlib.Analysis.Complex.ExponentialBounds

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Finset MeasureTheory Cover intervalIntegral

private lemma decayCut_le_delta : decayCut ≤ decayDelta := by
  have hp : 1 < Real.exp (1 / 2) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  have hs : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [pow_two, ← Real.exp_add]; norm_num
  have hbound : Real.exp (1 / 2) < 1648722 / 1000000 := by
    by_contra! hh
    have hb := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1648722 / 1000000) hh 2
    rw [hs] at hb
    linarith only [hb, Real.exp_one_lt_d9]
  have ht := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 521 / 2000) 5
  have ht' : (1297444 / 1000000 : ℝ) ≤ Real.exp (521 / 2000) := by
    refine le_trans ?_ ht
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have hx : 0 < 2 * (Real.exp (1 / 2) - 1) := by linarith
  have hy : Real.log (2 * (Real.exp (1 / 2) - 1)) ≤ 521 / 2000 :=
    (Real.log_le_iff_le_exp hx).mpr ((show 2 * (Real.exp (1 / 2) - 1) ≤ 1297444 / 1000000 by linarith).trans ht')
  unfold decayCut decayDelta decayGamma
  rw [show (Real.exp (1 / 2) - 1)⁻¹ / 2 = (2 * (Real.exp (1 / 2) - 1))⁻¹ by
    field_simp [(sub_pos.mpr hp).ne', hx.ne'], Real.log_inv]
  linarith only [hy]

private lemma gapExcess_ge_zero {N : ℕ} (hN : 0 < N) {init xs : List ℝ}
    (hw : init.length + N < xs.length) : 0 ≤ gapExcess init.length xs.length N := by
  have h : (init.length : ℝ) + N < xs.length := by exact_mod_cast hw
  have hp : (0 : ℝ) < xs.length - init.length - N := by linarith
  unfold gapExcess
  positivity

private lemma mesh_chordBound {init xs : List ℝ} (hxs : GreedyFrom B2 init xs)
    {N : ℕ} (hN : 0 < N) (hw : init.length + N < xs.length)
    (α : ℝ) (hε : gapExcess init.length xs.length N ≤ 1) :
    LogChordBound (fun t => Qp xs (α + t)) (1 / (N : ℝ)) 3 := by
  have hl : (init.length : ℝ) + N < xs.length := by exact_mod_cast hw
  have hm : (init.length : ℝ) < xs.length := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hp : (0 : ℝ) < xs.length - init.length - N := by linarith
  have hr : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  intro a t b ha hb hab
  have hch := Qp_chordGap_log_ge hxs hm hr (a := α + a) (t := α + t) (b := α + b)
    (by linarith) (by linarith) (by linarith)
  simp only [chordGap, add_sub_add_left_eq_sub] at hch ⊢
  refine hch.trans (mul_le_mul_of_nonneg_right ?_ (logChordProfile_nonneg (by linarith) (by linarith)))
  have hd := div_le_div_of_nonneg_left (sq_nonneg (init.length : ℝ))
    (show 0 < 4 * ((xs.length : ℝ) - init.length - N) * (1 / (N : ℝ)) by positivity)
    (show 4 * ((xs.length : ℝ) - init.length - N) * (1 / (N : ℝ)) ≤
      4 * ((xs.length : ℝ) - init.length) * (1 / (N : ℝ)) by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg N)) (by norm_num)) hr.le)
  have hh := (min_le_right (init.length : ℝ) _).trans hd
  change _ ≤ gapExcess init.length xs.length N at hh
  linarith only [hh, hε]

private lemma mesh_stopLoss_bound {init xs : List ℝ} (hxs : GreedyFrom B2 init xs)
    {N : ℕ} (hN : 2 ≤ N) (hw : init.length + N < xs.length)
    (α : ℝ) (hε : gapExcess init.length xs.length N ≤ 1) (t : ℝ) :
    stopLoss N (fun i => -tx (fun u => Qp xs (α + u)) N i) t ≤
      (N : ℝ) * (3 / 2 * Real.exp (-t / 3)) := by
  let z (i : ℕ) := -tx (fun u => Qp xs (α + u)) N i
  let S := (range N).filter (fun i => t < z i)
  have hfilter : stopLoss N z t = ∑ i ∈ S, (z i - t) := by
    rw [stopLoss, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : t < z i
    · simp [h, max_eq_left (sub_nonneg.mpr h.le)]
    · simp [h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  change stopLoss N z t ≤ _
  rw [hfilter]
  by_cases hk : 0 < S.card
  · obtain ⟨M, hM, hsum, _, hb⟩ := sum_neg_tx_le_ranked_gaps hxs hN hw α S (filter_subset _ _) hk
    have hbase : ∑ i ∈ S, z i ≤ ∑ i ∈ range S.card, (3 * (1 + Real.log ((M i : ℝ) / 2))) := by
      refine hb.trans (sum_le_sum fun i hi => ?_)
      have hpos := gapProfile_nonneg (hM i hi)
      have h₁ := mul_le_mul_of_nonneg_right (show 2 + gapExcess init.length xs.length N ≤ 3 by linarith) hpos
      have h₂ := mul_le_mul_of_nonneg_left (gapProfile_le_log (M i)) (by norm_num : (0 : ℝ) ≤ 3)
      have hMi : (1 : ℝ) ≤ M i := by exact_mod_cast hM i hi
      change (2 + gapExcess init.length xs.length N) * gapProfile (M i) -
        (i : ℝ) * ((M i : ℝ) - 1) / N ≤ _
      linarith only [h₁, h₂, div_nonneg (mul_nonneg (Nat.cast_nonneg i) (sub_nonneg.mpr hMi)) (Nat.cast_nonneg N)]
    have hpoint (i : ℕ) (hi : i ∈ range S.card) :
        3 * (1 + Real.log ((M i : ℝ) / 2)) - t ≤ (M i : ℝ) * (3 / 2 * Real.exp (-t / 3)) := by
      have hM0 : (0 : ℝ) < M i := by exact_mod_cast hM i hi
      have hp : 0 < (M i : ℝ) / 2 := by positivity
      have he := Real.exp_pos (t / 3)
      have hl := Real.log_le_sub_one_of_pos (div_pos hp he)
      rw [Real.log_div hp.ne' he.ne', Real.log_exp, div_eq_mul_inv (a := (M i : ℝ) / 2), ← Real.exp_neg] at hl
      rw [show -(t / 3) = -t / 3 by ring] at hl
      nlinarith only [hl]
    calc
      _ ≤ ∑ i ∈ range S.card, (3 * (1 + Real.log ((M i : ℝ) / 2)) - t) := by
        rw [sum_sub_distrib, sum_sub_distrib]
        simp only [sum_const, card_range]
        exact sub_le_sub_right hbase _
      _ ≤ _ := (sum_le_sum hpoint).trans_eq (by rw [← sum_mul]; congr 1; exact_mod_cast hsum)
  · rw [card_eq_zero.mp (by omega : S.card = 0), sum_empty]
    positivity

private noncomputable def meshPoint (N i : ℕ) : ℝ := (i : ℝ) / N

private lemma meshPoint_mono (N : ℕ) : Monotone (meshPoint N) :=
  fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg N)

private lemma meshPoint_span (N i : ℕ) :
    meshPoint N (i + 1) - meshPoint N i = 1 / (N : ℝ) := by
  unfold meshPoint
  rw [Nat.cast_add, Nat.cast_one, add_div]
  ring

private lemma meshPoint_self {N : ℕ} (hN : 0 < N) : meshPoint N N = 1 :=
  div_self (by exact_mod_cast hN.ne')

private lemma mesh_interval {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable f volume (meshPoint N k) 1 := by
  apply hf.mono_set
  rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le ((meshPoint_mono N hk).trans_eq (meshPoint_self hN))]
  exact Set.Icc_subset_Icc (by unfold meshPoint; positivity) le_rfl

private lemma mesh_piece {N i : ℕ} (hN : 0 < N) (hi : i < N)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable f volume (meshPoint N i) (meshPoint N (i + 1)) := by
  apply (mesh_interval hN hi.le hf).mono_set
  have hm := meshPoint_mono N (Nat.le_succ i)
  have h₁ := (meshPoint_mono N (show i + 1 ≤ N by omega)).trans_eq (meshPoint_self hN)
  rw [Set.uIcc_of_le hm, Set.uIcc_of_le (hm.trans h₁)]
  exact Set.Icc_subset_Icc le_rfl h₁

private noncomputable def meshSlope (N i : ℕ) : ℝ :=
  N * ∫ x in meshPoint N i..meshPoint N (i + 1), decaySlope x

private lemma sum_meshSlope {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    ∑ i ∈ range k, meshSlope N i = N * ∫ x in (0 : ℝ)..meshPoint N k, decaySlope x := by
  unfold meshSlope
  rw [← mul_sum, sum_integral_adjacent_intervals (fun i hi =>
    mesh_piece hN (hi.trans_le hk) intervalIntegrable_decaySlope)]
  simp [meshPoint]

private lemma sum_sq_meshSlope {N : ℕ} (hN : 0 < N) :
    (∑ i ∈ range N, meshSlope N i ^ 2) / (2 * N) ≤ 8 / 3 - decayCut ^ 2 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let f := decaySlope
  let g (x : ℝ) := f x ^ 2
  have hpoint (i : ℕ) (hi : i ∈ range N) :
      meshSlope N i ^ 2 ≤ N * ∫ x in meshPoint N i..meshPoint N (i + 1), g x := by
    let a := meshPoint N i
    let b := meshPoint N (i + 1)
    let c := meshSlope N i
    have hf := mesh_piece hN (mem_range.mp hi) intervalIntegrable_decaySlope
    have hg := mesh_piece hN (mem_range.mp hi) integral_sq_decaySlope.1
    have hfi : IntervalIntegrable f volume a b := hf
    have hgi : IntervalIntegrable g volume a b := hg
    have he : (fun x : ℝ => (f x - c) ^ 2) = fun x => g x - (2 * c) * f x + c ^ 2 := by
      funext x
      dsimp only [g]
      ring
    have hh : 0 ≤ ∫ x in a..b, (f x - c) ^ 2 :=
      integral_nonneg (meshPoint_mono N (Nat.le_succ i)) (fun x _ => sq_nonneg _)
    rw [he, integral_add (hgi.sub (hfi.const_mul _)) intervalIntegral.intervalIntegrable_const,
      integral_sub hgi (hfi.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      show b - a = 1 / (N : ℝ) from meshPoint_span N i] at hh
    have hc : (∫ x in a..b, f x) = c / N := by
      apply (eq_div_iff hNr.ne').mpr
      unfold c meshSlope
      exact mul_comm _ _
    rw [hc] at hh
    have hs := mul_le_mul_of_nonneg_left hh hNr.le
    have he₁ : (N : ℝ) * ((2 * c) * (c / N)) = 2 * c ^ 2 := by field_simp
    have he₂ : (N : ℝ) * ((1 / (N : ℝ)) * c ^ 2) = c ^ 2 := by field_simp
    change c ^ 2 ≤ N * ∫ x in a..b, g x
    nlinarith only [hs, he₁, he₂]
  have hs := sum_le_sum hpoint
  rw [← mul_sum, sum_integral_adjacent_intervals (fun i hi =>
    mesh_piece hN hi integral_sq_decaySlope.1), meshPoint_self hN] at hs
  have hz : meshPoint N 0 = 0 := by simp [meshPoint]
  rw [hz, integral_sq_decaySlope.2] at hs
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) * N)).mpr
  linarith only [hs]

private lemma prefix_decaySlope {init xs : List ℝ} (hxs : GreedyFrom B2 init xs)
    {N : ℕ} (hN : 2 ≤ N) (hw : init.length + N < xs.length) (α : ℝ)
    (S : Finset ℕ) (hS : S ⊆ range N) :
    ∑ i ∈ S, -tx (fun u => Qp xs (α + u)) N i ≤
      (∑ i ∈ range S.card, meshSlope N i) + N * (gapExcess init.length xs.length N + 1 / N) := by
  have hN' : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by positivity
  have hn : S.card ≤ N := (card_le_card hS).trans_eq (card_range _)
  rw [sum_meshSlope hN' hn]
  let p : ℝ := (S.card : ℝ) / N
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := (div_le_one hNr).mpr (by exact_mod_cast hn)
  have hε := gapExcess_ge_zero hN' hw
  have hη : 0 ≤ gapExcess init.length xs.length N + 1 / N := by positivity
  by_cases h0 : S.card = 0
  · rw [card_eq_zero.mp h0]
    simp only [sum_empty, card_empty, meshPoint, Nat.cast_zero, zero_div, integral_same, mul_zero, zero_add]
    exact mul_nonneg hNr.le hη
  by_cases h1 : S.card = N
  · have he : S = range N := eq_of_subset_of_card_le hS (by rw [card_range, h1])
    have hp (u : ℝ) : Qp xs (α + (u + 1)) = Qp xs (α + u) := by rw [← add_assoc, Qp_per]
    rw [he, sum_neg_distrib, sum_tx_zero hp hN, neg_zero, card_range, meshPoint_self hN',
      integral_decaySlope_zero, mul_zero, zero_add]
    exact mul_nonneg hNr.le hη
  have hcard : 0 < S.card := by omega
  let P := ∫ x in (0 : ℝ)..p, decaySlope x
  have hmain : (∑ i ∈ S, -tx (fun u => Qp xs (α + u)) N i) / N ≤
      P + (gapExcess init.length xs.length N + 1 / N) := by
    dsimp only [P]
    rw [integral_decaySlope_from_zero hp0 hp1]
    have hp : 0 < p := div_pos (by exact_mod_cast hcard) hNr
    rw [decayLog_eq hp]
    by_cases hd : p ≤ decayCut
    · rw [if_pos hd]
      have hw' := sum_neg_tx_le_weightedEnvelope hxs hN hw α S hS hcard
      change _ ≤ 2 * p * (1 + Real.log (1 / (2 * p))) - decayDelta * p + p ^ 2 / 2 +
        gapExcess init.length xs.length N + 1 / N at hw'
      linarith only [hw', mul_le_mul_of_nonneg_right decayCut_le_delta hp.le]
    have ha := sum_neg_tx_le_ageEnvelope hxs hN hw α S hS hcard (by omega)
    change _ ≤ 2 * jumpEnvelope p - min p (1 - p) ^ 2 / 2 + gapExcess init.length xs.length N +
      1 / (2 * N) at ha
    rw [if_neg hd]
    by_cases hh : p ≤ 1 / 2
    · rw [if_pos hh]
      rw [jumpEnvelope, if_pos hh, min_eq_left (by linarith)] at ha
      linarith only [ha, show (1 : ℝ) / (2 * N) ≤ 1 / N by
        rw [← div_div]; gcongr; norm_num]
    · rw [if_neg hh]
      rw [jumpEnvelope, if_neg hh, min_eq_right (by linarith)] at ha
      linarith only [ha, show (1 : ℝ) / (2 * N) ≤ 1 / N by
        rw [← div_div]; gcongr; norm_num]
  have h := (div_le_iff₀ hNr).mp hmain
  change _ ≤ (N : ℝ) * P + N * (gapExcess init.length xs.length N + 1 / N)
  linarith only [h, show ∀ x y : ℝ, (x + y) * N = N * x + N * y by intro x y; ring]

/-- Energy per Haar level on a shifted mesh, with summable errors on interior scales. -/
theorem mesh_moment_le_decay {init xs : List ℝ} (hxs : GreedyFrom B2 init xs)
    {N : ℕ} (hN : 2 ≤ N) (hw : init.length + N < xs.length)
    (α : ℝ) (hε : gapExcess init.length xs.length N ≤ 1)
    {R : ℝ} (hR : 0 ≤ R) :
    (∑ i ∈ range N, tx (fun u => Qp xs (α + u)) N i ^ 2) / (2 * N) ≤
      1219 / 500 + (R + 3) * (gapExcess init.length xs.length N + 1 / N) +
        9 / 2 * Real.exp (-R / 3) := by
  have hN' : 0 < N := by omega
  let Q (u : ℝ) := Qp xs (α + u)
  let z (i : ℕ) := -tx Q N i
  have hper (u : ℝ) : Q (u + 1) = Q u := by simp only [Q, ← add_assoc, Qp_per]
  have hz0 : ∑ i ∈ range N, z i = 0 := by simp only [z, sum_neg_distrib, sum_tx_zero hper hN, neg_zero]
  have hc0 : ∑ i ∈ range N, meshSlope N i = 0 := by
    rw [sum_meshSlope hN' le_rfl, meshPoint_self hN', integral_decaySlope_zero, mul_zero]
  have hzlo (i : ℕ) (_hi : i ∈ range N) : -3 ≤ z i := by
    have hh := tx_le_log (mesh_chordBound hxs hN' hw α hε) (by norm_num) hN i
    exact neg_le_neg hh
  have hm := sum_sq_div_le_of_prefix_control hN' z (meshSlope N) hR hz0 hc0 hzlo
    (prefix_decaySlope hxs hN hw α) (fun t _ => mesh_stopLoss_bound hxs hN hw α hε t)
  simp only [z, Q, neg_sq] at hm
  have hb := sum_sq_meshSlope hN'
  have hcoef : (8 / 3 : ℝ) - decayCut ^ 2 ≤ 1219 / 500 := by norm_num [decayCut]
  linarith only [hm, hb, hcoef]

end GreedyDiscrepancy.Circle
