import GreedyDiscrepancy.EnergyDecayAge
import Mathlib.Algebra.BigOperators.Intervals

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Finset MeasureTheory Cover

/-- The seed-dependent chord excess for a window of one mesh period. -/
noncomputable def gapExcess (m n N : ℕ) : ℝ :=
  (m : ℝ) ^ 2 / (4 * ((n : ℝ) - m - N) * (1 / N))

private lemma gapExcess_nonneg {m n N : ℕ} (hN : 0 < N) (h : m + N < n) :
    0 ≤ gapExcess m n N := by
  have hn : (m : ℝ) + N < n := by exact_mod_cast h
  have hp : (0 : ℝ) < n - m - N := by linarith
  unfold gapExcess
  positivity

private lemma sum_range_cast (k : ℕ) : ∑ i ∈ range k, (i : ℝ) = (k : ℝ) * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

private lemma sum_gapProfile_le {N k : ℕ} (M : ℕ → ℕ) (hM : ∀ i ∈ range k, 0 < M i)
    (hsum : ∑ i ∈ range k, M i = N) :
    ∑ i ∈ range k, gapProfile (M i) ≤ (N : ℝ) - k := by
  have hs : ∑ i ∈ range k, (M i : ℝ) = N := by exact_mod_cast hsum
  calc
    _ ≤ ∑ i ∈ range k, ((M i : ℝ) - 1) :=
      sum_le_sum fun i hi => gapProfile_le_length (hM i hi)
    _ = _ := by simp [sum_sub_distrib, hs]

private lemma cost_remove_excess {N k : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε)
    (M : ℕ → ℕ) (hM : ∀ i ∈ range k, 0 < M i) (hsum : ∑ i ∈ range k, M i = N) :
    (∑ i ∈ range k, ((2 + ε) * gapProfile (M i) - (i : ℝ) * ((M i : ℝ) - 1) / N)) / N ≤
      (∑ i ∈ range k, (2 * gapProfile (M i) - (i : ℝ) * ((M i : ℝ) - 1) / N)) / N + ε := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have he : ∑ i ∈ range k, ε * gapProfile (M i) ≤ ε * N := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_gapProfile_le M hM hsum).trans (sub_le_self _ (Nat.cast_nonneg _))) hε
  apply (div_le_iff₀ hNr).2
  rw [add_mul, div_mul_cancel₀ _ hNr.ne']
  simp_rw [show ∀ g a : ℝ, (2 + ε) * g - a = (2 * g - a) + ε * g by intro g a; ring]
  rw [sum_add_distrib]
  linarith only [he]

/-- The basic logarithmic comparison profile for mesh jump partial sums. -/
noncomputable def jumpEnvelope (p : ℝ) : ℝ :=
  if p ≤ 1 / 2 then p * (1 + Real.log (1 / (2 * p))) else 1 - p

private lemma nontrivial_range {k : ℕ} {M : ℕ → ℕ} (hM : ∀ i ∈ range k, 0 < M i)
    (hord : ∀ i < k, ∀ j < k, i < j → M i = 1 → M j = 1) :
    (range k).filter (fun i => 1 < M i) = range ((range k).filter (fun i => 1 < M i)).card := by
  let S := (range k).filter (fun i => 1 < M i)
  have hk : S.card ≤ k := by simpa using card_le_card (filter_subset (fun i => 1 < M i) (range k))
  symm
  apply eq_of_subset_of_card_le _ (by simp)
  intro i hi
  have hi' : i < S.card := mem_range.mp hi
  have hik := hi'.trans_le hk
  refine mem_filter.mpr ⟨mem_range.mpr hik, ?_⟩
  by_contra! hMi
  have he : M i = 1 := by have := hM i (mem_range.mpr hik); omega
  have hsub : S ⊆ range i := by
    intro j hj
    obtain ⟨hj, hj'⟩ := mem_filter.mp hj
    apply mem_range.mpr
    by_contra! hij
    rcases lt_or_eq_of_le hij with hij | rfl
    · have := hord i hik j (mem_range.mp hj) hij he
      omega
    · omega
  have := card_le_card hsub
  simp only [card_range] at this
  omega

private lemma sum_nontrivial_width {k N : ℕ} (M : ℕ → ℕ) (hM : ∀ i ∈ range k, 0 < M i)
    (hsum : ∑ i ∈ range k, M i = N) :
    ∑ i ∈ (range k).filter (fun i => 1 < M i), ((M i : ℝ) - 1) = (N : ℝ) - k := by
  have hs : ∑ i ∈ range k, (M i : ℝ) = N := by exact_mod_cast hsum
  rw [sum_filter]
  calc
    _ = ∑ i ∈ range k, ((M i : ℝ) - 1) := by
      apply sum_congr rfl
      intro i hi
      split
      · rfl
      · have he : M i = 1 := by have := hM i hi; omega
        simp [he]
    _ = _ := by simp [sum_sub_distrib, hs]

private lemma bare_cost_le_ageEnvelope {N k : ℕ} (hk : 0 < k) (hkN : k < N)
    (M : ℕ → ℕ) (hM : ∀ i ∈ range k, 0 < M i) (hsum : ∑ i ∈ range k, M i = N)
    (hord : ∀ i < k, ∀ j < k, i < j → M i = 1 → M j = 1) :
    (∑ i ∈ range k, (2 * gapProfile (M i) - (i : ℝ) * ((M i : ℝ) - 1) / N)) / N ≤
      2 * jumpEnvelope ((k : ℝ) / N) - min ((k : ℝ) / N) (1 - (k : ℝ) / N) ^ 2 / 2 +
        1 / (2 * N) := by
  let S := (range k).filter (fun i => 1 < M i)
  let b := S.card
  let p := (k : ℝ) / N
  let q := 1 - p
  let c := (b : ℝ) / N
  let d := min p q
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkN' : (k : ℝ) < N := by exact_mod_cast hkN
  have hp : 0 < p := div_pos hk0 hN
  have hp' : p < 1 := (div_lt_one hN).mpr hkN'
  have hq : 0 < q := sub_pos.mpr hp'
  have hd : 0 < d := lt_min hp hq
  have hstr : S = range b := nontrivial_range hM hord
  have hwidth : ∑ i ∈ S, ((M i : ℝ) - 1) = (N : ℝ) - k :=
    sum_nontrivial_width M hM hsum
  have hc0 : 0 ≤ c := div_nonneg (Nat.cast_nonneg b) hN.le
  have hcp : c ≤ p := by
    have hk' : b ≤ k := (card_le_card (filter_subset (fun i => 1 < M i) (range k))).trans_eq (card_range _)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hk') hN.le
  have hmulq : q * (N : ℝ) = (N : ℝ) - k := by
    simp only [q, p, sub_mul, one_mul, div_mul_cancel₀ _ hN.ne']
  have hcq : c ≤ q := by
    apply (div_le_iff₀ hN).mpr
    rw [hmulq, ← hwidth]
    calc
      (b : ℝ) = ∑ _i ∈ S, (1 : ℝ) := by simp [b]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have h : (2 : ℝ) ≤ M i := by exact_mod_cast (mem_filter.mp hi).2
        linarith
  have hcd : c ≤ d := le_min hcp hcq
  have hdhalf : d ≤ 1 / 2 := by
    by_cases h : p ≤ 1 / 2
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by dsimp [q]; linarith)
  let v := 1 + q / d
  have hv : 2 ≤ v := by
    have := (le_div_iff₀ hd).mpr (show 1 * d ≤ q by rw [one_mul]; exact min_le_right p q)
    dsimp [v]
    linarith
  have hv0 : 0 < v := by linarith
  have hmv : (∑ i ∈ S, (M i : ℝ)) = (b : ℝ) + q * N := by
    rw [hmulq, ← hwidth, sum_sub_distrib]
    simp [b]
  have hterm (i : ℕ) (hi : i ∈ S) :
      gapProfile (M i) ≤ Real.log (v / 2) + (M i : ℝ) / v := by
    have hi' := (mem_filter.mp hi).2
    have hMi : (0 : ℝ) < M i := by exact_mod_cast (show 0 < M i by omega)
    have hl := Real.log_le_sub_one_of_pos (div_pos hMi hv0)
    rw [Real.log_div hMi.ne' hv0.ne'] at hl
    rw [gapProfile, if_neg (by omega), Real.log_div hMi.ne' (by norm_num),
      Real.log_div hv0.ne' (by norm_num)]
    linarith
  let L := Real.log (v / 2)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hLinv : 1 / 2 ≤ L + 1 / v := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (v / 2)⁻¹)
    rw [Real.log_inv, inv_div] at h
    have hh : (2 : ℝ) / v = 2 * (1 / v) := by ring
    have hh' : (1 : ℝ) / v ≤ 1 / 2 := by
      apply (div_le_iff₀ hv0).mpr
      linarith
    linarith only [h, hh, hh']
  have hsumg : (∑ i ∈ range k, gapProfile (M i)) / N ≤ c * L + (c + q) / v := by
    have hzero : (∑ i ∈ range k, gapProfile (M i)) = ∑ i ∈ S, gapProfile (M i) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i hi
      split
      · rfl
      · have he : M i = 1 := by have := hM i hi; omega
        simp [gapProfile, he]
    rw [hzero]
    calc
      _ ≤ (∑ i ∈ S, (L + (M i : ℝ) / v)) / N :=
        div_le_div_of_nonneg_right (sum_le_sum hterm) hN.le
      _ = _ := by
        rw [sum_add_distrib, ← sum_div, hmv, sum_const, nsmul_eq_mul]
        change ((b : ℝ) * L + ((b : ℝ) + q * N) / v) / N = _
        dsimp [c]
        field_simp
  have hpen : (∑ i ∈ range k, (i : ℝ) * ((M i : ℝ) - 1) / N) / N ≥
      c ^ 2 / 2 - c / (2 * N) := by
    have hg : (∑ i ∈ S, (i : ℝ) / N) ≤ ∑ i ∈ range k, (i : ℝ) * ((M i : ℝ) - 1) / N := by
      rw [sum_filter]
      apply sum_le_sum
      intro i hi
      split
      · rename_i he
        have hMi : (2 : ℝ) ≤ M i := by exact_mod_cast he
        apply div_le_div_of_nonneg_right _ hN.le
        calc
          (i : ℝ) = (i : ℝ) * 1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      · have hMi : (1 : ℝ) ≤ M i := by exact_mod_cast hM i hi
        exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hMi)) hN.le
    calc
      _ = (∑ i ∈ S, (i : ℝ) / N) / N := by
        rw [hstr, ← sum_div, sum_range_cast]
        dsimp [c]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right hg hN.le
  have hvd : (d + q) / v = d := by
    apply (div_eq_iff hv0.ne').mpr
    dsimp [v]
    field_simp
  have hmono : 2 * (c * L + (c + q) / v) - c ^ 2 / 2 ≤ 2 * d * (1 + L) - d ^ 2 / 2 := by
    have he : (c + q) / v = d - (d - c) / v := by linarith only [hvd, add_div c q v, add_div d q v, sub_div d c v]
    rw [he]
    have hdiff : 0 ≤ (d - c) * (2 * (L + 1 / v) - (d + c) / 2) :=
      mul_nonneg (sub_nonneg.mpr hcd) (by linarith)
    nlinarith only [hdiff, show (d - c) / v = (d - c) * (1 / v) by ring]
  have hdL : d * (1 + L) = jumpEnvelope p := by
    by_cases h : p ≤ 1 / 2
    · have hpq : p ≤ q := by dsimp [q]; linarith
      have hdp : d = p := min_eq_left hpq
      have hvl : v / 2 = 1 / (2 * p) := by
        dsimp [v]
        rw [hdp]
        dsimp [q]
        field_simp
        ring
      simp only [jumpEnvelope, if_pos h, L, hvl, hdp]
    · have hqp : q ≤ p := by dsimp [q]; linarith
      have hdq : d = q := min_eq_right hqp
      have hvl : v / 2 = 1 := by dsimp [v]; rw [hdq, div_self hq.ne']; norm_num
      simp only [jumpEnvelope, if_neg h, L, hvl, Real.log_one, add_zero, mul_one, hdq, q]
  rw [sum_sub_distrib, ← mul_sum, sub_div, mul_div_assoc]
  have he : c / (2 * N) ≤ 1 / (2 * N) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith only [hsumg, hpen, hmono, hdL, he]

/-- The first age-dependent upper bound for a normalized partial sum of negative jumps. -/
theorem sum_neg_tx_le_ageEnvelope {init xs : List ℝ} (hxs : GreedyFrom B2 init xs)
    {N : ℕ} (hN : 2 ≤ N) (hw : init.length + N < xs.length)
    (α : ℝ) (S : Finset ℕ) (hS : S ⊆ range N) (hk : 0 < S.card) (hkN : S.card < N) :
    (∑ i ∈ S, -tx (fun t => Qp xs (α + t)) N i) / N ≤
      2 * jumpEnvelope ((S.card : ℝ) / N) -
        min ((S.card : ℝ) / N) (1 - (S.card : ℝ) / N) ^ 2 / 2 +
        gapExcess init.length xs.length N + 1 / (2 * N) := by
  obtain ⟨M, hM, hsum, hord, hb⟩ := sum_neg_tx_le_ranked_gaps hxs hN hw α S hS hk
  have hN' : 0 < N := by omega
  have hNr : (0 : ℝ) ≤ N := by positivity
  have hi := cost_remove_excess hN' (gapExcess_nonneg hN' hw) M hM hsum
  have hj := bare_cost_le_ageEnvelope hk hkN M hM hsum hord
  have hb' := div_le_div_of_nonneg_right hb hNr
  change _ ≤ (∑ i ∈ range S.card, ((2 + gapExcess init.length xs.length N) *
    gapProfile (M i) - (i : ℝ) * ((M i : ℝ) - 1) / N)) / N at hb'
  linarith only [hi, hj, hb']

/-- Positive tuning parameter for the weighted age bound. -/
noncomputable def decayGamma : ℝ := (Real.exp (1 / 2) - 1)⁻¹

/-- Improvement in the left part of the logarithmic envelope. -/
noncomputable def decayDelta : ℝ := 1 + 2 * Real.log (decayGamma / 2)

private lemma decayGamma_pos : 0 < decayGamma := by
  have := Real.exp_lt_exp.mpr (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Real.exp_zero] at this
  exact inv_pos.mpr (sub_pos.mpr this)

private lemma decayGamma_log_diff :
    Real.log (decayGamma + 1) - Real.log decayGamma = 1 / 2 := by
  have hp := decayGamma_pos
  rw [← Real.log_div (by positivity : decayGamma + 1 ≠ 0) hp.ne']
  have h : Real.exp (1 / 2) - 1 ≠ 0 := by
    have := Real.exp_lt_exp.mpr (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Real.exp_zero] at this
    linarith
  rw [show (decayGamma + 1) / decayGamma = Real.exp (1 / 2) by
    unfold decayGamma
    field_simp [h]
    ring, Real.log_exp]

private lemma sum_log_mesh_lower {γ : ℝ} (hγ : 0 < γ) {k : ℕ} (hk : 0 < k) :
    (k : ℝ) * (∫ t in (0 : ℝ)..1, Real.log (γ + t)) ≤
      (∑ i ∈ range k, Real.log (γ + (i : ℝ) / k)) + (Real.log (γ + 1) - Real.log γ) := by
  let a (i : ℕ) : ℝ := (i : ℝ) / k
  let f (u : ℝ) := Real.log (γ + u)
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have ha (i : ℕ) : a i ≤ a (i + 1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hkr.le
  have ha0 (i : ℕ) : 0 ≤ a i := by dsimp [a]; positivity
  have hfa (i : ℕ) : IntervalIntegrable f volume (a i) (a (i + 1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (ha i)]
    refine ((continuous_const.add continuous_id).continuousOn).log ?_
    intro u hu
    exact (add_pos_of_pos_of_nonneg hγ ((ha0 i).trans hu.1)).ne'
  have hI (i : ℕ) :
      (∫ u in a i..a (i + 1), f u) ≤ (1 / (k : ℝ)) * f (a (i + 1)) := by
    calc
      _ ≤ ∫ _u in a i..a (i + 1), f (a (i + 1)) := by
        apply intervalIntegral.integral_mono_on (ha i) (hfa i) intervalIntegrable_const
        intro u hu
        have hp : 0 < γ + u := add_pos_of_pos_of_nonneg hγ ((ha0 i).trans hu.1)
        exact Real.log_le_log hp (by linarith [hu.2])
      _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        congr 1
        simp only [a, Nat.cast_add, Nat.cast_one, add_div]
        ring
  have hs := sum_le_sum (s := range k) (fun i _ => hI i)
  have h0 : a 0 = 0 := by simp [a]
  have h1 : a k = 1 := by simp [a, hkr.ne']
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hfa i), h0, h1, ← mul_sum] at hs
  have htel := sum_range_sub (fun i => f (a i)) k
  rw [sum_sub_distrib, h0, h1] at htel
  have hscale := (le_div_iff₀ hkr).mp (by simpa only [one_div, ← div_eq_inv_mul] using hs)
  simpa only [f, a, add_zero, mul_comm (k : ℝ)] using
    (show (k : ℝ) * (∫ u in (0 : ℝ)..1, f u) ≤
      (∑ i ∈ range k, f (a i)) + (f 1 - f 0) by linarith only [htel, hscale])

private lemma bare_cost_le_weightedEnvelope {N k : ℕ} (hk : 0 < k) (hN : 0 < N)
    (M : ℕ → ℕ) (hM : ∀ i ∈ range k, 0 < M i) (hsum : ∑ i ∈ range k, M i = N) :
    let p := (k : ℝ) / N
    (∑ i ∈ range k, (2 * gapProfile (M i) - (i : ℝ) * ((M i : ℝ) - 1) / N)) / N ≤
      2 * p * (1 + Real.log (1 / (2 * p))) - decayDelta * p + p ^ 2 / 2 + 1 / N := by
  dsimp only
  let p := (k : ℝ) / N
  let γ := decayGamma
  let f (i : ℕ) := Real.log (γ + (i : ℝ) / k)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hp : 0 < p := div_pos hkr hNr
  have hγ : 0 < γ := decayGamma_pos
  have hs (i : ℕ) : γ * p + (i : ℝ) / N = p * (γ + (i : ℝ) / k) := by
    dsimp [p]
    field_simp
  have hpoint (i : ℕ) (hi : i ∈ range k) :
      2 * gapProfile (M i) - (i : ℝ) * ((M i : ℝ) - 1) / N ≤
        -2 * Real.log p - 2 * f i + γ * p * (M i : ℝ) + (i : ℝ) / N := by
    let a := γ * p + (i : ℝ) / N
    have hMi : (0 : ℝ) < M i := by exact_mod_cast hM i hi
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < (M i : ℝ) / 2 := by positivity
    have hl := Real.log_le_sub_one_of_pos (mul_pos ha hb)
    rw [Real.log_mul ha.ne' hb.ne'] at hl
    have he : Real.log a = Real.log p + f i := by
      rw [show a = p * (γ + (i : ℝ) / k) from hs i, Real.log_mul hp.ne' (by positivity)]
    rw [he] at hl
    have hh := gapProfile_le_log (M i)
    dsimp [a] at hl
    nlinarith only [hl, hh, show (i : ℝ) * ((M i : ℝ) - 1) / N =
      ((i : ℝ) / N) * ((M i : ℝ) - 1) by ring]
  have hsumr : ∑ i ∈ range k, (M i : ℝ) = N := by exact_mod_cast hsum
  have hsums :
      ∑ i ∈ range k, (-2 * Real.log p - 2 * f i + γ * p * (M i : ℝ) + (i : ℝ) / N) =
        (k : ℝ) * (-2 * Real.log p) - 2 * (∑ i ∈ range k, f i) + γ * p * N +
          (k : ℝ) * (k - 1) / 2 / N := by
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
      ← mul_sum, ← sum_div, hsumr, sum_range_cast]
  have hsum' := div_le_div_of_nonneg_right (sum_le_sum hpoint) hNr.le
  rw [hsums] at hsum'
  have hrewrite :
      ((k : ℝ) * (-2 * Real.log p) - 2 * (∑ i ∈ range k, f i) + γ * p * N +
        (k : ℝ) * (k - 1) / 2 / N) / N =
        -2 * p * Real.log p - 2 * (∑ i ∈ range k, f i) / N + γ * p +
          p ^ 2 / 2 - p / (2 * N) := by
    dsimp [p]
    field_simp [hNr.ne']
    ring
  rw [hrewrite] at hsum'
  have hlog := sum_log_mesh_lower hγ hk
  change (k : ℝ) * (∫ u in (0 : ℝ)..1, Real.log (γ + u)) ≤
    (∑ i ∈ range k, f i) + (Real.log (decayGamma + 1) - Real.log decayGamma) at hlog
  rw [decayGamma_log_diff] at hlog
  have hI : (∫ u in (0 : ℝ)..1, Real.log (γ + u)) =
      Real.log γ + (γ + 1) / 2 - 1 := by
    rw [intervalIntegral.integral_comp_add_left, add_zero, integral_log]
    change (γ + 1) * Real.log (decayGamma + 1) - γ * Real.log γ - (γ + 1) + γ = _
    have he : Real.log (decayGamma + 1) = Real.log γ + 1 / 2 := by
      linarith only [decayGamma_log_diff]
    rw [he]
    ring
  rw [hI] at hlog
  have hscaled := div_le_div_of_nonneg_right hlog hNr.le
  rw [mul_div_right_comm, show (k : ℝ) / N = p from rfl, add_div (∑ i ∈ range k, f i) (1 / 2) (N : ℝ)] at hscaled
  have hδ : decayDelta = 1 + 2 * (Real.log γ - Real.log 2) := by
    unfold decayDelta
    rw [Real.log_div hγ.ne' (by norm_num)]
  have hlogp : Real.log (1 / (2 * p)) = -Real.log 2 - Real.log p := by
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_mul (by norm_num) hp.ne']
    ring
  change _ ≤ 2 * p * (1 + Real.log (1 / (2 * p))) - decayDelta * p + p ^ 2 / 2 + 1 / N
  rw [hδ, hlogp]
  have herror : 2 * ((1 / 2 : ℝ) / N) = 1 / N := by ring
  rw [show 2 * (∑ i ∈ range k, f i) / N = 2 * ((∑ i ∈ range k, f i) / N) by ring] at hsum'
  nlinarith only [hsum', hscaled, herror, show 0 ≤ p / (2 * N) by positivity]

/-- The weighted age bound for normalized partial sums of negative mesh jumps. -/
theorem sum_neg_tx_le_weightedEnvelope {init xs : List ℝ} (hxs : GreedyFrom B2 init xs)
    {N : ℕ} (hN : 2 ≤ N) (hw : init.length + N < xs.length)
    (α : ℝ) (S : Finset ℕ) (hS : S ⊆ range N) (hk : 0 < S.card) :
    let p := (S.card : ℝ) / N
    (∑ i ∈ S, -tx (fun t => Qp xs (α + t)) N i) / N ≤
      2 * p * (1 + Real.log (1 / (2 * p))) - decayDelta * p + p ^ 2 / 2 +
        gapExcess init.length xs.length N + 1 / N := by
  obtain ⟨M, hM, hsum, _, hb⟩ := sum_neg_tx_le_ranked_gaps hxs hN hw α S hS hk
  have hN' : 0 < N := by omega
  have hNr : (0 : ℝ) ≤ N := by positivity
  have hi := cost_remove_excess hN' (gapExcess_nonneg hN' hw) M hM hsum
  have hj := bare_cost_le_weightedEnvelope hk hN' M hM hsum
  have hb' := div_le_div_of_nonneg_right hb hNr
  change _ ≤ (∑ i ∈ range S.card, ((2 + gapExcess init.length xs.length N) *
    gapProfile (M i) - (i : ℝ) * ((M i : ℝ) - 1) / N)) / N at hb'
  dsimp only at hj ⊢
  linarith only [hi, hj, hb']

end GreedyDiscrepancy.Circle
