import GreedyDiscrepancy.EnergySharpChord
import GreedyDiscrepancy.EnergyLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option warningAsError true

namespace GreedyDiscrepancy.Cover

open Circle MeasureTheory Finset

/-- Chord control at a fixed minimum arm length. -/
def LogChordBound (Q : ℝ → ℝ) (h B : ℝ) : Prop :=
  ∀ a t b : ℝ, h ≤ t - a → h ≤ b - t → b - a ≤ 1 →
    chordGap Q a t b ≤ B / 2 * logChordProfile (t - a) (b - t)

private lemma profile_end {h L : ℝ} (hh : 0 < h) (hL : h ≤ L - h) :
    logChordProfile h (L - h) = h * (1 + Real.log (L / (2 * h))) := by
  simp only [logChordProfile, min_eq_left hL, if_pos hh, add_sub_cancel]

private lemma chord_eq_left (Q : ℝ → ℝ) {a t b : ℝ}
    (hat : a < t) (hab : a < b) :
    chordGap Q a t b = (t - a) * (sl Q a b - sl Q a t) := by
  unfold chordGap sl
  field_simp [ne_of_gt (sub_pos.mpr hat), ne_of_gt (sub_pos.mpr hab)]
  ring

private lemma chord_eq_right (Q : ℝ → ℝ) {a t b : ℝ}
    (htb : t < b) (hab : a < b) :
    chordGap Q a t b = (b - t) * (sl Q t b - sl Q a b) := by
  unfold chordGap sl
  field_simp [ne_of_gt (sub_pos.mpr htb), ne_of_gt (sub_pos.mpr hab)]
  ring

/-- Compare the first and last cell slopes using the slope of the entire interval. -/
lemma chain_log {Q : ℝ → ℝ} {h B : ℝ} (hQ : LogChordBound Q h B) (hh : 0 < h)
    (hB : 0 ≤ B) (M : ℕ) (hM : 0 < M) (a : ℝ) (hL : (M : ℝ) * h ≤ 1) :
    sl Q (a + (M - 1 : ℝ) * h) (a + (M : ℝ) * h) - sl Q a (a + h) ≤
      B * (1 + Real.log ((M : ℝ) / 2)) := by
  by_cases hM' : M = 1
  · subst M
    simp only [Nat.cast_one, sub_self, zero_mul, add_zero, one_mul]
    have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    rw [show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    exact mul_nonneg hB (by linarith)
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
  set L : ℝ := (M : ℝ) * h with hLd
  have h2h : 2 * h ≤ L := mul_le_mul_of_nonneg_right hM2 hh.le
  have hratio : L / (2 * h) = (M : ℝ) / 2 := by
    rw [hLd]
    field_simp
  have hl := hQ a (a + h) (a + L) (by linarith) (by linarith) (by linarith)
  have hr := hQ a (a + L - h) (a + L) (by linarith) (by linarith) (by linarith)
  rw [chord_eq_left Q (by linarith) (by linarith), show a + h - a = h by ring,
    show a + L - (a + h) = L - h by ring, profile_end hh (by linarith), hratio] at hl
  rw [chord_eq_right Q (by linarith) (by linarith), show a + L - (a + L - h) = h by ring,
    show a + L - h - a = L - h by ring, logChordProfile_comm (L - h) h,
    profile_end hh (by linarith), hratio] at hr
  have hl' : sl Q a (a + L) - sl Q a (a + h) ≤ B / 2 * (1 + Real.log ((M : ℝ) / 2)) :=
    (mul_le_mul_iff_right₀ hh).mp (by linarith)
  have hr' : sl Q (a + L - h) (a + L) - sl Q a (a + L) ≤
      B / 2 * (1 + Real.log ((M : ℝ) / 2)) :=
    (mul_le_mul_iff_right₀ hh).mp (by linarith)
  rw [show a + ((M : ℝ) - 1) * h = a + L - h by rw [hLd]; ring]
  linarith

lemma tx_le_log {Q : ℝ → ℝ} {B : ℝ} {N : ℕ}
    (hQ : LogChordBound Q (1 / (N : ℝ)) B) (hB : 0 ≤ B) (hN : 2 ≤ N) (x : ℕ) :
    tx Q N x ≤ B := by
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlen : (2 : ℝ) * (1 / N) ≤ 1 := by
    rw [mul_one_div, div_le_one hN₀]
    exact hN₂
  have hc := chain_log hQ (by positivity) hB 2 (by omega) (((x : ℝ) - 1) / N)
    (by simpa using hlen)
  norm_num at hc
  have he : (x : ℝ) / N - (N : ℝ)⁻¹ + 2 * (N : ℝ)⁻¹ = (x : ℝ) / N + (N : ℝ)⁻¹ := by ring
  simpa [tx, sub_div, add_div, he] using hc

private noncomputable def cyclicLeft (Q : ℝ → ℝ) (N : ℕ) (x : ℕ) : ℝ :=
  sl Q (((x : ℝ) - 1) / N) ((x : ℝ) / N)

private lemma tx_eq_cyclicLeft (Q : ℝ → ℝ) (N x : ℕ) :
    tx Q N x = cyclicLeft Q N (x + 1) - cyclicLeft Q N x := by
  simp [tx, cyclicLeft]

private lemma cyclicLeft_add_period {Q : ℝ → ℝ} {N : ℕ}
    (hper : ∀ u, Q (u + 1) = Q u) (hN : 0 < N) (x : ℕ) :
    cyclicLeft Q N (x + N) = cyclicLeft Q N x := by
  have hN₀ : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hshift (a : ℝ) : (a + N) / N = a / N + 1 := by rw [add_div, div_self hN₀]
  simp only [cyclicLeft, Nat.cast_add]
  rw [show (x : ℝ) + N - 1 = ((x : ℝ) - 1) + N by ring, hshift, hshift]
  unfold sl
  rw [hper, hper, add_sub_add_right_eq_sub]

/-- Sum the cell-slope bounds over the cyclic gaps of a subset. -/
private lemma sum_neg_tx_le_gaps {Q : ℝ → ℝ} {B : ℝ} {N : ℕ}
    (hper : ∀ u, Q (u + 1) = Q u) (hQ : LogChordBound Q (1 / (N : ℝ)) B)
    (hB : 0 ≤ B) (hN : 2 ≤ N) (S : Finset ℕ) (hS : S ⊆ range N) (hk : 0 < S.card) :
    ∃ M : ℕ → ℕ, (∀ i ∈ range S.card, 0 < M i) ∧ (∑ i ∈ range S.card, M i) = N ∧
      (∑ x ∈ S, -tx Q N x) ≤ ∑ i ∈ range S.card, B * (1 + Real.log ((M i : ℝ) / 2)) := by
  let k := S.card
  -- `orderEmbOfFin` indexes `S.sort` (see `Finset.orderEmbOfFin_apply`).
  let e := S.orderEmbOfFin (rfl : S.card = k)
  let a := e ⟨0, hk⟩
  let s (i : ℕ) := if hi : i < k then e ⟨i, hi⟩ else a + N
  have hs₀ : s 0 = a := dif_pos hk
  have hsk : s k = a + N := dif_neg (Nat.lt_irrefl k)
  have hmem (i : Fin k) : e i ∈ S := Finset.orderEmbOfFin_mem _ _ _
  have hgrid (i : Fin k) : e i < N := Finset.mem_range.mp (hS (hmem i))
  have hstep (i : ℕ) (hi : i < k) : s i < s (i + 1) ∧ s (i + 1) ≤ s i + N := by
    dsimp only [s]
    by_cases hj : i + 1 < k
    · rw [dif_pos hi, dif_pos hj]
      exact ⟨e.strictMono (show (⟨i, hi⟩ : Fin k) < ⟨i + 1, hj⟩ from Nat.lt_succ_self i),
        by have := hgrid ⟨i + 1, hj⟩; omega⟩
    · rw [dif_pos hi, dif_neg hj]
      have ha : a ≤ e ⟨i, hi⟩ := e.monotone (Nat.zero_le i)
      have hiN := hgrid ⟨i, hi⟩
      omega
  let M (i : ℕ) := s (i + 1) - s i
  have hgap (i : ℕ) (hi : i < k) : 0 < M i ∧ M i ≤ N ∧ s i + M i = s (i + 1) := by
    have := hstep i hi
    dsimp [M]
    omega
  have hsum : ∑ i ∈ Finset.range k, M i = N := by
    have hcast : ∑ i ∈ Finset.range k, (M i : ℤ) = N := calc
      _ = ∑ i ∈ Finset.range k, ((s (i + 1) : ℤ) - s i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Int.ofNat_sub (Nat.le_of_lt (hstep i (Finset.mem_range.mp hi)).1)
      _ = N := by rw [Finset.sum_range_sub (fun i => (s i : ℤ)), hs₀, hsk, Nat.cast_add]; ring
    exact_mod_cast hcast
  have hindex (f : ℕ → ℝ) : ∑ i ∈ Finset.range k, f (s i) = ∑ x ∈ S, f x := by
    refine Finset.sum_bij (fun i hi => e ⟨i, Finset.mem_range.mp hi⟩) (fun i hi => hmem _) ?_ ?_ ?_
    · intro i hi j hj hij
      exact congrArg Fin.val (e.injective hij)
    · intro x hx
      let j := (S.orderIsoOfFin (rfl : S.card = k)).symm ⟨x, hx⟩
      exact ⟨j, Finset.mem_range.mpr j.isLt,
        congrArg Subtype.val ((S.orderIsoOfFin (rfl : S.card = k)).apply_symm_apply ⟨x, hx⟩)⟩
    · intro i hi
      dsimp only [s]
      rw [dif_pos (Finset.mem_range.mp hi)]
  have hcycle : ∑ i ∈ Finset.range k, (cyclicLeft Q N (s (i + 1)) - cyclicLeft Q N (s i + 1)) =
      ∑ x ∈ S, -tx Q N x := by
    have hshift : ∑ i ∈ Finset.range k, (cyclicLeft Q N (s (i + 1)) - cyclicLeft Q N (s i)) = 0 := by
      rw [Finset.sum_range_sub (fun i => cyclicLeft Q N (s i)), hs₀, hsk,
        cyclicLeft_add_period hper (by omega), sub_self]
    have hdiff := hindex (fun x => -tx Q N x)
    simp only [tx_eq_cyclicLeft, neg_sub, Finset.sum_sub_distrib] at hdiff ⊢
    rw [Finset.sum_sub_distrib] at hshift
    linarith
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hchain (i : ℕ) (hi : i ∈ Finset.range k) :
      cyclicLeft Q N (s (i + 1)) - cyclicLeft Q N (s i + 1) ≤
        B * (1 + Real.log ((M i : ℝ) / 2)) := by
    obtain ⟨hm, hmN, heq⟩ := hgap i (Finset.mem_range.mp hi)
    have hmN' : (M i : ℝ) ≤ N := by exact_mod_cast hmN
    have heq' : (s i : ℝ) + M i = s (i + 1) := by exact_mod_cast heq
    have hlen : (M i : ℝ) * (1 / N) ≤ 1 := by
      rw [mul_one_div]
      exact (div_le_iff₀ hN₀).2 (by simpa using hmN')
    have hc := chain_log hQ (by positivity) hB (M i) hm ((s i : ℝ) / N) hlen
    simp only [mul_one_div, ← add_div, heq', show (s i : ℝ) + (M i - 1) = (s (i + 1) : ℝ) - 1 by
      linarith] at hc
    simpa only [cyclicLeft, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, mul_right_comm] using hc
  refine ⟨M, fun i hi => (hgap i (Finset.mem_range.mp hi)).1, hsum, ?_⟩
  calc
    _ = ∑ i ∈ Finset.range k, (cyclicLeft Q N (s (i + 1)) - cyclicLeft Q N (s i + 1)) := hcycle.symm
    _ ≤ ∑ i ∈ Finset.range k, B * (1 + Real.log ((M i : ℝ) / 2)) := Finset.sum_le_sum hchain

private lemma integral_positive_part {z R : ℝ} (hz : -1 ≤ z) (hR : z ≤ R) :
    (∫ t in (-1 : ℝ)..R, max (z - t) 0) = (z + 1) ^ 2 / 2 := by
  have hc : Continuous (fun t : ℝ => max (z - t) 0) :=
    (continuous_const.sub continuous_id).max continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) z)
    (hc.intervalIntegrable z R)]
  have h₁ : (∫ t in (-1 : ℝ)..z, max (z - t) 0) = ∫ t in (-1 : ℝ)..z, (z - t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hz] at ht
    exact max_eq_left (sub_nonneg.mpr ht.2)
  have h₂ : (∫ t in z..R, max (z - t) 0) = ∫ _t in z..R, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hR] at ht
    exact max_eq_right (sub_nonpos.mpr ht.1)
  rw [h₁, h₂, intervalIntegral.integral_sub (f := fun _ : ℝ => z) (g := fun t : ℝ => t)
    intervalIntegrable_const (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

/-- Signed second moment from the average of the positive parts above each threshold. -/
private lemma moment_of_positive_parts (N : ℕ) (z : ℕ → ℝ)
    (hz : ∀ i ∈ range N, -1 ≤ z i) (hzero : ∑ i ∈ range N, z i = 0)
    (hpos : ∀ t : ℝ, 0 ≤ t → (∑ i ∈ range N, max (z i - t) 0) ≤ N * (Real.exp (-t) / 2)) :
    ∑ i ∈ range N, z i ^ 2 ≤ (N : ℝ) * (3 / 2) := by
  let S (t : ℝ) : ℝ := ∑ i ∈ range N, max (z i - t) 0
  let R : ℝ := ∑ i ∈ range N, |z i|
  have hR0 : 0 ≤ R := sum_nonneg fun _ _ => abs_nonneg _
  have hR (i : ℕ) (hi : i ∈ range N) : z i ≤ R :=
    (le_abs_self _).trans (single_le_sum (f := fun j => |z j|) (fun _ _ => abs_nonneg _) hi)
  have hneg (t : ℝ) (ht₁ : -1 ≤ t) (ht₂ : t ≤ 0) : S t ≤ N * ((1 - t) / 2) := by
    have hb (i : ℕ) (hi : i ∈ range N) :
        max (z i - t) 0 ≤ (-t) * (z i + 1) + (1 + t) * max (z i) 0 := by
      apply max_le
      · nlinarith [mul_le_mul_of_nonneg_left (le_max_left (z i) 0) (by linarith : 0 ≤ 1 + t)]
      · exact add_nonneg (mul_nonneg (by linarith) (by linarith [hz i hi]))
          (mul_nonneg (by linarith) (le_max_right _ _))
    calc
      S t ≤ ∑ i ∈ range N, ((-t) * (z i + 1) + (1 + t) * max (z i) 0) := sum_le_sum hb
      _ ≤ N * ((1 - t) / 2) := by
        have h0 := hpos 0 le_rfl
        simp only [sub_zero, neg_zero, Real.exp_zero] at h0
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, hzero]
        simp only [sum_const, card_range, nsmul_eq_mul, mul_one, zero_add]
        nlinarith [mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ 1 + t)]
  have hcont : Continuous S := continuous_finsetSum _ fun i _ =>
    (continuous_const.sub continuous_id : Continuous (fun t : ℝ => z i - t)).max continuous_const
  have hIneg : ∫ t in (-1 : ℝ)..0, S t ≤ (N : ℝ) * (3 / 4) := by
    calc
      _ ≤ ∫ t in (-1 : ℝ)..0, (N : ℝ) * ((1 - t) / 2) := by
        apply intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable _ _)
          ((by fun_prop : Continuous (fun t : ℝ => (N : ℝ) * ((1 - t) / 2))).intervalIntegrable _ _)
        intro t ht
        exact hneg t ht.1 ht.2
      _ = _ := by
        simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
        rw [intervalIntegral.integral_sub (f := fun _ : ℝ => 1) (g := fun t : ℝ => t)
          intervalIntegrable_const (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
        simp only [smul_eq_mul]
        ring
  have hIpos : ∫ t in (0 : ℝ)..R, S t ≤ (N : ℝ) / 2 := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..R, (N : ℝ) * (Real.exp (-t) / 2) := by
        apply intervalIntegral.integral_mono_on hR0 (hcont.intervalIntegrable _ _)
          ((by fun_prop : Continuous (fun t : ℝ => (N : ℝ) * (Real.exp (-t) / 2))).intervalIntegrable _ _)
        exact fun t ht => hpos t ht.1
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
          intervalIntegral.integral_comp_neg, integral_exp, neg_zero, Real.exp_zero]
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Real.exp_pos (-R)).le
        nlinarith
  have hI : (∫ t in (-1 : ℝ)..R, S t) = (∑ i ∈ range N, z i ^ 2) / 2 + N / 2 := by
    unfold S
    rw [intervalIntegral.integral_finsetSum (fun i _ =>
      ((continuous_const.sub continuous_id : Continuous (fun t : ℝ => z i - t)).max
        continuous_const).intervalIntegrable _ _)]
    calc
      _ = ∑ i ∈ range N, (z i ^ 2 / 2 + z i + 1 / 2) := by
        apply sum_congr rfl
        intro i hi
        rw [integral_positive_part (hz i hi) (hR i hi)]
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← sum_div, hzero]
        simp [div_eq_mul_inv]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-1) 0)
    (hcont.intervalIntegrable 0 R)] at hI
  linarith

/-- The average squared slope jump is bounded by `3 B² / 2`. -/
theorem sum_sq_le_log {Q : ℝ → ℝ} {B : ℝ} {N : ℕ}
    (hper : ∀ u, Q (u + 1) = Q u) (hQ : LogChordBound Q (1 / (N : ℝ)) B)
    (hB : 0 < B) (hN : 2 ≤ N) :
    ∑ x ∈ range N, tx Q N x ^ 2 ≤ (N : ℝ) * (3 / 2) * B ^ 2 := by
  let z (i : ℕ) := -(tx Q N i) / B
  have hz (i : ℕ) (hi : i ∈ range N) : -1 ≤ z i := by
    apply (le_div_iff₀ hB).mpr
    linarith [tx_le_log hQ hB.le hN i]
  have hzero : ∑ i ∈ range N, z i = 0 := by
    simp only [z, ← sum_div, sum_neg_distrib, sum_tx_zero hper hN, neg_zero, zero_div]
  have hpos (t : ℝ) (_ht : 0 ≤ t) :
      (∑ i ∈ range N, max (z i - t) 0) ≤ N * (Real.exp (-t) / 2) := by
    let S := (range N).filter (fun i => t < z i)
    have hsum : (∑ i ∈ range N, max (z i - t) 0) = ∑ i ∈ S, (z i - t) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : t < z i
      · simp [hi, max_eq_left (sub_nonneg.mpr hi.le)]
      · simp [hi, max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))]
    rw [hsum]
    by_cases hk : 0 < S.card
    · obtain ⟨M, hM, hsumM, hgap⟩ := sum_neg_tx_le_gaps hper hQ hB.le hN S
        (filter_subset _ _) hk
      have hm (i : ℕ) (hi : i ∈ range S.card) :
          1 + Real.log ((M i : ℝ) / 2) - t ≤ (M i : ℝ) * (Real.exp (-t) / 2) := by
        have hm' : (0 : ℝ) < (M i : ℝ) / 2 := by
          have : (0 : ℝ) < M i := by exact_mod_cast hM i hi
          positivity
        have he := Real.exp_pos t
        have hl := Real.log_le_sub_one_of_pos (div_pos hm' he)
        rw [Real.log_div hm'.ne' he.ne', Real.log_exp, show (M i : ℝ) / 2 / Real.exp t =
          (M i : ℝ) / 2 * Real.exp (-t) by rw [Real.exp_neg, div_eq_mul_inv (a := (M i : ℝ) / 2)]] at hl
        linarith only [hl, show (M i : ℝ) / 2 * Real.exp (-t) = M i * (Real.exp (-t) / 2) by ring]
      calc
        _ ≤ ∑ i ∈ range S.card, (1 + Real.log ((M i : ℝ) / 2) - t) := by
          rw [sum_sub_distrib, sum_sub_distrib]
          simp only [sum_const, card_range]
          apply sub_le_sub_right
          simp only [z, ← sum_div]
          apply (div_le_iff₀ hB).mpr
          rw [mul_comm, mul_sum]
          exact hgap
        _ ≤ ∑ i ∈ range S.card, (M i : ℝ) * (Real.exp (-t) / 2) :=
          sum_le_sum fun i hi => hm i hi
        _ = _ := by
          rw [← sum_mul]
          congr 1
          exact_mod_cast hsumM
    · rw [card_eq_zero.mp (by omega : S.card = 0), sum_empty]
      positivity
  have hb := moment_of_positive_parts N z hz hzero hpos
  simp only [z, div_pow, neg_sq, ← sum_div] at hb
  simpa [mul_assoc] using (div_le_iff₀ (pow_pos hB 2)).mp hb

end GreedyDiscrepancy.Cover
