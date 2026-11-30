import GreedyDiscrepancy.ConstQ1bForwardSplit
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Finset

/-- Logarithmic losses from very short intervals have a summable length weight. -/
theorem q1b_forward_log_sq {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ 2 ≤ 16 * Real.sqrt x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  let y := Real.sqrt (Real.sqrt x)
  have hy0 : 0 < y := Real.sqrt_pos.2 (Real.sqrt_pos.2 hx0)
  have hy2 : y ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hy4 : y ^ 4 = x := by
    calc
      y ^ 4 = (y ^ 2)^2 := by ring
      _ = x := by rw [hy2, Real.sq_sqrt hx0.le]
  have hylog : Real.log x = 4 * Real.log y := by
    rw [← hy4, Real.log_pow]
    norm_num
  have h := Real.log_le_sub_one_of_pos hy0
  have hnon : 0 ≤ Real.log x := Real.log_nonneg hx
  have hupper : Real.log x ≤ 4*y := by linarith only [hylog,h]
  have hs := mul_nonneg (sub_nonneg.mpr hupper) (add_nonneg (by positivity : 0 ≤ 4*y) hnon)
  nlinarith only [hs, hy2]

theorem q1b_forward_interval_log_loss {e h : ℝ} (he : 0 < e) (hle : e ≤ h) :
    e * Real.log (h/e)^2 ≤ 8 * (h+e) := by
  have hratio : 1 ≤ h/e := (le_div_iff₀ he).2 (by simpa using hle)
  have hlog := mul_le_mul_of_nonneg_left (q1b_forward_log_sq hratio) he.le
  have hx : (e * Real.sqrt (h/e))^2 = e*h := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ h/e)]
    field_simp
  have hs : (2*(e*Real.sqrt (h/e)))^2 ≤ (h+e)^2 := by
    nlinarith only [hx, sq_nonneg (h-e)]
  have hh : 0 < h := he.trans_le hle
  have hlin : 2*(e*Real.sqrt (h/e)) ≤ h+e := by
    by_contra! hc
    have hmul := mul_pos (sub_pos.mpr hc) (show 0 < 2*(e*Real.sqrt (h/e))+(h+e) by positivity)
    nlinarith only [hmul, hs]
  nlinarith only [hlog,hlin]

/-- Uniformly summing the mesh modulus costs only a constant at a refinement
with at most twice the number of original regular cells. -/
theorem q1b_forward_overlay_log_sum {ι : Type*} (s : Finset ι) (e : ι → ℝ) {h : ℝ}
    (he : ∀ i ∈ s, 0 < e i) (hh : ∀ i ∈ s, e i ≤ h)
    (hlen : ∑ i ∈ s, e i ≤ 1) (hcard : (s.card : ℝ)*h ≤ 2) :
    ∑ i ∈ s, e i * Real.log (h/e i)^2 ≤ 24 := by
  calc
    _ ≤ ∑ i ∈ s, 8*(h+e i) := sum_le_sum fun i hi => q1b_forward_interval_log_loss (he i hi) (hh i hi)
    _ = 8*((s.card : ℝ)*h+∑ i ∈ s, e i) := by rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ 24 := by linarith only [hlen,hcard]

/-- Contiguous forward charges differ from the physical band sum by the two
endpoint corrections. Both sequences are indexed from an arbitrary start. -/
theorem q1b_forward_octave_telescoping (Q B ψ : ℕ → ℝ) (a L : ℕ)
    (h : ∀ k, Q k = B k + ψ (k+1) - ψ k) :
    (∑ i ∈ range L, Q (a+i)) - (∑ i ∈ range L, B (a+i)) = ψ (a+L)-ψ a := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, sum_range_succ, h (a+L), show a+(L+1)=a+L+1 by omega]
    linarith only [ih]

theorem q1b_forward_octave_bound_of_endpoint (Q B ψ : ℕ → ℝ) (a L : ℕ) (C : ℝ)
    (h : ∀ k, Q k = B k + ψ (k+1) - ψ k)
    (h0 : |ψ a| ≤ C) (h1 : |ψ (a+L)| ≤ C)
    (hB : ∀ i < L, B (a+i) ≤ 1/18) :
    ∑ i ∈ range L, Q (a+i) ≤ (L : ℝ)/18+2*C := by
  have ht := q1b_forward_octave_telescoping Q B ψ a L h
  have hb : ∑ i ∈ range L, B (a+i) ≤ (L : ℝ)/18 := by
    calc
      _ ≤ ∑ _i ∈ range L, (1/18 : ℝ) := sum_le_sum fun i hi => hB i (mem_range.1 hi)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have ha := (abs_le.1 h0).1
  have hz := (abs_le.1 h1).2
  linarith only [ht,hb,ha,hz]

/-- The finite integrated square of the derivative of a cubic Hermite fit.
The three inputs are the gap mean slope and the two endpoint slopes. -/
theorem q1b_forward_hermite_modes (m l r g : ℝ) :
    g/2*(m^2+(r-l)^2/12+(3*(l+r-2*m))^2/180) =
      g*m^2/2+g*(r-l)^2/24+g*(l+r-2*m)^2/40 := by ring

/-- Subtracting a local derivative-jump budget exactly pays for the alternation
of the extremal two-coset octaves in their limiting states. -/
theorem q1b_forward_jump_phase_numbers :
    (1/45 : ℝ) - (3/10)*(2/9-1/3) = 1/18 ∧
    (4/45 : ℝ) - (3/10)*(1/3-2/9) = 1/18 := by norm_num

end GreedyDiscrepancy.Circle

#print axioms GreedyDiscrepancy.Circle.q1b_forward_overlay_log_sum
#print axioms GreedyDiscrepancy.Circle.q1b_forward_octave_bound_of_endpoint
#print axioms GreedyDiscrepancy.Circle.q1b_forward_hermite_modes
#print axioms GreedyDiscrepancy.Circle.q1b_forward_jump_phase_numbers
