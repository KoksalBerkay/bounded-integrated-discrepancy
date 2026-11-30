import GreedyDiscrepancy.Circle
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Example: sums of chordal distances (Riesz `s = −1` on the circle)

`chordK u = −|2 sin(π u)|` is minus the distance between `e^{2πiu}` and `1`. The greedy step for
`chordK` maximises the sum of distances `Σ_k |z − z_k|` on the unit circle. It satisfies
`Kernel chordK (2π)`, so for every greedy sequence started from an arbitrary list of `m` points the
potential `Σ_k |e^{2πit} − e^{2πix_k}|` has oscillation at most `2π (1 + m/2)` at all times.
-/

namespace GreedyDiscrepancy
namespace Circle

open Real

/-- Minus the chordal distance `|e^{2πiu} − 1| = |2 sin(πu)|`. -/
noncomputable def chordK (u : ℝ) : ℝ := -(2 * |Real.sin (π * u)|)

lemma chordK_eq_on {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : chordK u = -(2 * Real.sin (π * u)) := by
  have : 0 ≤ Real.sin (π * u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  simp [chordK, abs_of_nonneg this]

lemma sin_pi_mul_concave : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) fun u => Real.sin (π * u) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hc := strictConcaveOn_sin_Icc.concaveOn.2
    (⟨by nlinarith [Real.pi_pos, hx.1], by nlinarith [Real.pi_pos, hx.2]⟩ :
      π * x ∈ Set.Icc 0 π)
    (⟨by nlinarith [Real.pi_pos, hy.1], by nlinarith [Real.pi_pos, hy.2]⟩ :
      π * y ∈ Set.Icc 0 π) ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  have : π * (a * x + b * y) = a * (π * x) + b * (π * y) := by ring
  rw [this]
  exact hc

lemma chordK_kernel : Kernel chordK (2 * π) where
  periodic := by
    intro u
    simp only [chordK, mul_add, mul_one, Real.sin_add_pi, abs_neg]
  convex := by
    have h := (sin_pi_mul_concave.neg).smul (by norm_num : (0 : ℝ) ≤ 2)
    refine h.congr ?_
    intro u hu
    simp only [Pi.neg_apply, smul_eq_mul]
    rw [chordK_eq_on hu.1 hu.2]; ring
  slope0 := by
    intro w h0 h1
    rw [chordK_eq_on (u := w) h0 h1, chordK_eq_on (u := 0) le_rfl zero_le_one]
    have := Real.sin_le (by positivity : 0 ≤ π * w)
    simp only [mul_zero, Real.sin_zero, neg_zero, zero_sub]; nlinarith
  slope1 := by
    intro w h0 h1
    rw [chordK_eq_on (u := 1 - w) (by linarith) (by linarith),
      chordK_eq_on (u := 0) le_rfl zero_le_one]
    have e : π * (1 - w) = π - π * w := by ring
    rw [e, Real.sin_pi_sub]
    have := Real.sin_le (by positivity : 0 ≤ π * w)
    simp only [mul_zero, Real.sin_zero, neg_zero, zero_sub]; nlinarith

/-- **Sums of distances on the circle.** For greedy maximisation of `Σ_k |z − z_k|` started from
an arbitrary list of `m` points, `Σ_k |2 sin π(s − x_k)| − Σ_k |2 sin π(t − x_k)| ≤ 2π (1 + m/2)`
for all `s, t` and at all times. -/
theorem chordal_osc {init xs : List ℝ} (hxs : GreedyFrom chordK init xs) (s t : ℝ) :
    pot chordK xs t - pot chordK xs s ≤ 2 * π + 2 * π / 2 * init.length :=
  circle_osc chordK_kernel hxs s t

end Circle
end GreedyDiscrepancy
