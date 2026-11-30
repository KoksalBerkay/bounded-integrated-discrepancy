import GreedyDiscrepancy.LowerBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Trigonometric helper lemmas

* chord gaps of `A cos(ω t + φ)`: at most `|A| ω²/2 · (x−a)(b−x)` (`chordGap_cos_le`);
* orthogonality of `cos(2π m t)`, `sin(2π m t)` on `[0,1]`.
-/

namespace GreedyDiscrepancy
namespace Trig

open Real

/-- A function that is concave on `ℝ` has nonpositive chord gaps. -/
lemma chordGap_nonpos_of_concave {g : ℝ → ℝ} (hg : ConcaveOn ℝ Set.univ g) {a x b : ℝ}
    (hax : a < x) (hxb : x < b) : chordGap g a x b ≤ 0 := by
  have hL : 0 < b - a := by linarith
  set θ := (b - x) / (b - a) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hL.le
  have hθ1 : 0 ≤ 1 - θ := by rw [hθ, one_sub_div hL.ne']; exact div_nonneg (by linarith) hL.le
  have hc := hg.2 (Set.mem_univ a) (Set.mem_univ b) hθ0 hθ1 (by ring)
  have hx : θ • a + (1 - θ) • b = x := by
    simp only [smul_eq_mul, hθ]; field_simp; ring
  rw [hx] at hc
  simp only [smul_eq_mul] at hc
  unfold chordGap
  have : θ * g a + (1 - θ) * g b = ((b - x) * g a + (x - a) * g b) / (b - a) := by
    rw [hθ]; field_simp; ring
  linarith

lemma chordGap_sq (a x b : ℝ) (hab : a < b) :
    chordGap (fun t => t ^ 2) a x b = (x - a) * (b - x) := by
  have : b - a ≠ 0 := by linarith
  unfold chordGap; field_simp; ring

lemma chordGap_sub' (g h : ℝ → ℝ) (a x b : ℝ) :
    chordGap (fun t => g t - h t) a x b = chordGap g a x b - chordGap h a x b := by
  unfold chordGap; ring

lemma chordGap_smul' (c : ℝ) (g : ℝ → ℝ) (a x b : ℝ) :
    chordGap (fun t => c * g t) a x b = c * chordGap g a x b := by
  unfold chordGap; ring

/-- `A cos(ω t + φ) − (|A| ω²/2) t²` is concave. -/
lemma concave_cos_sub (A ω φ : ℝ) :
    ConcaveOn ℝ Set.univ (fun t => A * cos (ω * t + φ) - |A| * ω ^ 2 / 2 * t ^ 2) := by
  have h1 : ∀ t, HasDerivAt (fun t => ω * t + φ) ω t := fun t =>
    (((hasDerivAt_id' t).const_mul ω).add_const φ).congr_deriv (by ring)
  have hd1 : ∀ t, HasDerivAt (fun t => A * cos (ω * t + φ) - |A| * ω ^ 2 / 2 * t ^ 2)
      (-(A * ω) * sin (ω * t + φ) - |A| * ω ^ 2 * t) t := fun t =>
    (((h1 t).cos.const_mul A).sub ((hasDerivAt_pow 2 t).const_mul (|A| * ω ^ 2 / 2))).congr_deriv
      (by push_cast; ring)
  have hd2 : ∀ t, HasDerivAt (fun t => -(A * ω) * sin (ω * t + φ) - |A| * ω ^ 2 * t)
      (-(A * ω ^ 2 * cos (ω * t + φ)) - |A| * ω ^ 2) t := fun t =>
    (((h1 t).sin.const_mul (-(A * ω))).sub ((hasDerivAt_id' t).const_mul (|A| * ω ^ 2))).congr_deriv
      (by ring)
  have hderiv : deriv (fun t => A * cos (ω * t + φ) - |A| * ω ^ 2 / 2 * t ^ 2) =
      fun t => -(A * ω) * sin (ω * t + φ) - |A| * ω ^ 2 * t := funext fun t => (hd1 t).deriv
  apply concaveOn_of_deriv2_nonpos convex_univ
  · exact fun t _ => (hd1 t).continuousAt.continuousWithinAt
  · exact fun t _ => (hd1 t).differentiableAt.differentiableWithinAt
  · rw [hderiv]; exact fun t _ => (hd2 t).differentiableAt.differentiableWithinAt
  · intro t _
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hderiv, (hd2 t).deriv]
    have hc : -1 ≤ cos (ω * t + φ) := neg_one_le_cos _
    have hc' : cos (ω * t + φ) ≤ 1 := cos_le_one _
    have hω : 0 ≤ ω ^ 2 := sq_nonneg _
    have hA := abs_mul_abs_self A
    rcases le_total 0 A with h | h
    · rw [abs_of_nonneg h]; nlinarith [mul_nonneg h hω]
    · rw [abs_of_nonpos h]; nlinarith [mul_nonneg (neg_nonneg.mpr h) hω]

/-- **Chord gaps of a cosine.** -/
lemma chordGap_cos_le (A ω φ : ℝ) {a x b : ℝ} (hax : a < x) (hxb : x < b) :
    chordGap (fun t => A * cos (ω * t + φ)) a x b ≤ |A| * ω ^ 2 / 2 * ((x - a) * (b - x)) := by
  have h := chordGap_nonpos_of_concave (concave_cos_sub A ω φ) hax hxb
  rw [chordGap_sub'] at h
  have e1 : chordGap (fun t => |A| * ω ^ 2 / 2 * t ^ 2) a x b
      = |A| * ω ^ 2 / 2 * ((x - a) * (b - x)) := by
    rw [chordGap_smul' (|A| * ω ^ 2 / 2) (fun t => t ^ 2), chordGap_sq a x b (by linarith)]
  linarith

/-! ## Orthogonality on `[0,1]` -/

lemma integral_cos_two_pi_int (j : ℤ) (hj : j ≠ 0) :
    ∫ t in (0 : ℝ)..1, cos (2 * π * j * t) = 0 := by
  have hc : (2 * π * j : ℝ) ≠ 0 := by
    have : (j : ℝ) ≠ 0 := by exact_mod_cast hj
    positivity
  rw [intervalIntegral.integral_comp_mul_left (fun t => cos t) hc, integral_cos]
  simp only [mul_one, mul_zero, sin_zero, sub_zero]
  rw [show 2 * π * (j : ℝ) = (j : ℝ) * (2 * π) by ring,
    show (j : ℝ) * (2 * π) = ((2 * j : ℤ) : ℝ) * π by push_cast; ring, sin_int_mul_pi]
  simp

lemma integral_sin_two_pi_int (j : ℤ) :
    ∫ t in (0 : ℝ)..1, sin (2 * π * j * t) = 0 := by
  rcases eq_or_ne j 0 with h | h
  · subst h; simp
  have hc : (2 * π * j : ℝ) ≠ 0 := by
    have : (j : ℝ) ≠ 0 := by exact_mod_cast h
    positivity
  rw [intervalIntegral.integral_comp_mul_left (fun t => sin t) hc, integral_sin]
  simp only [mul_one, mul_zero, cos_zero]
  rw [show 2 * π * (j : ℝ) = (j : ℝ) * (2 * π) by ring, cos_int_mul_two_pi j]
  simp

end Trig
end GreedyDiscrepancy
