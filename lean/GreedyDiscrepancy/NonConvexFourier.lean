import GreedyDiscrepancy.NonConvexTrig
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Real Fourier series on `[0,1]`

Frequencies are indexed by `k : ℕ`, standing for the frequency `k+1`; `om k = 2π(k+1)`.

* termwise integration of series with summable uniform bounds (`integral_tsum_bound`);
* orthogonality of `cos (om j t)`, `sin (om k t)` on `[0,1]`;
* the coefficients of an absolutely convergent series `tser A B` (`tser_coef_cos/sin`);
* Bessel's inequality for continuous functions (`bessel`).
-/

namespace GreedyDiscrepancy
namespace Fourier

open Real

/-- Angular frequency of the `k`-th mode. -/
noncomputable def om (k : ℕ) : ℝ := 2 * π * ((k : ℝ) + 1)

lemma integral_tsum_bound {u : ℕ → ℝ → ℝ} {M : ℕ → ℝ} (hc : ∀ n, Continuous (u n))
    (hb : ∀ n t, |u n t| ≤ M n) (hM : Summable M) :
    ∫ t in (0 : ℝ)..1, ∑' n, u n t = ∑' n, ∫ t in (0 : ℝ)..1, u n t := by
  refine (intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => M n)
    (fun n => (hc n).aestronglyMeasurable) ?_ ?_ ?_ ?_).tsum_eq.symm
  · exact fun n => Filter.Eventually.of_forall fun t _ => by
      simpa [Real.norm_eq_abs] using hb n t
  · exact Filter.Eventually.of_forall fun t _ => hM
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun t _ => ?_
    exact (Summable.of_norm_bounded hM (fun n => by simpa [Real.norm_eq_abs] using hb n t)).hasSum

lemma om_sub (j k : ℕ) (t : ℝ) :
    om j * t - om k * t = 2 * π * (((j : ℤ) - k : ℤ) : ℝ) * t := by
  unfold om; push_cast; ring

lemma om_add (j k : ℕ) (t : ℝ) :
    om j * t + om k * t = 2 * π * (((j + k + 2 : ℕ) : ℤ) : ℝ) * t := by
  unfold om; push_cast; ring

lemma ii_cos (c : ℝ) : IntervalIntegrable (fun t => cos (c * t)) MeasureTheory.volume 0 1 :=
  (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

lemma ii_sin (c : ℝ) : IntervalIntegrable (fun t => sin (c * t)) MeasureTheory.volume 0 1 :=
  (continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

lemma int_cos_int (j : ℤ) :
    ∫ t in (0 : ℝ)..1, cos (2 * π * j * t) = if j = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · exact Trig.integral_cos_two_pi_int j h

lemma int_cos_cos (j k : ℕ) :
    ∫ t in (0 : ℝ)..1, cos (om j * t) * cos (om k * t) = if j = k then 1 / 2 else 0 := by
  have e : ∀ t, cos (om j * t) * cos (om k * t) =
      (cos (2 * π * (((j : ℤ) - k : ℤ) : ℝ) * t) + cos (2 * π * (((j + k + 2 : ℕ) : ℤ) : ℝ) * t)) / 2 := by
    intro t
    rw [← om_sub, ← om_add, cos_sub, cos_add]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      (by simpa [mul_assoc] using ii_cos (2 * π * (((j : ℤ) - k : ℤ) : ℝ)))
      (by simpa [mul_assoc] using ii_cos (2 * π * (((j + k + 2 : ℕ) : ℤ) : ℝ))),
    int_cos_int, int_cos_int]
  have h2 : ((j + k + 2 : ℕ) : ℤ) ≠ 0 := by omega
  rw [if_neg h2]
  by_cases hjk : j = k
  · subst hjk; simp
  · have : ((j : ℤ) - k : ℤ) ≠ 0 := by omega
    rw [if_neg this, if_neg hjk]; norm_num

lemma int_sin_sin (j k : ℕ) :
    ∫ t in (0 : ℝ)..1, sin (om j * t) * sin (om k * t) = if j = k then 1 / 2 else 0 := by
  have e : ∀ t, sin (om j * t) * sin (om k * t) =
      (cos (2 * π * (((j : ℤ) - k : ℤ) : ℝ) * t) - cos (2 * π * (((j + k + 2 : ℕ) : ℤ) : ℝ) * t)) / 2 := by
    intro t
    rw [← om_sub, ← om_add, cos_sub, cos_add]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
      (by simpa [mul_assoc] using ii_cos (2 * π * (((j : ℤ) - k : ℤ) : ℝ)))
      (by simpa [mul_assoc] using ii_cos (2 * π * (((j + k + 2 : ℕ) : ℤ) : ℝ))),
    int_cos_int, int_cos_int]
  have h2 : ((j + k + 2 : ℕ) : ℤ) ≠ 0 := by omega
  rw [if_neg h2]
  by_cases hjk : j = k
  · subst hjk; simp
  · have : ((j : ℤ) - k : ℤ) ≠ 0 := by omega
    rw [if_neg this, if_neg hjk]; norm_num

lemma int_sin_cos (j k : ℕ) :
    ∫ t in (0 : ℝ)..1, sin (om j * t) * cos (om k * t) = 0 := by
  have e : ∀ t, sin (om j * t) * cos (om k * t) =
      (sin (2 * π * (((j + k + 2 : ℕ) : ℤ) : ℝ) * t) + sin (2 * π * (((j : ℤ) - k : ℤ) : ℝ) * t)) / 2 := by
    intro t
    rw [← om_sub, ← om_add, sin_sub, sin_add]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      (by simpa [mul_assoc] using ii_sin (2 * π * (((j + k + 2 : ℕ) : ℤ) : ℝ)))
      (by simpa [mul_assoc] using ii_sin (2 * π * (((j : ℤ) - k : ℤ) : ℝ))),
    Trig.integral_sin_two_pi_int, Trig.integral_sin_two_pi_int]
  norm_num

lemma int_cos_sin (j k : ℕ) :
    ∫ t in (0 : ℝ)..1, cos (om j * t) * sin (om k * t) = 0 := by
  simp_rw [mul_comm (cos _)]; exact int_sin_cos k j

/-- A function given by an absolutely convergent trigonometric series. -/
noncomputable def tser (A B : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' k, (A k * cos (om k * t) + B k * sin (om k * t))

lemma cont_term (A B : ℕ → ℝ) (k : ℕ) :
    Continuous fun t => A k * cos (om k * t) + B k * sin (om k * t) := by fun_prop

lemma abs_term_le (A B : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    |A k * cos (om k * t) + B k * sin (om k * t)| ≤ |A k| + |B k| := by
  have h1 : |A k * cos (om k * t)| ≤ |A k| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have h2 : |B k * sin (om k * t)| ≤ |B k| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

variable {A B : ℕ → ℝ}

lemma summable_term (hA : Summable fun k => |A k|) (hB : Summable fun k => |B k|) (t : ℝ) :
    Summable fun k => A k * cos (om k * t) + B k * sin (om k * t) :=
  Summable.of_norm_bounded (hA.add hB) (fun k => by
    simpa [Real.norm_eq_abs] using abs_term_le A B k t)

lemma tser_continuous (hA : Summable fun k => |A k|) (hB : Summable fun k => |B k|) :
    Continuous (tser A B) := by
  unfold tser
  exact continuous_tsum (fun k => cont_term A B k) (hA.add hB)
    (fun k t => by simpa [Real.norm_eq_abs] using abs_term_le A B k t)

/-- The cosine coefficient of an absolutely convergent series. -/
lemma tser_coef_cos (hA : Summable fun k => |A k|) (hB : Summable fun k => |B k|) (j : ℕ) :
    ∫ t in (0 : ℝ)..1, tser A B t * cos (om j * t) = A j / 2 := by
  have e : ∀ t, tser A B t * cos (om j * t) =
      ∑' k, (A k * cos (om k * t) + B k * sin (om k * t)) * cos (om j * t) := by
    intro t; unfold tser; rw [tsum_mul_right]
  simp_rw [e]
  rw [integral_tsum_bound
      (u := fun k t => (A k * cos (om k * t) + B k * sin (om k * t)) * cos (om j * t))
      (M := fun k => |A k| + |B k|)
      (fun k => (cont_term A B k).mul (continuous_cos.comp (continuous_const.mul continuous_id)))
      (fun k t => by
        rw [abs_mul]
        have := abs_cos_le_one (om j * t)
        nlinarith [abs_term_le A B k t, abs_nonneg (A k * cos (om k * t) + B k * sin (om k * t)),
          abs_nonneg (cos (om j * t))])
      (hA.add hB)]
  have hterm : ∀ k, ∫ t in (0 : ℝ)..1, (A k * cos (om k * t) + B k * sin (om k * t)) * cos (om j * t)
      = if k = j then A j / 2 else 0 := by
    intro k
    have e2 : ∀ t, (A k * cos (om k * t) + B k * sin (om k * t)) * cos (om j * t) =
        A k * (cos (om k * t) * cos (om j * t)) + B k * (sin (om k * t) * cos (om j * t)) := by
      intro t; ring
    simp_rw [e2]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, int_cos_cos, int_sin_cos]
    · split_ifs with h
      · subst h; ring
      · ring
    · exact ((continuous_const.mul ((continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (continuous_cos.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _
    · exact ((continuous_const.mul ((continuous_sin.comp (continuous_const.mul continuous_id)).mul
        (continuous_cos.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _
  simp_rw [hterm]
  simp

/-- The sine coefficient of an absolutely convergent series. -/
lemma tser_coef_sin (hA : Summable fun k => |A k|) (hB : Summable fun k => |B k|) (j : ℕ) :
    ∫ t in (0 : ℝ)..1, tser A B t * sin (om j * t) = B j / 2 := by
  have e : ∀ t, tser A B t * sin (om j * t) =
      ∑' k, (A k * cos (om k * t) + B k * sin (om k * t)) * sin (om j * t) := by
    intro t; unfold tser; rw [tsum_mul_right]
  simp_rw [e]
  rw [integral_tsum_bound
      (u := fun k t => (A k * cos (om k * t) + B k * sin (om k * t)) * sin (om j * t))
      (M := fun k => |A k| + |B k|)
      (fun k => (cont_term A B k).mul (continuous_sin.comp (continuous_const.mul continuous_id)))
      (fun k t => by
        rw [abs_mul]
        have := abs_sin_le_one (om j * t)
        nlinarith [abs_term_le A B k t, abs_nonneg (A k * cos (om k * t) + B k * sin (om k * t)),
          abs_nonneg (sin (om j * t))])
      (hA.add hB)]
  have hterm : ∀ k, ∫ t in (0 : ℝ)..1, (A k * cos (om k * t) + B k * sin (om k * t)) * sin (om j * t)
      = if k = j then B j / 2 else 0 := by
    intro k
    have e2 : ∀ t, (A k * cos (om k * t) + B k * sin (om k * t)) * sin (om j * t) =
        A k * (cos (om k * t) * sin (om j * t)) + B k * (sin (om k * t) * sin (om j * t)) := by
      intro t; ring
    simp_rw [e2]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, int_cos_sin, int_sin_sin]
    · split_ifs with h
      · subst h; ring
      · ring
    · exact ((continuous_const.mul ((continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (continuous_sin.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _
    · exact ((continuous_const.mul ((continuous_sin.comp (continuous_const.mul continuous_id)).mul
        (continuous_sin.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _
  simp_rw [hterm]
  simp

/-- Restriction of a coefficient sequence to a finite set. -/
noncomputable def restr (T : Finset ℕ) (A : ℕ → ℝ) (k : ℕ) : ℝ := if k ∈ T then A k else 0

lemma summable_restr (T : Finset ℕ) (A : ℕ → ℝ) : Summable fun k => |restr T A k| := by
  apply summable_of_ne_finset_zero (s := T)
  intro k hk; simp [restr, hk]

lemma tser_restr (T : Finset ℕ) (A B : ℕ → ℝ) (t : ℝ) :
    tser (restr T A) (restr T B) t = ∑ j ∈ T, (A j * cos (om j * t) + B j * sin (om j * t)) := by
  unfold tser
  rw [tsum_eq_sum (s := T)]
  · apply Finset.sum_congr rfl
    intro j hj; simp [restr, hj]
  · intro k hk; simp [restr, hk]

/-- **Bessel's inequality** for an absolutely convergent trigonometric series. -/
lemma bessel_tser (hA : Summable fun k => |A k|) (hB : Summable fun k => |B k|) (T : Finset ℕ) :
    ∑ j ∈ T, (A j ^ 2 + B j ^ 2) / 2 ≤ ∫ t in (0 : ℝ)..1, tser A B t ^ 2 := by
  set G := tser A B with hGdef
  set P := tser (restr T A) (restr T B) with hPdef
  have hG : Continuous G := tser_continuous hA hB
  have hP : Continuous P := tser_continuous (summable_restr T A) (summable_restr T B)
  have hPsum : ∀ t, P t = ∑ j ∈ T, (A j * cos (om j * t) + B j * sin (om j * t)) :=
    tser_restr T A B
  have ii : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable g MeasureTheory.volume 0 1 :=
    fun g hg => hg.intervalIntegrable _ _
  -- the two pairings
  have hpair : ∀ H : ℝ → ℝ, Continuous H →
      ∫ t in (0 : ℝ)..1, H t * P t =
        ∑ j ∈ T, (A j * (∫ t in (0 : ℝ)..1, H t * cos (om j * t)) +
                  B j * (∫ t in (0 : ℝ)..1, H t * sin (om j * t))) := by
    intro H hH
    have hcos : ∀ j : ℕ, Continuous fun t => cos (om j * t) := fun j =>
      continuous_cos.comp (continuous_const.mul continuous_id)
    have hsin : ∀ j : ℕ, Continuous fun t => sin (om j * t) := fun j =>
      continuous_sin.comp (continuous_const.mul continuous_id)
    simp_rw [hPsum, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      have e : ∀ t, H t * (A j * cos (om j * t) + B j * sin (om j * t)) =
          A j * (H t * cos (om j * t)) + B j * (H t * sin (om j * t)) := fun t => by ring
      simp_rw [e]
      have i1 := ii (fun t => A j * (H t * cos (om j * t)))
        ((continuous_const (y := A j)).mul (hH.mul (hcos j)))
      have i2 := ii (fun t => B j * (H t * sin (om j * t)))
        ((continuous_const (y := B j)).mul (hH.mul (hsin j)))
      rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    · intro j _
      exact ii (fun t => H t * (A j * cos (om j * t) + B j * sin (om j * t)))
        (hH.mul (((continuous_const (y := A j)).mul (hcos j)).add
          ((continuous_const (y := B j)).mul (hsin j))))
  have hGP : ∫ t in (0 : ℝ)..1, G t * P t = ∑ j ∈ T, (A j ^ 2 + B j ^ 2) / 2 := by
    rw [hpair G hG]
    apply Finset.sum_congr rfl
    intro j _
    rw [hGdef, tser_coef_cos hA hB, tser_coef_sin hA hB]; ring
  have hPP : ∫ t in (0 : ℝ)..1, P t * P t = ∑ j ∈ T, (A j ^ 2 + B j ^ 2) / 2 := by
    rw [hpair P hP]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hPdef, tser_coef_cos (summable_restr T A) (summable_restr T B),
      tser_coef_sin (summable_restr T A) (summable_restr T B)]
    simp [restr, hj]; ring
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (G t - P t) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => sq_nonneg _)
  have hexp : ∫ t in (0 : ℝ)..1, (G t - P t) ^ 2 =
      (∫ t in (0 : ℝ)..1, G t ^ 2) - 2 * (∫ t in (0 : ℝ)..1, G t * P t) +
        (∫ t in (0 : ℝ)..1, P t * P t) := by
    have e : ∀ t, (G t - P t) ^ 2 = G t ^ 2 - 2 * (G t * P t) + P t * P t := fun t => by ring
    simp_rw [e]
    have j1 := ii (fun t => G t ^ 2) (hG.pow 2)
    have j2 := ii (fun t => 2 * (G t * P t)) ((continuous_const (y := (2 : ℝ))).mul (hG.mul hP))
    have j3 := ii (fun t => G t ^ 2 - 2 * (G t * P t))
      ((hG.pow 2).sub ((continuous_const (y := (2 : ℝ))).mul (hG.mul hP)))
    have j4 := ii (fun t => P t * P t) (hP.mul hP)
    rw [intervalIntegral.integral_add j3 j4, intervalIntegral.integral_sub j1 j2,
      intervalIntegral.integral_const_mul]
  rw [hexp, hGP, hPP] at hnonneg
  linarith

end Fourier
end GreedyDiscrepancy
