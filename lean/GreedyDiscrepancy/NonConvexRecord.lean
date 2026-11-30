import GreedyDiscrepancy.NonConvexBand

/-!
# Ingredients of the record argument

* a trigonometric series has mean zero (`integral_tser_zero`);
* at a greedy point, every Fourier mode is controlled by the depth of the minimum (`deep_min_cs`);
* the potential of a trigonometric polynomial has chord gaps controlled by the low-frequency
  energy (`pcurv_kser_poly`).
-/

namespace GreedyDiscrepancy
namespace Fourier

open Real Circle

variable {A B c q : ℕ → ℝ}

lemma cos_om (k : ℕ) (t : ℝ) : cos (om k * t) = cos (2 * π * (((k + 1 : ℕ) : ℤ) : ℝ) * t) := by
  unfold om; push_cast; ring_nf

lemma sin_om (k : ℕ) (t : ℝ) : sin (om k * t) = sin (2 * π * (((k + 1 : ℕ) : ℤ) : ℝ) * t) := by
  unfold om; push_cast; ring_nf

lemma integral_cos_om (k : ℕ) : ∫ t in (0 : ℝ)..1, cos (om k * t) = 0 := by
  simp_rw [cos_om]; exact Trig.integral_cos_two_pi_int _ (by omega)

lemma integral_sin_om (k : ℕ) : ∫ t in (0 : ℝ)..1, sin (om k * t) = 0 := by
  simp_rw [sin_om]; exact Trig.integral_sin_two_pi_int _

lemma integral_tser_zero (hA : Summable fun k => |A k|) (hB : Summable fun k => |B k|) :
    ∫ t in (0 : ℝ)..1, tser A B t = 0 := by
  unfold tser
  rw [integral_tsum_bound (u := fun k t => A k * cos (om k * t) + B k * sin (om k * t))
    (M := fun k => |A k| + |B k|) (cont_term A B) (abs_term_le A B) (hA.add hB)]
  have : ∀ k, ∫ t in (0 : ℝ)..1, (A k * cos (om k * t) + B k * sin (om k * t)) = 0 := by
    intro k
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos_om, integral_sin_om]
    · ring
    · exact (continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    · exact (continuous_const.mul (continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  simp [this]

/-- **Deep minimum.** At a greedy point every mode is bounded by the depth of the minimum. -/
lemma deep_min (hc : Summable fun k => |c k|) {ys : List ℝ} {x : ℝ}
    (hx : IsStep (kser c) ys x) (k : ℕ) :
    |c k * CS k ys| ≤ -pot (kser c) ys x ∧ |c k * SN k ys| ≤ -pot (kser c) ys x := by
  set ρ := -pot (kser c) ys x
  have hA := summable_mul_bdd (summable_two_mul hc) (fun k => abs_CS_le k ys)
  have hB := summable_mul_bdd (summable_two_mul hc) (fun k => abs_SN_le k ys)
  set P := pot (kser c) ys with hP
  have hPeq : ∀ t, P t = tser (fun k => 2 * c k * CS k ys) (fun k => 2 * c k * SN k ys) t :=
    fun t => pot_kser hc ys t
  have hPc : Continuous P := by
    have : P = tser (fun k => 2 * c k * CS k ys) (fun k => 2 * c k * SN k ys) := funext hPeq
    rw [this]; exact tser_continuous hA hB
  have hg : ∀ t, 0 ≤ P t + ρ := fun t => by have := hx t; simp only [ρ, hP] at this ⊢; linarith
  have hmean : ∫ t in (0 : ℝ)..1, P t = 0 := by
    rw [show (fun t => P t) = tser (fun k => 2 * c k * CS k ys) (fun k => 2 * c k * SN k ys)
      from funext hPeq]
    exact integral_tser_zero hA hB
  have hint : ∫ t in (0 : ℝ)..1, (P t + ρ) = ρ := by
    rw [intervalIntegral.integral_add (hPc.intervalIntegrable _ _) intervalIntegrable_const,
      hmean]; simp
  have bound : ∀ (w : ℝ → ℝ), Continuous w → (∀ t, |w t| ≤ 1) →
      |∫ t in (0 : ℝ)..1, (P t + ρ) * w t| ≤ ρ := by
    intro w hw hw1
    calc |∫ t in (0 : ℝ)..1, (P t + ρ) * w t|
        ≤ ∫ t in (0 : ℝ)..1, |(P t + ρ) * w t| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ t in (0 : ℝ)..1, (P t + ρ) := by
          apply intervalIntegral.integral_mono_on (by norm_num)
          · exact ((hPc.add continuous_const).mul hw).abs.intervalIntegrable _ _
          · exact (hPc.add continuous_const).intervalIntegrable _ _
          · intro t _
            rw [abs_mul, abs_of_nonneg (hg t)]
            exact mul_le_of_le_one_right (hg t) (hw1 t)
      _ = ρ := hint
  have ecos : ∫ t in (0 : ℝ)..1, (P t + ρ) * cos (om k * t) = c k * CS k ys := by
    have e : ∀ t, (P t + ρ) * cos (om k * t) = P t * cos (om k * t) + ρ * cos (om k * t) :=
      fun t => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_cos_om]
    · simp_rw [hPeq]; rw [tser_coef_cos hA hB]; ring
    · exact (hPc.mul (continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    · exact (continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have esin : ∫ t in (0 : ℝ)..1, (P t + ρ) * sin (om k * t) = c k * SN k ys := by
    have e : ∀ t, (P t + ρ) * sin (om k * t) = P t * sin (om k * t) + ρ * sin (om k * t) :=
      fun t => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_sin_om]
    · simp_rw [hPeq]; rw [tser_coef_sin hA hB]; ring
    · exact (hPc.mul (continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    · exact (continuous_const.mul (continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  constructor
  · rw [← ecos]
    exact bound _ (continuous_cos.comp (continuous_const.mul continuous_id)) (fun t => abs_cos_le_one _)
  · rw [← esin]
    exact bound _ (continuous_sin.comp (continuous_const.mul continuous_id)) (fun t => abs_sin_le_one _)

lemma chordGap_finset_sum (T : Finset ℕ) (g : ℕ → ℝ → ℝ) (a x b : ℝ) :
    chordGap (fun t => ∑ k ∈ T, g k t) a x b = ∑ k ∈ T, chordGap (g k) a x b := by
  unfold chordGap
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]

lemma chordGap_trig (α β ω : ℝ) {a x b : ℝ} (hax : a < x) (hxb : x < b) :
    chordGap (fun t => α * cos (ω * t) + β * sin (ω * t)) a x b ≤
      (|α| + |β|) * ω ^ 2 / 2 * ((x - a) * (b - x)) := by
  rw [chordGap_add]
  have h1 := Trig.chordGap_cos_le α ω 0 hax hxb
  have h2 := Trig.chordGap_cos_le β ω (-(π / 2)) hax hxb
  simp only [add_zero] at h1
  have e : (fun t => β * cos (ω * t + -(π / 2))) = fun t => β * sin (ω * t) := by
    funext t; rw [← sub_eq_add_neg, cos_sub_pi_div_two]
  rw [e] at h2
  nlinarith

/-- Low-frequency energy: the modes `k < L`. -/
noncomputable def lowE (c : ℕ → ℝ) (L : ℕ) (ys : List ℝ) : ℝ :=
  ∑ k ∈ Finset.range L, 2 * c k * (CS k ys ^ 2 + SN k ys ^ 2)

/-- The curvature constant of the trigonometric polynomial `kser q`. -/
noncomputable def curvH (q : ℕ → ℝ) (K0 : ℕ) (ys : List ℝ) : ℝ :=
  ∑ k ∈ Finset.range K0, (|2 * q k * CS k ys| + |2 * q k * SN k ys|) * om k ^ 2

lemma summable_finite (K0 : ℕ) (hq : ∀ k, K0 ≤ k → q k = 0) : Summable fun k => |q k| := by
  apply summable_of_ne_finset_zero (s := Finset.range K0)
  intro k hk; rw [Finset.mem_range, not_lt] at hk; simp [hq k hk]

lemma pot_kser_poly (K0 : ℕ) (hq : ∀ k, K0 ≤ k → q k = 0) (ys : List ℝ) (t : ℝ) :
    pot (kser q) ys t = ∑ k ∈ Finset.range K0,
      (2 * q k * CS k ys * cos (om k * t) + 2 * q k * SN k ys * sin (om k * t)) := by
  rw [pot_kser (summable_finite K0 hq) ys t]
  unfold tser
  rw [tsum_eq_sum (s := Finset.range K0)]
  intro k hk; rw [Finset.mem_range, not_lt] at hk; simp [hq k hk]

/-- **Curvature of the perturbation potential.** -/
lemma pcurv_poly (K0 : ℕ) (hq : ∀ k, K0 ≤ k → q k = 0) (ys : List ℝ) :
    PCurv (kser q) ys (curvH q K0 ys) := by
  intro a x b hax hxb _
  have e : (fun u => pot (kser q) ys u) = fun u => ∑ k ∈ Finset.range K0,
      (2 * q k * CS k ys * cos (om k * u) + 2 * q k * SN k ys * sin (om k * u)) :=
    funext (pot_kser_poly K0 hq ys)
  rw [e, chordGap_finset_sum]
  unfold curvH
  rw [Finset.sum_div, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  have := chordGap_trig (2 * q k * CS k ys) (2 * q k * SN k ys) (om k) hax hxb
  linarith

lemma term_le_lowE {L : ℕ} (hc : ∀ k, 0 ≤ c k) (ys : List ℝ) {k : ℕ} (hk : k < L) :
    2 * c k * (CS k ys ^ 2 + SN k ys ^ 2) ≤ lowE c L ys := by
  unfold lowE
  exact Finset.single_le_sum (f := fun k => 2 * c k * (CS k ys ^ 2 + SN k ys ^ 2))
    (fun j _ => by have := hc j; positivity) (Finset.mem_range.mpr hk)

/-- The curvature constant is controlled by the low-frequency energy. -/
lemma curvH_le (K0 L : ℕ) (hKL : K0 ≤ L) (hc : ∀ k, 0 < c k) (ys : List ℝ) :
    curvH q K0 ys ≤
      (∑ k ∈ Finset.range K0, 4 * |q k| * om k ^ 2 / Real.sqrt (2 * c k)) *
        Real.sqrt (lowE c L ys) := by
  unfold curvH
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  have hkL : k < L := lt_of_lt_of_le (Finset.mem_range.mp hk) hKL
  have hck := hc k
  have hterm := term_le_lowE (fun j => (hc j).le) ys hkL
  set E := lowE c L ys
  have hE0 : 0 ≤ E := le_trans (by positivity) hterm
  have hs2 : Real.sqrt (2 * c k) ^ 2 = 2 * c k := Real.sq_sqrt (by positivity)
  have hspos : 0 < Real.sqrt (2 * c k) := Real.sqrt_pos.mpr (by positivity)
  have hbound : ∀ z, z ^ 2 ≤ CS k ys ^ 2 + SN k ys ^ 2 →
      |z| ≤ Real.sqrt E / Real.sqrt (2 * c k) := by
    intro z hz
    rw [le_div_iff₀ hspos, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg z)]
    apply Real.sqrt_le_sqrt
    nlinarith
  have h1 := hbound (CS k ys) (by nlinarith [sq_nonneg (SN k ys)])
  have h2 := hbound (SN k ys) (by nlinarith [sq_nonneg (CS k ys)])
  have hom : 0 ≤ om k ^ 2 := sq_nonneg _
  rw [abs_mul (2 * q k), abs_mul (2 * q k), abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hq0 := abs_nonneg (q k)
  calc (2 * |q k| * |CS k ys| + 2 * |q k| * |SN k ys|) * om k ^ 2
      ≤ (2 * |q k| * (Real.sqrt E / Real.sqrt (2 * c k)) +
          2 * |q k| * (Real.sqrt E / Real.sqrt (2 * c k))) * om k ^ 2 := by gcongr
    _ = 4 * |q k| * om k ^ 2 / Real.sqrt (2 * c k) * Real.sqrt E := by ring

end Fourier
end GreedyDiscrepancy
