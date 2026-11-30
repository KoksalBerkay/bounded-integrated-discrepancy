import GreedyDiscrepancy.TorusDecaySmoothing

set_option warningAsError true

namespace GreedyDiscrepancy.Torus

open Circle MeasureTheory Function

/-- The contribution of a single marginal to the shifted Bernoulli torus energy. -/
noncomputable def marginalKernel (second : Bool) (w : Point) : ℝ :=
  (1 / 3) * B2 (project second w)

/-- The tent-smoothed kernel of the chosen marginal. -/
noncomputable def smoothMarginal (second : Bool) (h : ℝ) : Point → ℝ :=
  if second then smoothProduct (fun _ => 1) (tent h) else smoothProduct (tent h) (fun _ => 1)

private lemma conv_one_f (t : ℝ) : conv (fun _ => 1) f t = 1 / 3 := by
  unfold conv
  simp only [one_mul]
  exact (mean_reflect f_periodic t).trans integral_f

lemma smoothMarginal_eq (second : Bool) (h : ℝ) (w : Point) :
    smoothMarginal second h w = (1 / 3) * conv (tent h) f (project second w) - 1 / 9 := by
  cases second <;> simp [smoothMarginal, smoothProduct, project, conv_one_f, mul_comm]

private noncomputable def axisResidual (second : Bool) (h : ℝ) (w : Point) : ℝ :=
  (f (project second w) - conv (tent h) f (project second w)) * f (project (!second) w)

private lemma positivePair_symmetric_difference {α : Type*} (u : α → ℝ) (t : ℝ) :
    PositivePair (fun x y =>
      f (u x - u y) - (f (u x - u y - t) + f (u x - u y + t)) / 2) := by
  let v (x : α) (s : ℝ) := saw (s - u x) - saw (s - (u x + t))
  have he (x y : α) : (fun s => v x s * v y s) =
      (fun s => (saw (s - u x) * saw (s - u y) -
          saw (s - u x) * saw (s - (u y + t))) -
        (saw (s - (u x + t)) * saw (s - u y) -
          saw (s - (u x + t)) * saw (s - (u y + t)))) := by
    funext s
    unfold v
    ring
  have hi (a b : ℝ) := ii_saw_prod a b 0 1
  have hv (x y : α) : IntervalIntegrable (fun s => v x s * v y s) volume 0 1 := by
    rw [he]
    exact ((hi _ _).sub (hi _ _)).sub ((hi _ _).sub (hi _ _))
  have h (x y : α) : mean (fun s => v x s * v y s) =
      f (u x - u y) - (f (u x - u y - t) + f (u x - u y + t)) / 2 := by
    rw [he, mean, intervalIntegral.integral_sub ((hi _ _).sub (hi _ _)) ((hi _ _).sub (hi _ _)),
      intervalIntegral.integral_sub (hi _ _) (hi _ _),
      intervalIntegral.integral_sub (hi _ _) (hi _ _)]
    simp_rw [integral_saw_pair]
    rw [show u x - (u y + t) = u x - u y - t by ring,
      show u x + t - u y = u x - u y + t by ring,
      show u x + t - (u y + t) = u x - u y by ring]
    unfold f
    ring
  simp_rw [← h]
  exact positivePair_mean_feature v hv

private lemma positivePair_axisDifference {α : Type*} {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2)
    (u : α → ℝ) :
    PositivePair (fun x y => f (u x - u y) - conv (tent h) f (u x - u y)) := by
  have hr (a : ℝ) :
      mean (fun t => tent h t * f (a + t)) = conv (tent h) f a := by
    have hp : Periodic (fun t => tent h t * f (a + t)) 1 := by
      intro t
      change tent h (t + 1) * f (a + (t + 1)) = tent h t * f (a + t)
      rw [tent_periodic h, show a + (t + 1) = (a + t) + 1 by ring, f_periodic]
    rw [← mean_reflect hp 0]
    simp only [zero_sub, tent_even, ← sub_eq_add_neg, conv]
  have he (a : ℝ) :
      f a - conv (tent h) f a =
        mean (fun t => tent h t * (f a - (f (a - t) + f (a + t)) / 2)) := by
    have hc : Continuous (fun t => tent h t * f a) := (tent_continuous h).mul continuous_const
    have hp : Continuous (fun t => tent h t * f (a - t)) :=
      (tent_continuous h).mul (f_continuous.comp (continuous_const.sub continuous_id))
    have hq : Continuous (fun t => tent h t * f (a + t)) :=
      (tent_continuous h).mul (f_continuous.comp (continuous_const.add continuous_id))
    have hA : Continuous (fun t => (tent h t * f (a - t) + tent h t * f (a + t)) / 2) :=
      (hp.add hq).div_const _
    have eq (t : ℝ) : tent h t * (f a - (f (a - t) + f (a + t)) / 2) =
        tent h t * f a - (tent h t * f (a - t) + tent h t * f (a + t)) / 2 := by ring
    simp_rw [eq]
    rw [mean_sub hc hA, mean_mul_right, tent_mean hh hh', one_mul, mean,
      intervalIntegral.integral_div, intervalIntegral.integral_add
        (hp.intervalIntegrable _ _) (hq.intervalIntegrable _ _)]
    change _ = f a - (conv (tent h) f a + mean (fun t => tent h t * f (a + t))) / 2
    rw [hr]
    ring
  simp_rw [he]
  apply positivePair_mean
  · intro x y
    exact ((tent_continuous h).mul (continuous_const.sub
      (((f_continuous.comp (continuous_const.sub continuous_id)).add
        (f_continuous.comp (continuous_const.add continuous_id))).div_const _))).intervalIntegrable _ _
  · intro t
    exact (positivePair_symmetric_difference u t).mul_nonneg_const (tent_nonneg h t)

private lemma axisResidual_step {xs : List Point} {z : Point}
    (hz : IsStep K xs z) (second : Bool) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) :
    pot (axisResidual second h) xs z ≤ 0 := by
  let S (t : ℝ) : Point := if second then (z.1, z.2 - t) else (z.1 - t, z.2)
  have hS : Continuous S := by
    cases second
    · exact (continuous_const.sub continuous_id).prodMk continuous_const
    · exact continuous_const.prodMk (continuous_const.sub continuous_id)
  have h₁ : Continuous (fun t => tent h t * pot K xs z) := (tent_continuous h).mul continuous_const
  have h₂ : Continuous (fun t => tent h t * pot K xs (S t)) :=
    (tent_continuous h).mul ((pot_continuous K_continuous xs).comp hS)
  have H := mean_mono h₁ h₂ (fun t => mul_le_mul_of_nonneg_left (hz (S t)) (tent_nonneg h t))
  rw [mean_mul_right, tent_mean hh hh', one_mul] at H
  have he (x : Point) :
      mean (fun t => tent h t * K (S t - x)) = K (z - x) - axisResidual second h (z - x) := by
    let A := project second (z - x)
    let B := project (!second) (z - x)
    have hf (t : ℝ) : K (S t - x) = f (A - t) * f B - 1 / 9 := by
      cases second
      · change f (z.1 - t - x.1) * f (z.2 - x.2) - 1 / 9 =
          f (z.1 - x.1 - t) * f (z.2 - x.2) - 1 / 9
        rw [show z.1 - t - x.1 = z.1 - x.1 - t by ring]
      · change f (z.1 - x.1) * f (z.2 - t - x.2) - 1 / 9 =
          f (z.2 - x.2 - t) * f (z.1 - x.1) - 1 / 9
        rw [show z.2 - t - x.2 = z.2 - x.2 - t by ring, mul_comm]
    simp_rw [hf, mul_sub, ← mul_assoc]
    have hc : Continuous (fun t => (tent h t * f (A - t)) * f B) :=
      ((tent_continuous h).mul (f_continuous.comp (continuous_const.sub continuous_id))).mul
        continuous_const
    have hc' : Continuous (fun t => tent h t * (1 / 9 : ℝ)) := (tent_continuous h).mul continuous_const
    rw [mean_sub hc hc', mean_mul_right, mean_mul_right, tent_mean hh hh', one_mul]
    change conv (tent h) f A * f B - 1 / 9 = K (z - x) - _
    have hK : K (z - x) = f A * f B - 1 / 9 := by
      cases second
      · rfl
      · change f (z.1 - x.1) * f (z.2 - x.2) - 1 / 9 =
          f (z.2 - x.2) * f (z.1 - x.1) - 1 / 9
        rw [mul_comm]
    rw [hK]
    change _ = f A * f B - 1 / 9 - (f A - conv (tent h) f A) * f B
    ring
  change pot K xs z ≤ mean (fun t => tent h t * (xs.map fun x => K (S t - x)).sum) at H
  simp_rw [← sum_map_mul_left] at H
  rw [mean_sum_map xs (fun x t => tent h t * K (S t - x)) (by
    intro x _
    exact (tent_continuous h).mul (K_continuous.comp (hS.sub continuous_const)))] at H
  simp_rw [he, sum_map_sub] at H
  change pot K xs z ≤ pot K xs z - pot (axisResidual second h) xs z at H
  linarith

private lemma axisResidual_energy_le {init xs : List Point} (hxs : GreedyFrom K init xs)
    (second : Bool) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) :
    energy (axisResidual second h) xs ≤ ((init.length : ℝ)^2 + xs.length) * h := by
  refine energy_residual_bound hxs ?_ hh.le ?_ (fun hz => axisResidual_step hz second hh hh')
  · intro w
    have he (b : Bool) : project b (-w) = -project b w := by cases b <;> rfl
    simp only [axisResidual, he, f_even,
      conv_even (tent_periodic h) f_periodic (tent_even h) f_even]
  · intro w
    let a := project second w
    let b := project (!second) w
    have hk := (abs_le.mp (conv_tent_close hh hh' a)).1
    have hFb := f_bounds b
    have hb : 0 ≤ f b := by linarith [hFb.1]
    have hm := mul_le_mul (show f a - conv (tent h) f a ≤ h / 3 by linarith)
      hFb.2 hb (by positivity : 0 ≤ h / 3)
    change (f a - conv (tent h) f a) * f b ≤ _
    linarith

/-- The loss in marginal energy on tent smoothing is at most the greedy
insertion budget times the width. -/
theorem marginal_tent_residual_le {init xs : List Point} (hxs : GreedyFrom K init xs)
    (second : Bool) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) :
    energy (marginalKernel second) xs - energy (smoothMarginal second h) xs ≤
      ((init.length : ℝ)^2 + xs.length) * h := by
  have hb := axisResidual_energy_le hxs second hh hh'
  let G : Point → ℝ := fun w =>
    (f (project second w) - conv (tent h) f (project second w)) * B2 (project (!second) w)
  have hps : PositivePair (fun x y : Point => G (x - y)) := by
    have h := (positivePair_axisDifference hh hh' (project second)).mul_B2 (project (!second))
    cases second <;> exact h
  have hn : 0 ≤ energy G xs := by
    change 0 ≤ pairTotal xs xs (fun x y => G (x - y))
    rw [← gram_ones]
    exact hps _
  have he : G = fun w => axisResidual second h w -
      (marginalKernel second w - smoothMarginal second h w) := by
    funext w
    rw [smoothMarginal_eq]
    unfold G axisResidual marginalKernel f
    ring
  rw [he, energy_sub_kernel, energy_sub_kernel] at hn
  linarith

/-- Centered list density of a tent-smoothed marginal. -/
noncomputable def marginalDensity (second : Bool) (h : ℝ) (xs : List Point) (w : Point) : ℝ :=
  (xs.map fun x => tent h (project second w - project second x)).sum - (xs.length : ℝ)

lemma marginalDensity_continuous (second : Bool) (h : ℝ) (xs : List Point) :
    Continuous (marginalDensity second h xs) := by
  cases second
  · exact (continuous_sum_map xs _ (fun _ _ =>
      (tent_continuous h).comp (continuous_fst.sub continuous_const))).sub continuous_const
  · exact (continuous_sum_map xs _ (fun _ _ =>
      (tent_continuous h).comp (continuous_snd.sub continuous_const))).sub continuous_const

lemma marginal_tent_energy_eq {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2)
    (second : Bool) (xs : List Point) (z : Point) :
    energy (smoothMarginal second h) xs =
      torusMean (fun w => marginalDensity second h xs w * liftedPotential xs z w) := by
  have c : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
  have p : Periodic (fun _ : ℝ => (1 : ℝ)) 1 := fun _ => rfl
  have e (t : ℝ) : (fun _ : ℝ => (1 : ℝ)) (-t) = 1 := rfl
  cases second
  · have H := smoothProduct_energy_eq (tent_continuous h) c (tent_periodic h) p
      (tent_mean hh hh') (mean_const 1) (tent_even h) e xs z
    simpa only [smoothMarginal, marginalDensity, smoothDensity, project, Bool.false_eq_true,
      if_false, mul_one] using H
  · have H := smoothProduct_energy_eq c (tent_continuous h) p (tent_periodic h)
      (mean_const 1) (tent_mean hh hh') e (tent_even h) xs z
    simpa only [smoothMarginal, marginalDensity, smoothDensity, project, if_true, one_mul] using H

/-- Base scale estimate for the smoothed marginal. -/
theorem marginal_tent_base_le {xs : List Point} {z : Point} (hz : IsStep K xs z)
    (second : Bool) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) :
    energy (smoothMarginal second h) xs ≤ (6 / h^2) * Real.sqrt (energy K xs) * (-pot K xs z) := by
  rw [marginal_tent_energy_eq hh hh']
  apply (le_abs_self _).trans
  apply liftedPotential_pair_abs_le hz (marginalDensity_continuous second h xs)
  intro w
  have he : marginalDensity second h xs w =
      - (xs.map fun x => 1 - tent h (project second w - project second x)).sum := by
    rw [marginalDensity, sum_map_sub, sum_map_const, mul_one]
    ring
  rw [he, abs_neg]
  exact axis_tent_centered_le xs second hh hh' (project second w)

end GreedyDiscrepancy.Torus
