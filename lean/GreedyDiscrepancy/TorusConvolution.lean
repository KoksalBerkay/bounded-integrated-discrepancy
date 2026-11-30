import GreedyDiscrepancy.Torus
import GreedyDiscrepancy.CircleCells
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Periodic smoothing for the shifted Bernoulli kernel

The exact second difference of the Bernoulli factor gives a normalized tent.
Moving that difference across the convolution integral constructs a bounded
signed density whose convolution with the Bernoulli factor is the averaging density.
-/

namespace GreedyDiscrepancy.Torus

open Circle MeasureTheory Function

noncomputable def mean (g : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..1, g t

lemma mean_const (c : ℝ) : mean (fun _ => c) = c := by simp [mean]

lemma mean_add {g q : ℝ → ℝ} (hg : Continuous g) (hq : Continuous q) :
    mean (fun t => g t + q t) = mean g + mean q :=
  intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hq.intervalIntegrable _ _)

lemma mean_sub {g q : ℝ → ℝ} (hg : Continuous g) (hq : Continuous q) :
    mean (fun t => g t - q t) = mean g - mean q :=
  intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hq.intervalIntegrable _ _)

lemma mean_mul (c : ℝ) (g : ℝ → ℝ) : mean (fun t => c * g t) = c * mean g :=
  intervalIntegral.integral_const_mul c g

lemma mean_mul_right (c : ℝ) (g : ℝ → ℝ) : mean (fun t => g t * c) = mean g * c := by
  simp only [mul_comm _ c, mean_mul]

lemma mean_mono {g q : ℝ → ℝ} (hg : Continuous g) (hq : Continuous q)
    (h : ∀ t, g t ≤ q t) : mean g ≤ mean q :=
  intervalIntegral.integral_mono_on zero_le_one (hg.intervalIntegrable _ _)
    (hq.intervalIntegrable _ _) fun t _ => h t

lemma mean_sum_map {α : Type*} (xs : List α) (g : α → ℝ → ℝ)
    (hg : ∀ x ∈ xs, Continuous (g x)) :
    mean (fun t => (xs.map fun x => g x t).sum) = (xs.map fun x => mean (g x)).sum :=
  integral_sum_map xs g fun x hx => (hg x hx).intervalIntegrable _ _

lemma continuous_sum_map {α X : Type*} [TopologicalSpace X] (xs : List α) (g : α → X → ℝ)
    (hg : ∀ x ∈ xs, Continuous (g x)) : Continuous fun t => (xs.map fun x => g x t).sum := by
  induction xs with
  | nil => exact continuous_const
  | cons x xs ih =>
    exact (hg x (by simp)).add (ih fun y hy => hg y (by simp [hy]))

lemma continuous_mean {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {g : X → ℝ → ℝ} (hg : Continuous (uncurry g)) :
    Continuous (fun x => mean (g x)) := by
  simp only [mean, intervalIntegral.integral_of_le zero_le_one]
  simp_rw [← integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous hg isCompact_Icc

lemma mean_swap {g : ℝ → ℝ → ℝ} (hg : Continuous (uncurry g)) :
    mean (fun s => mean (g s)) = mean (fun t => mean (fun s => g s t)) := by
  simp only [mean, intervalIntegral.integral_of_le zero_le_one]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  apply Integrable.mono_measure _ (Measure.restrict_mono (Set.prod_mono Set.Ioc_subset_Icc_self
    Set.Ioc_subset_Icc_self) le_rfl)
  exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

lemma mean_shift {g : ℝ → ℝ} (hg : Periodic g 1) (a : ℝ) :
    mean (fun t => g (t - a)) = mean g := integral_shift hg a

lemma mean_reflect {g : ℝ → ℝ} (hg : Periodic g 1) (a : ℝ) :
    mean (fun t => g (a - t)) = mean g := by
  unfold mean
  rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  simpa only [sub_add_cancel] using integral_one_period hg (a - 1)

noncomputable def conv (g q : ℝ → ℝ) (t : ℝ) : ℝ :=
  mean fun u => g u * q (t - u)

lemma conv_continuous {g q : ℝ → ℝ} (hg : Continuous g) (hq : Continuous q) :
    Continuous (conv g q) := by
  unfold conv
  apply continuous_mean
  exact (hg.comp continuous_snd).mul (hq.comp (continuous_fst.sub continuous_snd))

lemma conv_periodic (g : ℝ → ℝ) {q : ℝ → ℝ} (hq : Periodic q 1) :
    Periodic (conv g q) 1 := fun t => by
  unfold conv
  congr 1
  funext u
  rw [show t + 1 - u = (t - u) + 1 by ring, hq]

lemma periodic_sub (g : ℝ → ℝ) (hg : Periodic g 1) (a : ℝ) :
    Periodic (fun t => g (a - t)) 1 := by
  intro t
  change g (a - (t + 1)) = g (a - t)
  rw [show a - (t + 1) = a - t - 1 by ring]
  simpa only [sub_add_cancel] using (hg (a - t - 1)).symm

lemma conv_comm {g q : ℝ → ℝ} (hg : Periodic g 1) (hq : Periodic q 1) :
    conv g q = conv q g := by
  funext t
  unfold conv
  let F : ℝ → ℝ := fun v => q v * g (t - v)
  have hF : Periodic F 1 := fun v => by
    change q (v + 1) * g (t - (v + 1)) = q v * g (t - v)
    rw [hq]
    exact congrArg (q v * ·) (periodic_sub g hg t v)
  rw [← mean_reflect hF t]
  congr 1
  funext v
  simp [F, mul_comm]

lemma conv_assoc {g q r : ℝ → ℝ} (hg : Continuous g) (hq : Continuous q) (hr : Continuous r)
    (hq' : Periodic q 1) (hr' : Periodic r 1) :
    conv (conv g q) r = conv g (conv q r) := by
  funext t
  change mean (fun u => mean (fun v => g v * q (u - v)) * r (t - u)) =
    mean (fun v => g v * mean (fun w => q w * r (t - v - w)))
  simp_rw [← mean_mul_right, ← mean_mul]
  rw [mean_swap]
  · congr 1
    funext v
    let F : ℝ → ℝ := fun w => g v * (q w * r (t - v - w))
    have hF : Periodic F 1 := fun w => by
      change g v * (q (w + 1) * r (t - v - (w + 1))) = _
      rw [hq']
      exact congrArg (fun x => g v * (q w * x)) (periodic_sub r hr' (t - v) w)
    rw [← mean_shift hF v]
    congr 1
    funext u
    dsimp [F]
    rw [show t - v - (u - v) = t - u by ring]
    ring
  · exact ((hg.comp continuous_snd).mul (hq.comp (continuous_fst.sub continuous_snd))).mul
      (hr.comp (continuous_const.sub continuous_fst))

lemma mean_conv {g q : ℝ → ℝ} (hg : Continuous g) (hq : Continuous q)
    (hq' : Periodic q 1) : mean (conv g q) = mean g * mean q := by
  unfold conv
  rw [mean_swap]
  · simp_rw [mean_mul, mean_shift hq', mean_mul_right]
  · exact (hg.comp continuous_snd).mul (hq.comp (continuous_fst.sub continuous_snd))

lemma conv_even {g q : ℝ → ℝ} (hg : Periodic g 1) (hq : Periodic q 1)
    (eg : ∀ x, g (-x) = g x) (eq : ∀ x, q (-x) = q x) (t : ℝ) :
    conv g q (-t) = conv g q t := by
  unfold conv
  let F : ℝ → ℝ := fun u => g u * q (t - u)
  have hF : Periodic F 1 := fun u => by
    change g (u + 1) * q (t - (u + 1)) = _
    rw [hg]
    exact congrArg (g u * ·) (periodic_sub q hq t u)
  rw [← mean_reflect hF 0]
  congr 1
  funext u
  change g u * q (-t - u) = g (0 - u) * q (t - (0 - u))
  rw [zero_sub, eg, show -t - u = -(t - -u) by ring, eq]

/-- Circular distance from the origin using the real lift. -/
noncomputable def cdist (u : ℝ) : ℝ := min (Int.fract u) (1 - Int.fract u)

lemma cdist_periodic : Periodic cdist 1 := fun t => by simp [cdist]

lemma cdist_continuous : Continuous cdist := by
  have h : ContinuousOn (fun t : ℝ => min t (1 - t)) (Set.Icc 0 1) :=
    (by fun_prop : Continuous fun t : ℝ => min t (1 - t)).continuousOn
  exact ContinuousOn.comp_fract'' h (by norm_num)

lemma cdist_nonneg (u : ℝ) : 0 ≤ cdist u :=
  le_min (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)

lemma cdist_even (u : ℝ) : cdist (-u) = cdist u := by
  unfold cdist
  by_cases hz : Int.fract u = 0
  · rw [Int.fract_neg_eq_zero.mpr hz, hz]
  · rw [Int.fract_neg hz, show 1 - (1 - Int.fract u) = Int.fract u by ring, min_comm]

lemma cdist_eq_abs {u : ℝ} (hu : |u| ≤ 1 / 2) : cdist u = |u| := by
  by_cases h : 0 ≤ u
  · rw [abs_of_nonneg h] at hu ⊢
    unfold cdist
    rw [Int.fract_eq_self.mpr ⟨h, by linarith⟩, min_eq_left (by linarith)]
  · have h' : 0 ≤ -u := by linarith
    rw [abs_of_neg (lt_of_not_ge h)] at hu ⊢
    rw [← cdist_even]
    unfold cdist
    rw [Int.fract_eq_self.mpr ⟨h', by linarith⟩, min_eq_left (by linarith)]

/-- The periodized tent density, of half-width `h`. -/
noncomputable def tent (h u : ℝ) : ℝ := max 0 (h - cdist u) / h^2

lemma tent_continuous (h : ℝ) : Continuous (tent h) :=
  (continuous_const.max (continuous_const.sub cdist_continuous)).div_const _

lemma tent_periodic (h : ℝ) : Periodic (tent h) 1 := fun t => by simp [tent, cdist_periodic t]

lemma tent_even (h u : ℝ) : tent h (-u) = tent h u := by simp [tent, cdist_even]

lemma tent_nonneg (h u : ℝ) : 0 ≤ tent h u := div_nonneg (le_max_left _ _) (sq_nonneg _)

lemma tent_le {h : ℝ} (hh : 0 < h) (u : ℝ) : tent h u ≤ h⁻¹ := by
  rw [tent, div_le_iff₀ (sq_pos_of_pos hh)]
  have he : h⁻¹ * h ^ 2 = h := by field_simp
  rw [he]
  exact max_le hh.le (sub_le_self _ (cdist_nonneg u))

lemma f_second_difference {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) (u : ℝ) :
    f (u + h) + f (u - h) - 2 * f u = 2 * h^2 * (1 - tent h u) := by
  have hR := term_right_eq u h hh.le (by linarith)
  have hL := term_right_eq (u - h) h hh.le (by linarith)
  rw [show u - h + h = u by ring] at hL
  have hr0 := Int.fract_nonneg u
  have hr1 := Int.fract_lt_one u
  have hfl := Int.fract_add_floor u
  have hpos : h ^ 2 ≠ 0 := pow_ne_zero _ hh.ne'
  unfold f tent cdist
  have he : 2 * h ^ 2 * (1 - max 0 (h - min (Int.fract u) (1 - Int.fract u)) / h ^ 2) =
      2 * h ^ 2 - 2 * max 0 (h - min (Int.fract u) (1 - Int.fract u)) := by
    field_simp
  rw [he]
  rcases le_or_gt h (Int.fract u) with hge | hlt
  · have hf : Int.fract (u - h) = Int.fract u - h := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, ⌊u⌋, by linarith⟩
    rw [hf, max_eq_left (show Int.fract u - h + h - 1 ≤ 0 by linarith)] at hL
    rcases le_or_gt (Int.fract u) (1 - Int.fract u) with hmin | hmin
    · rw [min_eq_left hmin, max_eq_left (by linarith)]
      rw [max_eq_left (show Int.fract u + h - 1 ≤ 0 by linarith)] at hR
      linarith
    · rw [min_eq_right hmin.le, show h - (1 - Int.fract u) = Int.fract u + h - 1 by ring]
      linarith
  · have hf : Int.fract (u - h) = Int.fract u - h + 1 := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, ⌊u⌋ - 1, by push_cast; linarith⟩
    rw [hf, show Int.fract u - h + 1 + h - 1 = Int.fract u by ring, max_eq_right hr0] at hL
    rw [max_eq_left (show Int.fract u + h - 1 ≤ 0 by linarith)] at hR
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    linarith

lemma tent_mean {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) : mean (tent h) = 1 := by
  have he : (fun u => f (u + h) + f (u - h) - 2 * f u) =
      (fun u => 2 * h^2 * (1 - tent h u)) := funext (f_second_difference hh hh')
  have hi := congrArg mean he
  have hcont : Continuous fun u => f (u + h) + f (u - h) :=
    (f_continuous.comp (continuous_id.add continuous_const)).add
      (f_continuous.comp (continuous_id.sub continuous_const))
  have hs : Continuous (fun u => (2 : ℝ) * f u) := continuous_const.mul f_continuous
  have hl : Continuous fun u => f (u + h) := f_continuous.comp (continuous_id.add continuous_const)
  have hr : Continuous fun u => f (u - h) := f_continuous.comp (continuous_id.sub continuous_const)
  rw [mean_sub hcont hs, mean_add hl hr,
    mean_mul, mean_mul, mean_sub continuous_const (tent_continuous h),
    mean_const, mean_shift f_periodic h,
    show (fun u => f (u + h)) = (fun u => f (u - -h)) by simp,
    mean_shift f_periodic (-h)] at hi
  have hp : 0 < 2 * h^2 := by positivity
  nlinarith


lemma tent_moment {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) :
    mean (fun u => tent h u * cdist u) = h / 3 := by
  let g : ℝ → ℝ := fun u => tent h u * cdist u
  have hg : Continuous g := (tent_continuous h).mul cdist_continuous
  have hp : Periodic g 1 := (tent_periodic h).mul cdist_periodic
  change mean g = _
  have hcenter : (∫ u in (-(1 / 2 : ℝ))..(1 / 2), g u) = mean g := by
    have he : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    simpa only [he, mean] using integral_one_period hp (-(1 / 2 : ℝ))
  have heven : (∫ u in (-(1 / 2 : ℝ))..0, g u) = ∫ u in (0 : ℝ)..(1 / 2), g u := by
    have he := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1 / 2) g
    simpa only [neg_zero, g, tent_even, cdist_even] using he.symm
  have htail : (∫ u in h..(1 / 2), g u) = 0 := by
    rw [← intervalIntegral.integral_zero (a := h) (b := 1 / 2)]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hh'] at hu
    have hu0 : 0 ≤ u := hh.le.trans hu.1
    have hd : cdist u = u := by
      simpa [abs_of_nonneg hu0] using cdist_eq_abs (u := u) (by simpa [abs_of_nonneg hu0] using hu.2)
    simp [g, tent, hd, max_eq_left (sub_nonpos.mpr hu.1)]
  have hpoly : (∫ u in (0 : ℝ)..h, g u) = h / 6 := by
    calc
      _ = ∫ u in (0 : ℝ)..h, (h * u - u^2) / h^2 := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le hh.le] at hu
        have hd : cdist u = u := by
          simpa [abs_of_nonneg hu.1] using
            cdist_eq_abs (u := u) (by simpa [abs_of_nonneg hu.1] using hu.2.trans hh')
        dsimp [g, tent]
        rw [hd, max_eq_right (sub_nonneg.mpr hu.2)]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_sub,
          intervalIntegral.integral_const_mul, integral_id, integral_pow]
        · field_simp
          ring
        · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
        · exact (continuous_id.pow 2).intervalIntegrable _ _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) 0) (hg.intervalIntegrable 0 (1 / 2))
  have hsplit' := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 h) (hg.intervalIntegrable h (1 / 2))
  linarith

lemma abs_f_sub_le (t s : ℝ) : |f (t - s) - f t| ≤ cdist s := by
  set r := Int.fract s
  have hr0 : 0 ≤ r := Int.fract_nonneg s
  have hr1 : r < 1 := Int.fract_lt_one s
  have h₁ (u w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : |f (u + w) - f u| ≤ w := by
    have h := term_right_eq u w hw0 hw1
    have hr := Int.fract_nonneg u
    have hu := (Int.fract_lt_one u).le
    unfold f
    rw [abs_le]
    by_cases hw : Int.fract u + w ≤ 1
    · rw [max_eq_left (show Int.fract u + w - 1 ≤ 0 by linarith)] at h
      constructor <;> nlinarith [mul_nonneg hw0 hr, sq_nonneg w,
        mul_nonneg hw0 (sub_nonneg.mpr hw)]
    · have hw' : 1 ≤ Int.fract u + w := le_of_not_ge hw
      rw [max_eq_right (show 0 ≤ Int.fract u + w - 1 by linarith)] at h
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hw'),
        mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hu), mul_nonneg hw0 (sub_nonneg.mpr hw1)]
  have hs : s = r + (⌊s⌋ : ℝ) := (Int.fract_add_floor s).symm
  have he : f (t - s) = f (t - r) := by
    calc
      _ = f ((t - r) + ((-⌊s⌋ : ℤ) : ℝ)) := by congr 1; push_cast; linarith
      _ = _ := by simpa using f_periodic.int_mul (-⌊s⌋) (t - r)
  have he' : f (t - r) = f (t + (1 - r)) := by
    rw [show t + (1 - r) = t - r + 1 by ring, f_periodic]
  rw [he]
  change _ ≤ min r (1 - r)
  apply le_min
  · simpa [abs_sub_comm, sub_add_cancel] using h₁ (t - r) r hr0 hr1.le
  · rw [he']
    exact h₁ t (1 - r) (by linarith) (by linarith)

lemma conv_tent_bounds {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) {g : ℝ → ℝ}
    (hg : Continuous g) (a b : ℝ) (hb : ∀ t, a ≤ g t ∧ g t ≤ b) (t : ℝ) :
    a ≤ conv (tent h) g t ∧ conv (tent h) g t ≤ b := by
  have hc : Continuous fun u => tent h u * g (t - u) :=
    (tent_continuous h).mul (hg.comp (continuous_const.sub continuous_id))
  constructor
  · have hl := mean_mono ((tent_continuous h).mul continuous_const) hc
        (fun u => mul_le_mul_of_nonneg_left (hb (t - u)).1 (tent_nonneg h u))
    change mean (fun u => tent h u * a) ≤ conv (tent h) g t at hl
    rwa [mean_mul_right, tent_mean hh hh', one_mul] at hl
  · have hu := mean_mono hc ((tent_continuous h).mul continuous_const)
        (fun u => mul_le_mul_of_nonneg_left (hb (t - u)).2 (tent_nonneg h u))
    change conv (tent h) g t ≤ mean (fun u => tent h u * b) at hu
    rwa [mean_mul_right, tent_mean hh hh', one_mul] at hu

lemma conv_tent_close {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) (t : ℝ) :
    |conv (tent h) f t - f t| ≤ h / 3 := by
  have hc : Continuous fun u => f (t - u) :=
    f_continuous.comp (continuous_const.sub continuous_id)
  have he : conv (tent h) f t - f t =
      mean (fun u => tent h u * (f (t - u) - f t)) := by
    have h₁ : Continuous (fun u => tent h u * f (t - u)) := (tent_continuous h).mul hc
    have h₂ : Continuous (fun u => tent h u * f t) := (tent_continuous h).mul continuous_const
    simp only [mul_sub]
    rw [mean_sub h₁ h₂, mean_mul_right, tent_mean hh hh', one_mul]
    rfl
  have hu := mean_mono ((tent_continuous h).mul ((hc.sub continuous_const).abs))
    ((tent_continuous h).mul cdist_continuous)
    (fun u => mul_le_mul_of_nonneg_left (abs_f_sub_le t u) (tent_nonneg h u))
  rw [he]
  calc
    _ ≤ mean (fun u => |tent h u * (f (t - u) - f t)|) :=
      intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ = mean (fun u => tent h u * |f (t - u) - f t|) := by
      simp only [abs_mul, abs_of_nonneg (tent_nonneg _ _)]
    _ ≤ _ := hu.trans_eq (tent_moment hh hh')

/-- The averaging density, made from two periodic tents. -/
noncomputable def beta (h : ℝ) : ℝ → ℝ := conv (tent h) (tent h)

/-- The bounded signed density that maps the shifted Bernoulli factor to `beta`. -/
noncomputable def inverse (h t : ℝ) : ℝ :=
  3 - (tent h (t + h) + tent h (t - h) - 2 * tent h t) / (2 * h^2)

lemma beta_continuous (h : ℝ) : Continuous (beta h) :=
  conv_continuous (tent_continuous h) (tent_continuous h)

lemma beta_periodic (h : ℝ) : Periodic (beta h) 1 := conv_periodic _ (tent_periodic h)

lemma beta_even (h t : ℝ) : beta h (-t) = beta h t :=
  conv_even (tent_periodic h) (tent_periodic h) (tent_even h) (tent_even h) t

lemma beta_mean {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) : mean (beta h) = 1 := by
  unfold beta
  rw [mean_conv (tent_continuous h) (tent_continuous h) (tent_periodic h), tent_mean hh hh', one_mul]

lemma beta_nonneg {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) (t : ℝ) : 0 ≤ beta h t :=
  (conv_tent_bounds hh hh' (tent_continuous h) 0 _ (fun u => ⟨tent_nonneg _ _, tent_le hh u⟩) t).1

lemma inverse_continuous (h : ℝ) : Continuous (inverse h) := by
  unfold inverse
  have ht := tent_continuous h
  exact continuous_const.sub ((((ht.comp (continuous_id.add continuous_const)).add
    (ht.comp (continuous_id.sub continuous_const))).sub (continuous_const.mul ht)).div_const _)

lemma inverse_periodic (h : ℝ) : Periodic (inverse h) 1 := by
  intro u
  unfold inverse
  rw [show u + 1 + h = (u + h) + 1 by ring, show u + 1 - h = (u - h) + 1 by ring]
  rw [tent_periodic h (u + h), tent_periodic h (u - h), tent_periodic h u]

lemma inverse_abs_le {h : ℝ} (hh : 0 < h) (t : ℝ) :
    |inverse h t| ≤ 3 + (h^3)⁻¹ := by
  have hp : 0 < 2 * h^2 := by positivity
  have h₁ := tent_le hh (t + h)
  have h₂ := tent_le hh (t - h)
  have h₃ := tent_le hh t
  have h₄ := tent_nonneg h (t + h)
  have h₅ := tent_nonneg h (t - h)
  have h₆ := tent_nonneg h t
  have he : (h^3)⁻¹ * (2 * h^2) = 2 * h⁻¹ := by field_simp
  have hb : |(tent h (t + h) + tent h (t - h) - 2 * tent h t) / (2 * h^2)| ≤
      (h^3)⁻¹ := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, he, abs_le]
    constructor <;> linarith
  unfold inverse
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; gcongr)

lemma inverse_mean (h : ℝ) : mean (inverse h) = 3 := by
  unfold inverse
  let g : ℝ → ℝ := tent h
  have hg := tent_continuous h
  have hp : Periodic g 1 := tent_periodic h
  change mean (fun t => 3 - (g (t + h) + g (t - h) - 2 * g t) / (2 * h ^ 2)) = _
  have hc₁ : Continuous fun t => g (t + h) := hg.comp (continuous_id.add continuous_const)
  have hc₂ : Continuous fun t => g (t - h) := hg.comp (continuous_id.sub continuous_const)
  have hdiff : Continuous (fun t => g (t + h) + g (t - h) - 2 * g t) :=
    (hc₁.add hc₂).sub (continuous_const.mul hg)
  have hd : Continuous (fun t => (g (t + h) + g (t - h) - 2 * g t) / (2 * h^2)) :=
    hdiff.div_const _
  rw [mean_sub continuous_const hd, mean_const]
  change 3 - (∫ t in (0 : ℝ)..1, (g (t + h) + g (t - h) - 2 * g t) / (2 * h ^ 2)) = _
  rw [intervalIntegral.integral_div]
  change 3 - mean (fun t => g (t + h) + g (t - h) - 2 * g t) / (2 * h ^ 2) = _
  have hadd : Continuous (fun t => g (t + h) + g (t - h)) := hc₁.add hc₂
  have hmul : Continuous (fun t => (2 : ℝ) * g t) := continuous_const.mul hg
  rw [mean_sub hadd hmul, mean_add hc₁ hc₂, mean_mul,
    mean_shift hp h, show (fun t => g (t + h)) = (fun t => g (t - -h)) by simp, mean_shift hp (-h)]
  rw [show mean g + mean g - 2 * mean g = 0 by ring, zero_div, sub_zero]

lemma inverse_conv_f {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) :
    conv (inverse h) f = beta h := by
  funext t
  let g : ℝ → ℝ := tent h
  let A : ℝ → ℝ := fun u => f (t - u)
  have hg := tent_continuous h
  have hp : Periodic g 1 := tent_periodic h
  have hA : Continuous A := f_continuous.comp (continuous_const.sub continuous_id)
  have hAp : Periodic A 1 := periodic_sub f f_periodic t
  have h₁ : Continuous fun u => g (u + h) := hg.comp (continuous_id.add continuous_const)
  have h₂ : Continuous fun u => g (u - h) := hg.comp (continuous_id.sub continuous_const)
  have hshift (s : ℝ) :
      mean (fun u => g (u - s) * A u) = mean (fun u => g u * A (u + s)) := by
    have he : Periodic (fun u => g u * A (u + s)) 1 := by
      intro u
      change g (u + 1) * A (u + 1 + s) = g u * A (u + s)
      rw [show u + 1 + s = u + s + 1 by ring, hp, hAp]
    rw [← mean_shift he s]
    congr 1
    funext u
    rw [sub_add_cancel]
  have hmain :
      conv (inverse h) f t = 3 * mean A -
        (mean (fun u => g u * (A (u - h) + A (u + h) - 2 * A u))) / (2 * h^2) := by
    change mean (fun u => (3 - (g (u + h) + g (u - h) - 2 * g u) / (2 * h^2)) * A u) = _
    let D : ℝ → ℝ := fun u => g (u + h) + g (u - h) - 2 * g u
    have hD : Continuous D := (h₁.add h₂).sub (continuous_const.mul hg)
    have hc : Continuous (fun u => (D u * A u) / (2 * h^2)) := (hD.mul hA).div_const _
    have hm : Continuous (fun u => (3 : ℝ) * A u) := continuous_const.mul hA
    change mean (fun u => (3 - D u / (2 * h^2)) * A u) = _
    simp only [sub_mul, div_mul_eq_mul_div]
    rw [mean_sub hm hc, mean_mul]
    change 3 * mean A - (∫ u in (0 : ℝ)..1, D u * A u / (2 * h^2)) = _
    rw [intervalIntegral.integral_div]
    change 3 * mean A - mean (fun u => D u * A u) / (2 * h^2) = _
    congr 2
    let U : ℝ → ℝ := fun u => g (u + h) * A u
    let V : ℝ → ℝ := fun u => g (u - h) * A u
    let W : ℝ → ℝ := fun u => g u * A u
    let U' : ℝ → ℝ := fun u => g u * A (u - h)
    let V' : ℝ → ℝ := fun u => g u * A (u + h)
    have hU : Continuous U := h₁.mul hA
    have hV : Continuous V := h₂.mul hA
    have hW : Continuous W := hg.mul hA
    have hU' : Continuous U' := hg.mul (hA.comp (continuous_id.sub continuous_const))
    have hV' : Continuous V' := hg.mul (hA.comp (continuous_id.add continuous_const))
    have he₁ : (fun u => D u * A u) = (fun u => U u + V u - 2 * W u) := by
      funext u
      dsimp [D, U, V, W]
      ring
    have he₂ : (fun u => g u * (A (u - h) + A (u + h) - 2 * A u)) =
        (fun u => U' u + V' u - 2 * W u) := by
      funext u
      dsimp [U', V', W]
      ring
    have hUe : mean U = mean U' := by simpa only [U, U', sub_eq_add_neg, neg_neg] using hshift (-h)
    have hVe : mean V = mean V' := hshift h
    have hleft : Continuous (fun u => U u + V u) := hU.add hV
    have hright : Continuous (fun u => U' u + V' u) := hU'.add hV'
    have htwice : Continuous (fun u => 2 * W u) := continuous_const.mul hW
    rw [he₁, he₂, mean_sub hleft htwice, mean_sub hright htwice,
      mean_add hU hV, mean_add hU' hV', hUe, hVe]
  rw [hmain, show mean A = 1 / 3 by exact (mean_reflect f_periodic t).trans integral_f]
  have he : (fun u => g u * (A (u - h) + A (u + h) - 2 * A u)) =
      (fun u => (2 * h^2) * (g u * (1 - g (t - u)))) := by
    funext u
    dsimp [A]
    rw [show t - (u - h) = t - u + h by ring, show t - (u + h) = t - u - h by ring,
      f_second_difference hh hh']
    dsimp [g]
    ring
  rw [he, mean_mul, mul_div_cancel_left₀ _ (by positivity : (2 * h^2 : ℝ) ≠ 0)]
  simp only [mul_sub, mul_one]
  have hprod : Continuous (fun u => g u * g (t - u)) :=
    hg.mul (hg.comp (continuous_const.sub continuous_id))
  rw [mean_sub (show Continuous g from hg) hprod, tent_mean hh hh']
  change 3 * (1 / 3) - (1 - beta h t) = _
  ring

end GreedyDiscrepancy.Torus
