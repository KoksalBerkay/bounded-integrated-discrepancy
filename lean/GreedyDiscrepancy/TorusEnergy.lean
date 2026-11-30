import GreedyDiscrepancy.TorusConvolution

/-! Energy bounds for greedy continuations with the shifted Bernoulli kernel. -/

namespace GreedyDiscrepancy.Torus

open Function MeasureTheory

private noncomputable def mean2 (G : Point → ℝ) : ℝ :=
  mean fun s => mean fun t => G (s, t)

private lemma continuous_mean_snd {G : Point → ℝ} (hG : Continuous G) :
    Continuous fun s => mean fun t => G (s, t) :=
  continuous_mean hG

private lemma mean2_const (c : ℝ) : mean2 (fun _ => c) = c := by
  simp only [mean2, mean_const]

private lemma mean2_mul (c : ℝ) (G : Point → ℝ) :
    mean2 (fun z => c * G z) = c * mean2 G := by simp only [mean2, mean_mul]

private lemma mean2_add {G H : Point → ℝ} (hG : Continuous G) (hH : Continuous H) :
    mean2 (fun z => G z + H z) = mean2 G + mean2 H := by
  have he (s : ℝ) : mean (fun t => G (s, t) + H (s, t)) =
      mean (fun t => G (s, t)) + mean (fun t => H (s, t)) := by
    exact mean_add (hG.comp (continuous_const.prodMk continuous_id))
      (hH.comp (continuous_const.prodMk continuous_id))
  simp only [mean2, he]
  exact mean_add (continuous_mean_snd hG) (continuous_mean_snd hH)

private lemma mean2_sub {G H : Point → ℝ} (hG : Continuous G) (hH : Continuous H) :
    mean2 (fun z => G z - H z) = mean2 G - mean2 H := by
  have he (s : ℝ) : mean (fun t => G (s, t) - H (s, t)) =
      mean (fun t => G (s, t)) - mean (fun t => H (s, t)) := by
    exact mean_sub (hG.comp (continuous_const.prodMk continuous_id))
      (hH.comp (continuous_const.prodMk continuous_id))
  simp only [mean2, he]
  exact mean_sub (continuous_mean_snd hG) (continuous_mean_snd hH)

private lemma mean2_mono {G H : Point → ℝ} (hG : Continuous G) (hH : Continuous H)
    (h : ∀ z, G z ≤ H z) : mean2 G ≤ mean2 H :=
  mean_mono (continuous_mean_snd hG) (continuous_mean_snd hH) fun s =>
    mean_mono (hG.comp (continuous_const.prodMk continuous_id))
      (hH.comp (continuous_const.prodMk continuous_id)) (fun t => h (s, t))

private lemma mean2_product (g q : ℝ → ℝ) :
    mean2 (fun z => g z.1 * q z.2) = mean g * mean q := by
  simp only [mean2, mean_mul, mean_mul_right]

private lemma mean2_sum_map {α : Type*} (xs : List α) (G : α → Point → ℝ)
    (hG : ∀ x ∈ xs, Continuous (G x)) :
    mean2 (fun z => (xs.map fun x => G x z).sum) = (xs.map fun x => mean2 (G x)).sum := by
  induction xs with
  | nil => exact mean2_const 0
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [mean2_add (hG x (by simp)) (continuous_sum_map xs G fun y hy => hG y (by simp [hy])),
      ih (fun y hy => hG y (by simp [hy]))]

private noncomputable def weight (q : ℝ → ℝ) (z w : Point) : ℝ :=
  q (z.1 - w.1) * q (z.2 - w.2)

private noncomputable def weighted (q : ℝ → ℝ) (G : Point → ℝ) (z : Point) : ℝ :=
  mean2 fun w => weight q z w * G w

private lemma weight_continuous {q : ℝ → ℝ} (hq : Continuous q) (z : Point) :
    Continuous (weight q z) :=
  (hq.comp (continuous_const.sub continuous_fst)).mul (hq.comp (continuous_const.sub continuous_snd))

private lemma weighted_const {q : ℝ → ℝ} (hq : Periodic q 1) (c : ℝ) (z : Point) :
    weighted q (fun _ => c) z = c * (mean q)^2 := by
  unfold weighted
  simp only [mul_comm _ c, mean2_mul]
  change c * mean2 (fun w => q (z.1 - w.1) * q (z.2 - w.2)) = _
  rw [mean2_product (fun t => q (z.1 - t)) (fun t => q (z.2 - t)),
    mean_reflect hq, mean_reflect hq, pow_two]

private lemma weighted_add_const {q : ℝ → ℝ} (hq : Continuous q) (hp : Periodic q 1)
    {G : Point → ℝ} (hG : Continuous G) (c : ℝ) (z : Point) :
    weighted q (fun w => G w + c) z = weighted q G z + c * (mean q)^2 := by
  unfold weighted
  simp only [mul_add]
  have hl : Continuous fun w => weight q z w * G w := (weight_continuous hq z).mul hG
  have hr : Continuous fun w => weight q z w * c := (weight_continuous hq z).mul continuous_const
  rw [mean2_add hl hr]
  exact congrArg (_ + ·) (weighted_const hp c z)

private lemma weighted_sum_map {α : Type*} (xs : List α) {q : ℝ → ℝ} (hq : Continuous q)
    (G : α → Point → ℝ) (hG : ∀ x ∈ xs, Continuous (G x)) (z : Point) :
    weighted q (fun w => (xs.map fun x => G x w).sum) z =
      (xs.map fun x => weighted q (G x) z).sum := by
  unfold weighted
  simp_rw [← sum_map_mul_left]
  exact mean2_sum_map xs (fun x w => weight q z w * G x w)
    (fun x hx => (weight_continuous hq z).mul (hG x hx))

private lemma weighted_mono {q : ℝ → ℝ} (hq : Continuous q) (hn : ∀ t, 0 ≤ q t)
    {G H : Point → ℝ} (hG : Continuous G) (hH : Continuous H) (h : ∀ w, G w ≤ H w)
    (z : Point) : weighted q G z ≤ weighted q H z :=
  mean2_mono ((weight_continuous hq z).mul hG) ((weight_continuous hq z).mul hH)
    (fun w => mul_le_mul_of_nonneg_left (h w) (mul_nonneg (hn _) (hn _)))

private lemma weighted_K {q : ℝ → ℝ} (hq : Continuous q) (hp : Periodic q 1) (x z : Point) :
    weighted q (fun w => K (w - x)) z =
      conv f q (z.1 - x.1) * conv f q (z.2 - x.2) - (mean q)^2 / 9 := by
  have hline (a b : ℝ) : mean (fun w => q (a - w) * f (w - b)) = conv f q (a - b) := by
    have hper : Periodic (fun u => f u * q (a - b - u)) 1 :=
      f_periodic.mul (periodic_sub q hp (a - b))
    unfold conv
    rw [← mean_shift hper b]
    congr 1
    funext w
    rw [show a - b - (w - b) = a - w by ring, mul_comm]
  have hsplit : (fun w : Point => K (w - x)) =
      fun w => f (w.1 - x.1) * f (w.2 - x.2) + (-(1 / 9)) := by
    funext w
    change f (w.1 - x.1) * f (w.2 - x.2) - (1 / 9 : ℝ) = _ + _
    ring
  have hc : Continuous (fun w : Point => f (w.1 - x.1) * f (w.2 - x.2)) :=
    (f_continuous.comp (continuous_fst.sub continuous_const)).mul
      (f_continuous.comp (continuous_snd.sub continuous_const))
  rw [hsplit, weighted_add_const hq hp hc]
  have hprod : (fun w : Point => weight q z w * (f (w.1 - x.1) * f (w.2 - x.2))) =
      fun w => (q (z.1 - w.1) * f (w.1 - x.1)) * (q (z.2 - w.2) * f (w.2 - x.2)) := by
    funext w
    unfold weight
    ring
  unfold weighted
  rw [hprod, mean2_product (fun t => q (z.1 - t) * f (t - x.1))
    (fun t => q (z.2 - t) * f (t - x.2)), hline, hline]
  ring

private noncomputable def smoothFactor (h : ℝ) : ℝ → ℝ := conv (beta h) f

private noncomputable def smoothKernel (h : ℝ) (z : Point) : ℝ :=
  smoothFactor h z.1 * smoothFactor h z.2 - 1 / 9

private noncomputable def residual (h : ℝ) (z : Point) : ℝ := K z - smoothKernel h z

private lemma weighted_beta_pot {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2)
    (xs : List Point) (z : Point) :
    weighted (beta h) (pot K xs) z = pot (smoothKernel h) xs z := by
  unfold pot
  rw [weighted_sum_map xs (beta_continuous h) (fun x w => K (w - x))
    (fun x _ => K_continuous.comp (continuous_id.sub continuous_const))]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [weighted_K (beta_continuous h) (beta_periodic h), conv_comm f_periodic (beta_periodic h),
    beta_mean hh hh']
  change _ = smoothFactor h (z.1 - x.1) * smoothFactor h (z.2 - x.2) - 1 / 9
  norm_num [smoothFactor]

private lemma smoothFactor_even (h t : ℝ) : smoothFactor h (-t) = smoothFactor h t :=
  conv_even (beta_periodic h) f_periodic (beta_even h) f_even t

private lemma residual_even (h : ℝ) (z : Point) : residual h (-z) = residual h z := by
  unfold residual
  rw [K_even]
  change K z - (smoothFactor h (-z.1) * smoothFactor h (-z.2) - 1 / 9) = _
  rw [smoothFactor_even, smoothFactor_even]
  rfl

private lemma smoothFactor_bounds {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) (t : ℝ) :
    1 / 4 ≤ smoothFactor h t ∧ smoothFactor h t ≤ 1 / 2 := by
  unfold smoothFactor beta
  rw [conv_assoc (tent_continuous h) (tent_continuous h) f_continuous (tent_periodic h) f_periodic]
  exact conv_tent_bounds hh hh' (conv_continuous (tent_continuous h) f_continuous) _ _
    (conv_tent_bounds hh hh' f_continuous _ _ f_bounds) t

private lemma smoothFactor_close {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) (t : ℝ) :
    |smoothFactor h t - f t| ≤ 2 * h / 3 := by
  let g := conv (tent h) f
  have hg : Continuous g := conv_continuous (tent_continuous h) f_continuous
  have hd : Continuous (fun t => g t - f t) := hg.sub f_continuous
  have hclose : |conv (tent h) (fun t => g t - f t) t| ≤ h / 3 := by
    rw [abs_le]
    exact conv_tent_bounds hh hh' hd _ _ (fun u => abs_le.mp (conv_tent_close hh hh' u)) t
  have he : smoothFactor h t - g t = conv (tent h) (fun t => g t - f t) t := by
    unfold smoothFactor beta
    rw [conv_assoc (tent_continuous h) (tent_continuous h) f_continuous (tent_periodic h) f_periodic]
    change conv (tent h) g t - conv (tent h) f t = _
    unfold conv
    simp only [mul_sub]
    have h₁ : Continuous fun u => tent h u * g (t - u) :=
      (tent_continuous h).mul (hg.comp (continuous_const.sub continuous_id))
    have h₂ : Continuous fun u => tent h u * f (t - u) :=
      (tent_continuous h).mul (f_continuous.comp (continuous_const.sub continuous_id))
    rw [mean_sub h₁ h₂]
  have ht := abs_sub_le (smoothFactor h t) (g t) (f t)
  rw [he] at ht
  have hdiff : |g t - f t| ≤ h / 3 := conv_tent_close hh hh' t
  linarith

private lemma residual_le {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) (z : Point) :
    residual h z ≤ h := by
  have h₁ := f_bounds z.1
  have h₂ := smoothFactor_bounds hh hh' z.2
  have h₃ := (abs_le.mp (smoothFactor_close hh hh' z.1)).1
  have h₄ := (abs_le.mp (smoothFactor_close hh hh' z.2)).1
  have ha : (f z.1 - smoothFactor h z.1) * smoothFactor h z.2 ≤ (2 * h / 3) * (1 / 2) :=
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans
      (mul_le_mul_of_nonneg_left h₂.2 (by positivity))
  have hb : f z.1 * (f z.2 - smoothFactor h z.2) ≤ (1 / 2) * (2 * h / 3) :=
    (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans
      (mul_le_mul_of_nonneg_right h₁.2 (by positivity))
  unfold residual K smoothKernel
  nlinarith

private lemma pot_sub (g q : Point → ℝ) (xs : List Point) (z : Point) :
    pot (fun w => g w - q w) xs z = pot g xs z - pot q xs z :=
  sum_map_sub xs _ _

private lemma energy_split (h : ℝ) (xs : List Point) :
    energy K xs = energy (residual h) xs + energy (smoothKernel h) xs := by
  unfold energy
  have he : pot (residual h) xs = fun z => pot K xs z - pot (smoothKernel h) xs z :=
    funext (pot_sub K (smoothKernel h) xs)
  rw [he, sum_map_sub, sub_add_cancel]

/-! ## The residual energy grows by at most the averaging width per step. -/

private lemma residual_step {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2)
    {xs : List Point} {z : Point} (hz : IsStep K xs z) :
    energy (residual h) (z :: xs) ≤ energy (residual h) xs + h := by
  have hp : pot K xs z ≤ pot (smoothKernel h) xs z := by
    have hm := weighted_mono (beta_continuous h) (beta_nonneg hh hh') continuous_const
      (pot_continuous K_continuous xs) hz z
    rwa [weighted_const (beta_periodic h), beta_mean hh hh', one_pow, mul_one,
      weighted_beta_pot hh hh'] at hm
  rw [energy_cons (residual_even h)]
  change _ + _ + 2 * pot (fun u => K u - smoothKernel h u) xs z ≤ _
  rw [pot_sub]
  linarith [residual_le hh hh' 0]

private lemma residual_bound {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2)
    {init xs : List Point} (hxs : GreedyFrom K init xs) :
    energy (residual h) xs ≤ ((init.length : ℝ)^2 + xs.length - init.length) * h := by
  induction hxs with
  | base =>
    have hpot (x : Point) : pot (residual h) init x ≤ (init.length : ℝ) * h := by
      unfold pot
      rw [← sum_map_const]
      exact sum_map_le init fun _ _ => residual_le hh hh' _
    unfold energy
    calc
      _ ≤ (init.map fun _ => (init.length : ℝ) * h).sum := sum_map_le init fun x _ => hpot x
      _ = _ := by rw [sum_map_const]; ring
  | step _ hz ih =>
    have hstep := residual_step hh hh' hz
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-! ## The retained energy is bounded using the nonnegative shifted potential. -/

private lemma weighted_inverse_pot {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2)
    (xs : List Point) (z : Point) :
    weighted (inverse h) (pot K xs) z =
      (xs.map fun x => weight (beta h) z x - 1).sum := by
  unfold pot
  rw [weighted_sum_map xs (inverse_continuous h) (fun x w => K (w - x))
    (fun x _ => K_continuous.comp (continuous_id.sub continuous_const))]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [weighted_K (inverse_continuous h) (inverse_periodic h),
    conv_comm f_periodic (inverse_periodic h), inverse_conv_f hh hh', inverse_mean]
  norm_num [weight]

private lemma mean2_U (xs : List Point) (p : ℝ) :
    mean2 (fun z => pot K xs z + p) = p := by
  rw [mean2_add (pot_continuous K_continuous xs) continuous_const, mean2_const]
  change (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, pot K xs (s, t)) + p = _
  rw [integral_pot, zero_add]

private lemma smooth_energy_bound {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2)
    {xs : List Point} {z : Point} (hz : IsStep K xs z) :
    energy (smoothKernel h) xs ≤ 4 * (h^6)⁻¹ * (pot K xs z)^2 := by
  let p := -pot K xs z
  let U : Point → ℝ := fun w => pot K xs w + p
  have hU : Continuous U := (pot_continuous K_continuous xs).add continuous_const
  have hUn (w : Point) : 0 ≤ U w := sub_nonneg.mpr (hz w)
  have hUm : mean2 U = p := mean2_U xs p
  let M := 3 + (h^3)⁻¹
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hL (s t : Point) : weight (inverse h) s t ≤ M^2 := by
    calc
      _ ≤ |weight (inverse h) s t| := le_abs_self _
      _ ≤ _ := by
        rw [weight, abs_mul, pow_two]
        exact mul_le_mul (inverse_abs_le hh _) (inverse_abs_le hh _) (abs_nonneg _) hM
  have hbound (w : Point) : weighted (inverse h) U w ≤ M^2 * p := by
    have hg := mean2_mono ((weight_continuous (inverse_continuous h) w).mul hU)
      (continuous_const.mul hU) (fun t => mul_le_mul_of_nonneg_right (hL w t) (hUn t))
    change weighted (inverse h) U w ≤ mean2 (fun t => M^2 * U t) at hg
    rwa [mean2_mul, hUm] at hg
  let F : Point → ℝ := fun w => (xs.map fun x => weight (beta h) w x).sum
  have hF : Continuous F := continuous_sum_map xs _ fun x _ =>
    ((beta_continuous h).comp (continuous_fst.sub continuous_const)).mul
      ((beta_continuous h).comp (continuous_snd.sub continuous_const))
  have hform (w : Point) : weighted (inverse h) U w = F w + (9 * p - xs.length) := by
    change weighted (inverse h) (fun w => pot K xs w + p) w = _
    rw [weighted_add_const (inverse_continuous h) (inverse_periodic h) (pot_continuous K_continuous xs),
      weighted_inverse_pot hh hh', inverse_mean, sum_map_sub, sum_map_const]
    dsimp [F]
    ring
  have houter := mean2_mono ((hF.add continuous_const).mul hU) (continuous_const.mul hU)
    (fun w => mul_le_mul_of_nonneg_right ((hform w).symm ▸ hbound w) (hUn w))
  change mean2 (fun w => (F w + (9 * p - xs.length)) * U w) ≤
    mean2 (fun w => (M^2 * p) * U w) at houter
  rw [mean2_mul, hUm] at houter
  have hpair : mean2 (fun w => F w * U w) = energy (smoothKernel h) xs + xs.length * p := by
    have hswap (x w : Point) : weight (beta h) w x = weight (beta h) x w := by
      unfold weight
      rw [← neg_sub x.1 w.1, ← neg_sub x.2 w.2, beta_even, beta_even]
    have he : (fun w => F w * U w) =
        (fun w => (xs.map fun x => weight (beta h) x w * U w).sum) := by
      funext w
      dsimp [F]
      simp only [hswap, mul_comm _ (U w), sum_map_mul_left]
    have hc (x : Point) : Continuous fun w => weight (beta h) x w * U w :=
      (weight_continuous (beta_continuous h) x).mul hU
    rw [he, mean2_sum_map xs _ (fun x _ => hc x)]
    change (xs.map fun x => weighted (beta h) (fun w => pot K xs w + p) x).sum = _
    simp_rw [weighted_add_const (beta_continuous h) (beta_periodic h) (pot_continuous K_continuous xs),
      weighted_beta_pot hh hh', beta_mean hh hh', one_pow, mul_one]
    rw [sum_map_add, sum_map_const]
    rfl
  simp only [add_mul] at houter
  have hc₁ : Continuous fun w => F w * U w := hF.mul hU
  have hc₂ : Continuous fun w => (9 * p - xs.length) * U w := continuous_const.mul hU
  rw [mean2_add hc₁ hc₂, hpair, mean2_mul, hUm] at houter
  have hh3 : h^3 ≤ 1 / 8 := by nlinarith [pow_le_pow_left₀ hh.le hh' 3]
  have hh8 : 8 ≤ (h^3)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 8) (by positivity : 0 < h^3)]
    simpa using hh3
  have hsq : M^2 ≤ 4 * (h^6)⁻¹ := by
    have hm : M ≤ 2 * (h^3)⁻¹ := by dsimp [M]; linarith
    calc
      _ ≤ (2 * (h^3)⁻¹)^2 := pow_le_pow_left₀ hM hm 2
      _ = _ := by rw [mul_pow, ← inv_pow, ← pow_mul]; norm_num
  have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg p)
  have hp : p^2 = (pot K xs z)^2 := neg_sq _
  nlinarith

/-! ## Energy bounds for greedy lists -/

/-- Fixed-width energy estimate, uniform over all choices of greedy minimizer. -/
theorem energy_le_width {init xs : List Point} (hxs : GreedyFrom K init xs)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) :
    energy K xs ≤ max (5 / 36 * (init.length : ℝ)^2)
      (((init.length : ℝ)^2 + xs.length - init.length) * h +
        4 * (h^6)⁻¹ * (5 / 72)^2 + 5 / 36) := by
  induction hxs with
  | base => exact (energy_le_seed init).trans (le_max_left _ _)
  | @step ys z hys hz ih =>
    let C := 5 / 36 * (init.length : ℝ)^2
    let A := 4 * (h^6)⁻¹ * (5 / 72)^2
    let N (ls : List Point) : ℝ := (init.length : ℝ)^2 + ls.length - init.length
    change energy K ys ≤ max C (N ys * h + A + 5 / 36) at ih
    change energy K (z :: ys) ≤ max C (N (z :: ys) * h + A + 5 / 36)
    have hN : N ys ≤ N (z :: ys) := by simp [N, Nat.cast_add]
    by_cases hinc : energy K (z :: ys) ≤ energy K ys
    · exact hinc.trans (ih.trans (max_le_max le_rfl (by gcongr)))
    · have hstep := energy_cons K_even ys z
      rw [K_zero] at hstep
      have hmin := step_pot_le_zero hz
      have hsmall : -(5 / 72 : ℝ) ≤ pot K ys z := by linarith
      have hsq : (pot K ys z)^2 ≤ (5 / 72 : ℝ)^2 := by nlinarith
      have ha := (smooth_energy_bound hh hh' hz).trans
        (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * (h^6)⁻¹))
      change energy (smoothKernel h) ys ≤ A at ha
      have hr : energy (residual h) ys ≤ N ys * h := residual_bound hh hh' hys
      have hNh := mul_le_mul_of_nonneg_right hN hh.le
      apply le_max_of_le_right
      rw [energy_split h ys] at hstep
      linarith

/-- The energy bound with the exponent and constant from the two-torus estimate. -/
theorem energy_le_rpow {init xs : List Point} (hxs : GreedyFrom K init xs)
    (hn : 1 ≤ xs.length) :
    energy K xs ≤ max (5 / 36 * (init.length : ℝ)^2)
      ((281 / 162) * ((init.length : ℝ)^2 + xs.length - init.length) ^ (6 / 7 : ℝ) + 5 / 36) := by
  let m : ℝ := init.length
  let N : ℝ := m^2 + xs.length - m
  have hn' : (1 : ℝ) ≤ xs.length := by exact_mod_cast hn
  have hlen : m ≤ xs.length := by dsimp [m]; exact_mod_cast greedy_length_le hxs
  have hN : 1 ≤ N := by
    by_cases hm : init.length = 0
    · simpa [N, m, hm] using hn'
    · have hm' : (1 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      dsimp [N]
      nlinarith
  let L := N ^ (1 / 7 : ℝ)
  have hL : 1 ≤ L := Real.one_le_rpow hN (by norm_num)
  have hLp : 0 < L := by linarith
  have hL7 : L^7 = N := by
    dsimp [L]
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ N)]
    norm_num
  have hL6 : L^6 = N ^ (6 / 7 : ℝ) := by
    dsimp [L]
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ N)]
    norm_num
  have hh : 0 < 1 / (2 * L) := by positivity
  have hh' : 1 / (2 * L) ≤ 1 / 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  have hr := energy_le_width hxs hh hh'
  change energy K xs ≤ max (5 / 36 * m^2)
    (N * (1 / (2 * L)) + 4 * ((1 / (2 * L))^6)⁻¹ * (5 / 72)^2 + 5 / 36) at hr
  change energy K xs ≤ max (5 / 36 * m^2) (281 / 162 * N ^ (6 / 7 : ℝ) + 5 / 36)
  have he : N * (1 / (2 * L)) + 4 * ((1 / (2 * L))^6)⁻¹ * (5 / 72)^2 =
      281 / 162 * L^6 := by
    rw [← hL7, div_pow, one_pow, inv_div, div_one]
    field_simp
    ring
  rwa [he, hL6] at hr

/-- A bound of the form `C(m) * n^(6/7)` for every nonempty greedy continuation. -/
theorem energy_le_power {init xs : List Point} (hxs : GreedyFrom K init xs)
    (hn : 1 ≤ xs.length) :
    energy K xs ≤
      ((281 / 162) * (1 + (init.length : ℝ)^2) ^ (6 / 7 : ℝ) +
        (5 / 36) * (1 + (init.length : ℝ)^2)) * (xs.length : ℝ) ^ (6 / 7 : ℝ) := by
  let m : ℝ := init.length
  let n : ℝ := xs.length
  let r : ℝ := 6 / 7
  have hn' : 1 ≤ n := by dsimp [n]; exact_mod_cast hn
  have hlen : m ≤ n := by dsimp [m, n]; exact_mod_cast greedy_length_le hxs
  have hm : 0 ≤ m := by positivity
  have hr : 0 ≤ r := by norm_num [r]
  have hnr : 1 ≤ n ^ r := Real.one_le_rpow hn' hr
  have hbase : 0 ≤ m^2 + n - m := by nlinarith [sq_nonneg m]
  have hN : m^2 + n - m ≤ (1 + m^2) * n := by
    nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hn')]
  have hup := Real.rpow_le_rpow hbase hN hr
  rw [Real.mul_rpow (by positivity : 0 ≤ 1 + m^2) (by linarith : 0 ≤ n)] at hup
  apply (energy_le_rpow hxs hn).trans
  change max (5 / 36 * m^2) (281 / 162 * (m^2 + n - m) ^ r + 5 / 36) ≤
    (281 / 162 * (1 + m^2) ^ r + 5 / 36 * (1 + m^2)) * n ^ r
  rw [max_le_iff, add_mul]
  have hsum := mul_nonneg (show 0 ≤ 281 / 162 * (1 + m^2) ^ r by positivity)
    (show 0 ≤ n ^ r by linarith)
  have hlast := mul_le_mul_of_nonneg_left hnr (show 0 ≤ 5 / 36 * (1 + m^2) by positivity)
  constructor <;> nlinarith [mul_nonneg (show (0 : ℝ) ≤ 281 / 162 by norm_num)
    (sub_nonneg.mpr hup)]

/-! ## Nonnegativity from the one- and two-coordinate sawtooth features -/

private noncomputable def pairSum (xs : List Point) (G : Point → Point → ℝ) : ℝ :=
  (xs.map fun x => (xs.map (G x)).sum).sum

private lemma pairSum_add (xs : List Point) (G H : Point → Point → ℝ) :
    pairSum xs (fun x y => G x y + H x y) = pairSum xs G + pairSum xs H := by
  simp only [pairSum, sum_map_add]

private lemma pairSum_mul (xs : List Point) (G : Point → Point → ℝ) (c : ℝ) :
    pairSum xs (fun x y => c * G x y) = c * pairSum xs G := by
  simp only [pairSum, sum_map_mul_left]

private lemma square_sum (xs : List Point) (g : Point → ℝ) :
    (xs.map g).sum^2 = pairSum xs (fun x y => g x * g y) := by
  simp only [pairSum, sum_map_mul_left, mul_comm _ (xs.map g).sum, pow_two]

private lemma mean_pairSum (xs : List Point) (G : Point → Point → ℝ → ℝ)
    (hg : ∀ x ∈ xs, ∀ y ∈ xs, IntervalIntegrable (G x y) volume 0 1) :
    mean (fun t => pairSum xs (fun x y => G x y t)) =
      pairSum xs (fun x y => mean (G x y)) := by
  have hi (x : Point) (hx : x ∈ xs) (ys : List Point) (hy : ∀ y ∈ ys, y ∈ xs) :
      IntervalIntegrable (fun t => (ys.map fun y => G x y t).sum) volume 0 1 := by
    induction ys with
    | nil => exact intervalIntegrable_const
    | cons y ys ih =>
      exact (hg x hx y (hy y (by simp))).add (ih fun z hz => hy z (by simp [hz]))
  unfold mean pairSum
  rw [integral_sum_map xs (fun x t => (xs.map fun y => G x y t).sum)
    (fun x hx => hi x hx xs (fun _ hy => hy))]
  congr 1
  apply List.map_congr_left
  intro x hx
  exact integral_sum_map xs (G x) (hg x hx)

private lemma axis_pairSum_nonneg (xs : List Point) (u : Point → ℝ) :
    0 ≤ pairSum xs (fun x y => Circle.B2 (u x - u y)) := by
  have he : mean (fun t => ((xs.map fun x => Circle.saw (t - u x)).sum)^2) =
      pairSum xs (fun x y => (1 / 2) * Circle.B2 (u x - u y)) := by
    simp only [square_sum]
    rw [mean_pairSum xs _ (fun x _ y _ => Circle.ii_saw_prod (u x) (u y) 0 1)]
    congr 1
    funext x y
    unfold mean
    rw [Circle.integral_saw_pair]
    ring
  rw [pairSum_mul] at he
  have hn : 0 ≤ mean (fun t => ((xs.map fun x => Circle.saw (t - u x)).sum)^2) :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _)
  linarith

private lemma mixed_pairSum_nonneg (xs : List Point) :
    0 ≤ pairSum xs (fun x y => Circle.B2 (x.1 - y.1) * Circle.B2 (x.2 - y.2)) := by
  let a (x : Point) (s : ℝ) := Circle.saw (s - x.1)
  let b (x : Point) (t : ℝ) := Circle.saw (t - x.2)
  let F (s t : ℝ) := (xs.map fun x => a x s * b x t).sum
  have hin (s : ℝ) : mean (fun t => (F s t)^2) =
      pairSum xs (fun x y => (a x s * a y s) * (Circle.B2 (x.2 - y.2) / 2)) := by
    simp only [F, square_sum]
    have he : (fun t => pairSum xs (fun x y => a x s * b x t * (a y s * b y t))) =
        (fun t => pairSum xs (fun x y => (a x s * a y s) * (b x t * b y t))) := by
      funext t
      congr 1
      funext x y
      ring
    rw [he, mean_pairSum xs _ (fun x _ y _ => (Circle.ii_saw_prod x.2 y.2 0 1).const_mul _)]
    congr 1
    funext x y
    rw [mean_mul]
    exact congrArg (_ * ·) (Circle.integral_saw_pair x.2 y.2)
  have hout : mean (fun s => mean (fun t => (F s t)^2)) =
      pairSum xs (fun x y => (1 / 4) * (Circle.B2 (x.1 - y.1) * Circle.B2 (x.2 - y.2))) := by
    simp only [hin]
    rw [mean_pairSum xs _ (fun x _ y _ => (Circle.ii_saw_prod x.1 y.1 0 1).mul_const _)]
    congr 1
    funext x y
    rw [mean_mul_right]
    have he : mean (fun s => a x s * a y s) = Circle.B2 (x.1 - y.1) / 2 :=
      Circle.integral_saw_pair x.1 y.1
    rw [he]
    ring
  rw [pairSum_mul] at hout
  have hn : 0 ≤ mean (fun s => mean (fun t => (F s t)^2)) :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ =>
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _))
  linarith

/-- The double-sum energy is nonnegative for every list. -/
theorem energy_nonneg (xs : List Point) : 0 ≤ energy K xs := by
  change 0 ≤ pairSum xs (fun x y => K (x - y))
  have he : (fun x y : Point => K (x - y)) = (fun x y =>
      (1 / 3) * Circle.B2 (x.1 - y.1) + (1 / 3) * Circle.B2 (x.2 - y.2) +
      Circle.B2 (x.1 - y.1) * Circle.B2 (x.2 - y.2)) := by
    funext x y
    change (1 / 3 + Circle.B2 (x.1 - y.1)) *
      (1 / 3 + Circle.B2 (x.2 - y.2)) - 1 / 9 = _
    ring
  rw [he, pairSum_add, pairSum_add, pairSum_mul, pairSum_mul]
  have h₁ := axis_pairSum_nonneg xs Prod.fst
  have h₂ := axis_pairSum_nonneg xs Prod.snd
  have h₃ := mixed_pairSum_nonneg xs
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) h₁) (mul_nonneg (by norm_num) h₂)) h₃

end GreedyDiscrepancy.Torus
