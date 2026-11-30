import GreedyDiscrepancy.TorusDecayGram
import GreedyDiscrepancy.TorusDecayPacking

set_option warningAsError true

namespace GreedyDiscrepancy.Torus

open Function MeasureTheory

/-- The probability mean over the two coordinates. -/
noncomputable def torusMean (F : Point → ℝ) : ℝ := mean fun s => mean fun t => F (s, t)

private lemma torusMean_const (a : ℝ) : torusMean (fun _ => a) = a := by
  simp only [torusMean, mean_const]

lemma torusMean_mul (a : ℝ) (F : Point → ℝ) :
    torusMean (fun z => a * F z) = a * torusMean F := by simp only [torusMean, mean_mul]

lemma torusMean_add {F G : Point → ℝ} (hF : Continuous F) (hG : Continuous G) :
    torusMean (fun z => F z + G z) = torusMean F + torusMean G := by
  have h (s : ℝ) : mean (fun t => F (s, t) + G (s, t)) =
      mean (fun t => F (s, t)) + mean (fun t => G (s, t)) :=
    mean_add (hF.comp (continuous_const.prodMk continuous_id))
      (hG.comp (continuous_const.prodMk continuous_id))
  simp only [torusMean, h]
  exact mean_add (continuous_mean hF) (continuous_mean hG)

lemma torusMean_sub {F G : Point → ℝ} (hF : Continuous F) (hG : Continuous G) :
    torusMean (fun z => F z - G z) = torusMean F - torusMean G := by
  have h (s : ℝ) : mean (fun t => F (s, t) - G (s, t)) =
      mean (fun t => F (s, t)) - mean (fun t => G (s, t)) :=
    mean_sub (hF.comp (continuous_const.prodMk continuous_id))
      (hG.comp (continuous_const.prodMk continuous_id))
  simp only [torusMean, h]
  exact mean_sub (continuous_mean hF) (continuous_mean hG)

lemma torusMean_mono {F G : Point → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ z, F z ≤ G z) : torusMean F ≤ torusMean G :=
  mean_mono (continuous_mean hF) (continuous_mean hG) fun s =>
    mean_mono (hF.comp (continuous_const.prodMk continuous_id))
      (hG.comp (continuous_const.prodMk continuous_id)) (fun t => h (s, t))

private lemma torusMean_separable (g h : ℝ → ℝ) :
    torusMean (fun z => g z.1 * h z.2) = mean g * mean h := by
  simp only [torusMean, mean_mul, mean_mul_right]

private lemma torusMean_sum_map {α : Type*} (xs : List α) (F : α → Point → ℝ)
    (hF : ∀ x ∈ xs, Continuous (F x)) :
    torusMean (fun z => (xs.map fun x => F x z).sum) = (xs.map fun x => torusMean (F x)).sum := by
  induction xs with
  | nil => exact torusMean_const 0
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [torusMean_add (hF x (by simp)) (continuous_sum_map xs F fun y hy => hF y (by simp [hy])),
      ih (fun y hy => hF y (by simp [hy]))]

/-- The kernel smoothed independently in its two coordinates. -/
noncomputable def smoothProduct (g h : ℝ → ℝ) (z : Point) : ℝ :=
  conv g f z.1 * conv h f z.2 - 1 / 9

/-- The product smoothed list density, centered by the list length. -/
noncomputable def smoothDensity (g h : ℝ → ℝ) (xs : List Point) (z : Point) : ℝ :=
  (xs.map fun x => g (z.1 - x.1) * h (z.2 - x.2)).sum - (xs.length : ℝ)

lemma smoothDensity_continuous {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (xs : List Point) : Continuous (smoothDensity g h xs) :=
  (continuous_sum_map xs _ (fun _ _ =>
    (hg.comp (continuous_fst.sub continuous_const)).mul
      (hh.comp (continuous_snd.sub continuous_const)))).sub continuous_const

private noncomputable def productWeight (g h : ℝ → ℝ) (z w : Point) : ℝ :=
  g (z.1 - w.1) * h (z.2 - w.2)

private lemma productWeight_continuous {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (z : Point) : Continuous (productWeight g h z) :=
  (hg.comp (continuous_const.sub continuous_fst)).mul (hh.comp (continuous_const.sub continuous_snd))

private lemma productWeight_mean {g h : ℝ → ℝ} (hg : Periodic g 1) (hh : Periodic h 1)
    (z : Point) : torusMean (productWeight g h z) = mean g * mean h := by
  unfold productWeight
  rw [torusMean_separable (fun t => g (z.1 - t)) (fun t => h (z.2 - t)),
    mean_reflect hg, mean_reflect hh]

private lemma averageProductKernel {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (pg : Periodic g 1) (ph : Periodic h 1) (mg : mean g = 1) (mh : mean h = 1) (x z : Point) :
    torusMean (fun w => productWeight g h z w * K (w - x)) = smoothProduct g h (z - x) := by
  have shift (q : ℝ → ℝ) (pq : Periodic q 1) (a b : ℝ) :
      mean (fun w => q (a - w) * f (w - b)) = conv q f (a - b) := by
    rw [conv_comm pq f_periodic, conv]
    have hp : Periodic (fun u => f u * q (a - b - u)) 1 :=
      f_periodic.mul (periodic_sub q pq (a - b))
    rw [← mean_shift hp b]
    congr 1
    funext w
    rw [show a - b - (w - b) = a - w by ring, mul_comm]
  let A : Point → ℝ := fun w => (g (z.1 - w.1) * f (w.1 - x.1)) *
    (h (z.2 - w.2) * f (w.2 - x.2))
  have hc : Continuous A :=
    ((hg.comp (continuous_const.sub continuous_fst)).mul
      (f_continuous.comp (continuous_fst.sub continuous_const))).mul
    ((hh.comp (continuous_const.sub continuous_snd)).mul
      (f_continuous.comp (continuous_snd.sub continuous_const)))
  have he : (fun w => productWeight g h z w * K (w - x)) =
      fun w => A w - (1 / 9) * productWeight g h z w := by
    funext w
    change _ * (f (w.1 - x.1) * f (w.2 - x.2) - 1 / 9) = _
    dsimp [A, productWeight]
    ring
  have hw : Continuous (fun w => (1 / 9 : ℝ) * productWeight g h z w) :=
    continuous_const.mul (productWeight_continuous hg hh z)
  rw [he, torusMean_sub hc hw,
    torusMean_mul, productWeight_mean pg ph, mg, mh, mul_one]
  unfold A
  rw [torusMean_separable (fun t => g (z.1 - t) * f (t - x.1))
    (fun t => h (z.2 - t) * f (t - x.2)), shift g pg, shift h ph]
  rw [mul_one]
  rfl

private lemma averageProductPotential {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (pg : Periodic g 1) (ph : Periodic h 1) (mg : mean g = 1) (mh : mean h = 1)
    (xs : List Point) (z : Point) :
    torusMean (fun w => productWeight g h z w * pot K xs w) = pot (smoothProduct g h) xs z := by
  unfold pot
  simp_rw [← sum_map_mul_left]
  rw [torusMean_sum_map xs (fun x w => productWeight g h z w * K (w - x)) (by
    intro x _
    exact (productWeight_continuous hg hh z).mul (K_continuous.comp (continuous_id.sub continuous_const)))]
  simp_rw [averageProductKernel hg hh pg ph mg mh]

lemma smoothProduct_step {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (pg : Periodic g 1) (ph : Periodic h 1) (mg : mean g = 1) (mh : mean h = 1)
    (ng : ∀ t, 0 ≤ g t) (nh : ∀ t, 0 ≤ h t)
    {xs : List Point} {z : Point} (hz : IsStep K xs z) :
    pot K xs z ≤ pot (smoothProduct g h) xs z := by
  have hw := productWeight_continuous hg hh z
  have hleft : Continuous (fun w => pot K xs z * productWeight g h z w) := continuous_const.mul hw
  have hright : Continuous (fun w => productWeight g h z w * pot K xs w) :=
    hw.mul (pot_continuous K_continuous xs)
  have H := torusMean_mono hleft hright
    (fun w => by
      rw [mul_comm (pot K xs z)]
      exact mul_le_mul_of_nonneg_left (hz w) (mul_nonneg (ng _) (nh _)))
  rw [torusMean_mul, productWeight_mean pg ph, mg, mh, mul_one, mul_one,
    averageProductPotential hg hh pg ph mg mh] at H
  exact H

/-- The shifted potential at a minimizing insertion point. -/
noncomputable def liftedPotential (xs : List Point) (z w : Point) : ℝ :=
  pot K xs w - pot K xs z

lemma liftedPotential_continuous (xs : List Point) (z : Point) :
    Continuous (liftedPotential xs z) := (pot_continuous K_continuous xs).sub continuous_const

lemma liftedPotential_nonneg {xs : List Point} {z : Point} (hz : IsStep K xs z) (w : Point) :
    0 ≤ liftedPotential xs z w := sub_nonneg.mpr (hz w)

lemma liftedPotential_mean (xs : List Point) (z : Point) :
    torusMean (liftedPotential xs z) = -pot K xs z := by
  unfold liftedPotential
  rw [torusMean_sub (pot_continuous K_continuous xs) continuous_const, torusMean_const,
    show torusMean (pot K xs) = 0 from integral_pot xs, zero_sub]

/-- Smoothed energy is the pairing of the smoothed centered density with the
nonnegative shifted potential. -/
theorem smoothProduct_energy_eq {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (pg : Periodic g 1) (ph : Periodic h 1) (mg : mean g = 1) (mh : mean h = 1)
    (eg : ∀ t, g (-t) = g t) (eh : ∀ t, h (-t) = h t) (xs : List Point) (z : Point) :
    energy (smoothProduct g h) xs = torusMean (fun w => smoothDensity g h xs w * liftedPotential xs z w) := by
  let U := liftedPotential xs z
  let P := pot K xs z
  have hw (x : Point) : torusMean (fun w => productWeight g h x w * U w) =
      pot (smoothProduct g h) xs x - P := by
    have hc := productWeight_continuous hg hh x
    change torusMean (fun w => productWeight g h x w * (pot K xs w - P)) = _
    simp_rw [mul_sub]
    have hleft : Continuous (fun w => productWeight g h x w * pot K xs w) :=
      hc.mul (pot_continuous K_continuous xs)
    have hright : Continuous (fun w => productWeight g h x w * P) := hc.mul continuous_const
    rw [torusMean_sub hleft hright,
      averageProductPotential hg hh pg ph mg mh]
    simp_rw [mul_comm _ P, torusMean_mul, productWeight_mean pg ph, mg, mh, mul_one]
  have he (w x : Point) : productWeight g h w x = productWeight g h x w := by
    unfold productWeight
    rw [← neg_sub x.1 w.1, ← neg_sub x.2 w.2, eg, eh]
  change energy (smoothProduct g h) xs =
    torusMean (fun w => ((xs.map fun x => productWeight g h w x).sum - (xs.length : ℝ)) * U w)
  have hform (w : Point) : (xs.map fun x => productWeight g h w x).sum * U w =
      (xs.map fun x => productWeight g h x w * U w).sum := by
    simp_rw [he w, mul_comm _ (U w), sum_map_mul_left]
  simp_rw [sub_mul]
  have hsub : Continuous (fun w => (xs.length : ℝ) * U w) :=
    continuous_const.mul (liftedPotential_continuous xs z)
  simp_rw [hform]
  have hsum : Continuous (fun w => (xs.map fun x => productWeight g h x w * U w).sum) :=
    continuous_sum_map xs _ (fun x _ =>
      (productWeight_continuous hg hh x).mul (liftedPotential_continuous xs z))
  rw [torusMean_sub hsum hsub,
    torusMean_sum_map xs (fun x w => productWeight g h x w * U w)
      (fun x _ => (productWeight_continuous hg hh x).mul (liftedPotential_continuous xs z)),
    torusMean_mul, liftedPotential_mean]
  simp_rw [hw, sum_map_sub, sum_map_const]
  unfold energy P
  ring

lemma liftedPotential_pair_abs_le {xs : List Point} {z : Point} (hz : IsStep K xs z)
    {F : Point → ℝ} (hF : Continuous F) (B : ℝ) (hB : ∀ w, |F w| ≤ B) :
    |torusMean (fun w => F w * liftedPotential xs z w)| ≤ B * (-pot K xs z) := by
  let U := liftedPotential xs z
  have hU := liftedPotential_continuous xs z
  have hl : Continuous (fun w => (-B) * U w) := continuous_const.mul hU
  have hr : Continuous (fun w => B * U w) := continuous_const.mul hU
  have hFU : Continuous (fun w => F w * U w) := hF.mul hU
  apply abs_le.mpr
  constructor
  · have H := torusMean_mono hl hFU
      (fun w => mul_le_mul_of_nonneg_right (abs_le.mp (hB w)).1 (liftedPotential_nonneg hz w))
    dsimp only [U] at H
    rw [torusMean_mul, liftedPotential_mean] at H
    linarith
  · have H := torusMean_mono hFU hr
      (fun w => mul_le_mul_of_nonneg_right (abs_le.mp (hB w)).2 (liftedPotential_nonneg hz w))
    dsimp only [U] at H
    rw [torusMean_mul, liftedPotential_mean] at H
    exact H

private lemma pot_sub_kernel (A B : Point → ℝ) (xs : List Point) (z : Point) :
    pot (fun w => A w - B w) xs z = pot A xs z - pot B xs z := by
  simp only [pot, sum_map_sub]

lemma energy_sub_kernel (A B : Point → ℝ) (xs : List Point) :
    energy (fun z => A z - B z) xs = energy A xs - energy B xs := by
  unfold energy
  change (xs.map fun x => pot (fun z => A z - B z) xs x).sum = _
  simp_rw [pot_sub_kernel, sum_map_sub]

lemma energy_residual_bound {init xs : List Point} (hxs : GreedyFrom K init xs)
    {R : Point → ℝ} (hR : ∀ w, R (-w) = R w)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : ∀ w, R w ≤ δ)
    (hs : ∀ {ys z}, IsStep K ys z → pot R ys z ≤ 0) :
    energy R xs ≤ ((init.length : ℝ)^2 + xs.length) * δ := by
  induction hxs with
  | base =>
    have H := pairTotal_le init init (G := fun x y => R (x - y)) (H := fun _ _ => δ)
      (fun x _ y _ => hd (x - y))
    change energy R init ≤ _ at H
    simp only [pairTotal, sum_map_const] at H
    nlinarith [mul_nonneg (Nat.cast_nonneg init.length : (0 : ℝ) ≤ init.length) hδ]
  | @step ys z hys hz ih =>
    rw [energy_cons hR]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [hd 0, hs hz]

/-- The loss in joint energy on tent smoothing is bounded by the greedy
insertion budget times the smoothing width. -/
theorem joint_tent_residual_le {init xs : List Point} (hxs : GreedyFrom K init xs)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) :
    energy K xs - energy (smoothProduct (tent h) (tent h)) xs ≤
      ((init.length : ℝ)^2 + xs.length) * h := by
  rw [← energy_sub_kernel]
  refine energy_residual_bound hxs ?_ hh.le ?_ ?_
  · intro w
    unfold smoothProduct
    rw [K_even]
    change K w - (conv (tent h) f (-w.1) * conv (tent h) f (-w.2) - 1 / 9) = _
    rw [conv_even (tent_periodic h) f_periodic (tent_even h) f_even,
      conv_even (tent_periodic h) f_periodic (tent_even h) f_even]
  · intro w
    let F := conv (tent h) f
    have hb (t : ℝ) := conv_tent_bounds hh hh' f_continuous (1 / 4) (1 / 2) f_bounds t
    have hc (t : ℝ) := abs_le.mp (conv_tent_close hh hh' t)
    change f w.1 * f w.2 - 1 / 9 - (F w.1 * F w.2 - 1 / 9) ≤ h
    have h1 := mul_le_mul (show f w.1 - F w.1 ≤ h / 3 by linarith [(hc w.1).1])
      (f_bounds w.2).2 (by linarith [(f_bounds w.2).1]) (by positivity : 0 ≤ h / 3)
    have h2 := mul_le_mul (show f w.2 - F w.2 ≤ h / 3 by linarith [(hc w.2).1])
      (hb w.1).2 (by linarith [(hb w.1).1]) (by positivity : 0 ≤ h / 3)
    nlinarith
  · intro ys z hz
    rw [pot_sub_kernel]
    exact sub_nonpos.mpr (smoothProduct_step (tent_continuous h) (tent_continuous h)
      (tent_periodic h) (tent_periodic h) (tent_mean hh hh') (tent_mean hh hh')
      (tent_nonneg h) (tent_nonneg h) hz)

/-- The absolute potential is bounded by the energy norm of the point list. -/
lemma pot_abs_le_sqrt_energy (xs : List Point) (z : Point) :
    |pot K xs z| ≤ Real.sqrt (energy K xs) := by
  let G := fun x y : Point => K (x - y)
  have hs (x y : Point) : G x y = G y x := by dsimp [G]; rw [← neg_sub y x, K_even]
  have h := positivePair_K.cauchy hs [(z, 1)] (xs.map fun x => (x, 1))
  rw [show [(z, (1 : ℝ))] = [z].map (fun y => (y, 1)) by rfl, gram_ones, gram_ones, gram_ones] at h
  have hg : pairTotal [z] [z] G = 5 / 36 := by simp [pairTotal, G, K_zero]
  have hv : pairTotal [z] xs G = pot K xs z := by simp [pairTotal, G, pot]
  rw [hg, hv] at h
  change (pot K xs z)^2 ≤ 5 / 36 * energy K xs at h
  have he := energy_nonneg xs
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs, Real.sq_sqrt he]
  linarith

lemma energy_le_linear {init xs : List Point} (hxs : GreedyFrom K init xs) :
    energy K xs ≤ (init.length : ℝ)^2 + xs.length := by
  have hn : (0 : ℝ) ≤ xs.length := Nat.cast_nonneg _
  by_cases hsmall : xs.length ≤ 2
  · have hsmall' : (xs.length : ℝ) ≤ 2 := by exact_mod_cast hsmall
    nlinarith [energy_le_seed xs, mul_nonneg hn (sub_nonneg.mpr hsmall')]
  · have hlarge : (3 : ℝ) ≤ xs.length := by
      have h : 3 ≤ xs.length := by omega
      exact_mod_cast h
    apply (energy_le_width hxs (h := 1 / 2) (by norm_num) (by norm_num)).trans
    rw [max_le_iff]
    norm_num
    have hm : (0 : ℝ) ≤ init.length := Nat.cast_nonneg _
    constructor <;> nlinarith [sq_nonneg (init.length : ℝ)]

private noncomputable def tentDelta (h : ℝ) (g : ℝ → ℝ) (q : ℝ) : ℝ :=
  (g (q + h) + g (q - h) - 2 * g q) / (2 * h^2)

private lemma tentDelta_abs_le {h : ℝ} (hh : 0 < h) {g : ℝ → ℝ} {B : ℝ}
    (hb : ∀ q, |g q| ≤ B) (q : ℝ) :
    |tentDelta h g q| ≤ (2 / h^2) * B := by
  rw [tentDelta, abs_div, abs_of_pos (by positivity : 0 < 2 * h^2)]
  apply (div_le_iff₀ (by positivity : 0 < 2 * h^2)).mpr
  rw [show 2 / h^2 * B * (2 * h^2) = 4 * B by field_simp; ring]
  have ha := abs_le.mp (hb (q + h))
  have hc := abs_le.mp (hb (q - h))
  have hq := abs_le.mp (hb q)
  exact abs_le.mpr ⟨by linarith [ha.1, hc.1, hq.2], by linarith [ha.2, hc.2, hq.1]⟩

private lemma tentDelta_sum_product {α : Type*} (xs : List α)
    (h q c : ℝ) (a : α → ℝ) (g : α → ℝ → ℝ) :
    tentDelta h (fun r => (xs.map fun x => a x * g x r).sum - c) q =
      (xs.map fun x => a x * tentDelta h (g x) q).sum := by
  induction xs with
  | nil => simp [tentDelta, show -c + -c + 2 * c = 0 by ring]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at *
    rw [← ih]
    unfold tentDelta
    ring

private lemma tentDelta_f {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) (q y : ℝ) :
    tentDelta h (fun t => f (t - y)) q = 1 - tent h (q - y) := by
  unfold tentDelta
  apply (div_eq_iff (by positivity : (2 * h^2 : ℝ) ≠ 0)).mpr
  dsimp only
  rw [show q + h - y = q - y + h by ring, show q - h - y = q - y - h by ring,
    f_second_difference hh hh']
  ring

private lemma pot_coord_mean (xs : List Point) (second : Bool) (r : ℝ) :
    mean (fun v => pot K xs (if second then (v, r) else (r, v))) =
      (xs.map fun x => (1 / 3) * f (r - project second x)).sum - xs.length * (1 / 9) := by
  have H (x : Point) : Continuous (fun v => K ((if second then (v, r) else (r, v)) - x)) := by
    apply K_continuous.comp
    cases second
    · exact (continuous_const.prodMk continuous_id).sub continuous_const
    · exact (continuous_id.prodMk continuous_const).sub continuous_const
  unfold pot
  rw [mean_sum_map xs _ (fun x _ => H x), ← sum_map_const, ← sum_map_sub]
  congr 1
  apply List.map_congr_left
  intro x _
  have hprod : Continuous (fun v => f (v - project (!second) x) * f (r - project second x)) :=
    (f_continuous.comp (continuous_id.sub continuous_const)).mul continuous_const
  rw [show (fun v => K ((if second then (v, r) else (r, v)) - x)) =
    (fun v => f (v - project (!second) x) * f (r - project second x) - 1 / 9) by
      funext v
      cases second
      · change f (r - x.1) * f (v - x.2) - 1 / 9 =
          f (v - x.2) * f (r - x.1) - 1 / 9
        rw [mul_comm]
      · rfl, mean_sub hprod continuous_const, mean_mul_right, mean_shift f_periodic,
    show mean f = 1 / 3 from integral_f, mean_const]

lemma axis_tent_centered_le (xs : List Point) (second : Bool)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) (q : ℝ) :
    |(xs.map fun x => 1 - tent h (q - project second x)).sum| ≤
      (6 / h^2) * Real.sqrt (energy K xs) := by
  let P (r : ℝ) := mean (fun v => pot K xs (if second then (v, r) else (r, v)))
  have hb (r : ℝ) : |P r| ≤ Real.sqrt (energy K xs) := by
    have hcont : Continuous (fun v => pot K xs (if second then (v, r) else (r, v))) := by
      apply (pot_continuous K_continuous xs).comp
      cases second
      · exact continuous_const.prodMk continuous_id
      · exact continuous_id.prodMk continuous_const
    have h := fun v : ℝ => abs_le.mp (pot_abs_le_sqrt_energy xs (if second then (v, r) else (r, v)))
    apply abs_le.mpr
    constructor
    · rw [← mean_const (-Real.sqrt (energy K xs))]
      exact mean_mono continuous_const hcont (fun v => (h v).1)
    · rw [← mean_const (Real.sqrt (energy K xs))]
      exact mean_mono hcont continuous_const (fun v => (h v).2)
  have H := tentDelta_abs_le hh hb q
  have hP : P = fun r =>
      (xs.map fun x => (1 / 3) * f (r - project second x)).sum - xs.length * (1 / 9) :=
    funext (pot_coord_mean xs second)
  rw [hP, tentDelta_sum_product] at H
  simp_rw [tentDelta_f hh hh', sum_map_mul_left, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)] at H
  simp only [div_eq_mul_inv] at H ⊢
  linarith

private lemma joint_tent_centered_le (xs : List Point) {h : ℝ}
    (hh : 0 < h) (hh' : h ≤ 1 / 2) (z : Point) :
    |(xs.map fun x => (1 - tent h (z.1 - x.1)) * (1 - tent h (z.2 - x.2))).sum| ≤
      (4 / h^4) * Real.sqrt (energy K xs) := by
  let P (s t : ℝ) := pot K xs (s, t)
  let Q (s : ℝ) := tentDelta h (P s) z.2
  have H (s : ℝ) : |Q s| ≤ (2 / h^2) * Real.sqrt (energy K xs) :=
    tentDelta_abs_le hh (fun t => pot_abs_le_sqrt_energy xs (s, t)) z.2
  have H' := tentDelta_abs_le hh H z.1
  have hQ : Q = fun s =>
      (xs.map fun x => (1 - tent h (z.2 - x.2)) * f (s - x.1)).sum := by
    funext s
    have hP : P s = fun t =>
        (xs.map fun x => f (s - x.1) * f (t - x.2)).sum - xs.length * (1 / 9) := by
      funext t
      unfold P pot
      rw [← sum_map_const, ← sum_map_sub]
      rfl
    unfold Q
    rw [hP, tentDelta_sum_product]
    simp_rw [tentDelta_f hh hh', mul_comm]
  rw [hQ] at H'
  rw [show (fun s => (xs.map fun x => (1 - tent h (z.2 - x.2)) * f (s - x.1)).sum) =
    (fun s => (xs.map fun x => (1 - tent h (z.2 - x.2)) * f (s - x.1)).sum - 0) by
      funext s; rw [sub_zero]] at H'
  rw [tentDelta_sum_product] at H'
  simp_rw [tentDelta_f hh hh', mul_comm (1 - tent h (z.2 - _))] at H'
  exact H'.trans_eq (by field_simp; ring)

lemma smoothDensity_tent_abs_le (xs : List Point) {h : ℝ}
    (hh : 0 < h) (hh' : h ≤ 1 / 2) (z : Point) :
    |smoothDensity (tent h) (tent h) xs z| ≤ (16 / h^4) * Real.sqrt (energy K xs) := by
  let D₁ := (xs.map fun x => 1 - tent h (z.1 - x.1)).sum
  let D₂ := (xs.map fun x => 1 - tent h (z.2 - x.2)).sum
  let D₁₂ := (xs.map fun x => (1 - tent h (z.1 - x.1)) * (1 - tent h (z.2 - x.2))).sum
  have hD : smoothDensity (tent h) (tent h) xs z = D₁₂ - D₁ - D₂ := by
    unfold smoothDensity D₁ D₂ D₁₂
    rw [← sum_map_sub, ← sum_map_sub, ← mul_one (xs.length : ℝ), ← sum_map_const, ← sum_map_sub]
    congr 1
    apply List.map_congr_left
    intro x _
    ring
  have h₁ := axis_tent_centered_le xs false hh hh' z.1
  have h₂ := axis_tent_centered_le xs true hh hh' z.2
  have h₁₂ := joint_tent_centered_le xs hh hh' z
  change |D₁| ≤ _ at h₁
  change |D₂| ≤ _ at h₂
  change |D₁₂| ≤ _ at h₁₂
  have hp : h^4 ≤ h^2 := by
    calc
      h^4 = h^2 * h^2 := by ring
      _ ≤ h^2 * 1 := mul_le_mul_of_nonneg_left (by nlinarith [pow_le_pow_left₀ hh.le hh' 2])
        (sq_nonneg h)
      _ = _ := mul_one _
  have hs : 6 / h^2 ≤ 6 / h^4 := by gcongr
  rw [hD]
  calc
    _ ≤ (|D₁₂| + |D₁|) + |D₂| := (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
    _ ≤ _ := by
      have ht := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (energy K xs))
      simp only [div_eq_mul_inv] at h₁ h₂ h₁₂ ht ⊢
      linarith

/-- The base smoothed joint energy costs the potential deficit times the
square root of the energy. -/
theorem joint_tent_base_le {xs : List Point} {z : Point} (hz : IsStep K xs z) {h : ℝ}
    (hh : 0 < h) (hh' : h ≤ 1 / 2) :
    energy (smoothProduct (tent h) (tent h)) xs ≤
      (16 / h^4) * Real.sqrt (energy K xs) * (-pot K xs z) := by
  rw [smoothProduct_energy_eq (tent_continuous h) (tent_continuous h)
    (tent_periodic h) (tent_periodic h) (tent_mean hh hh') (tent_mean hh hh') (tent_even h)
    (tent_even h) xs z]
  exact (le_abs_self _).trans (liftedPotential_pair_abs_le hz
    (smoothDensity_continuous (tent_continuous h) (tent_continuous h) xs) _
    (smoothDensity_tent_abs_le xs hh hh'))

end GreedyDiscrepancy.Torus
