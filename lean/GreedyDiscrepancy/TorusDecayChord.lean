import GreedyDiscrepancy.TorusConvolution

set_option warningAsError true

namespace GreedyDiscrepancy.Torus

open Circle MeasureTheory Function

/-- The clipped position relative to the left endpoint of a circular interval. -/
noncomputable def arcPosition (L a x : ℝ) : ℝ := min L (Int.fract (x - a))

/-- The quadratic vanishing at both endpoints, extended by zero around the circle. -/
noncomputable def arcQuadratic (L a x : ℝ) : ℝ :=
  arcPosition L a x * (L - arcPosition L a x)

/-- The Dirichlet Green function on a circular interval, with zero boundary values. -/
noncomputable def arcGreen (L a x y : ℝ) : ℝ :=
  min (arcPosition L a x) (arcPosition L a y) -
    arcPosition L a x * arcPosition L a y / L

lemma arcPosition_mem {L : ℝ} (hL : 0 ≤ L) (a x : ℝ) :
    arcPosition L a x ∈ Set.Icc 0 L :=
  ⟨le_min hL (Int.fract_nonneg _), min_le_left _ _⟩

lemma arcGreen_symm (L a x y : ℝ) : arcGreen L a x y = arcGreen L a y x := by
  simp only [arcGreen, min_comm, mul_comm]

lemma arcGreen_diag {L : ℝ} (hL : 0 < L) (a x : ℝ) :
    arcGreen L a x x = arcQuadratic L a x / L := by
  simp only [arcGreen, arcQuadratic, min_self]
  field_simp

lemma arcGreen_bounds {L : ℝ} (hL : 0 < L) (a x y : ℝ) :
    0 ≤ arcGreen L a x y ∧ arcGreen L a x y ≤ arcQuadratic L a x / L := by
  have hx := arcPosition_mem hL.le a x
  have hy := arcPosition_mem hL.le a y
  set s := arcPosition L a x
  set t := arcPosition L a y
  change 0 ≤ min s t - s * t / L ∧ min s t - s * t / L ≤ s * (L - s) / L
  rcases le_total s t with h | h
  · rw [min_eq_left h, sub_nonneg, div_le_iff₀ hL]
    constructor
    · nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hy.2)]
    · apply (le_div_iff₀ hL).mpr
      rw [sub_mul, div_mul_cancel₀ _ hL.ne']
      nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr h)]
  · rw [min_eq_right h, sub_nonneg, div_le_iff₀ hL]
    constructor
    · nlinarith [mul_nonneg hy.1 (sub_nonneg.mpr hx.2)]
    · apply (le_div_iff₀ hL).mpr
      rw [sub_mul, div_mul_cancel₀ _ hL.ne']
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx.2)]

lemma arcQuadratic_bounds {L : ℝ} (hL : 0 ≤ L) (a x : ℝ) :
    0 ≤ arcQuadratic L a x ∧ arcQuadratic L a x ≤ L^2 / 4 := by
  have h := arcPosition_mem hL a x
  exact ⟨mul_nonneg h.1 (sub_nonneg.mpr h.2), by
    unfold arcQuadratic
    nlinarith [sq_nonneg (arcPosition L a x - L / 2)]⟩

lemma cdist_int_shift (x : ℝ) (k : ℤ) : cdist (x + k) = cdist x := by
  simpa using cdist_periodic.int_mul k x

lemma cdist_le_abs (x : ℝ) : cdist x ≤ |x| := by
  by_cases h : |x| ≤ 1 / 2
  · rw [cdist_eq_abs h]
  · have hf := Int.fract_nonneg x
    have hb : cdist x ≤ 1 / 2 := by
      unfold cdist
      rcases le_total (Int.fract x) (1 / 2) with he | he
      · exact (min_le_left _ _).trans he
      · exact (min_le_right _ _).trans (by linarith)
    exact hb.trans (le_of_not_ge h)

lemma exists_cdist_lift (x : ℝ) : ∃ k : ℤ, |x - k| = cdist x := by
  have hf := Int.fract_add_floor x
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  unfold cdist
  rcases le_total (Int.fract x) (1 - Int.fract x) with h | h
  · refine ⟨⌊x⌋, ?_⟩
    rw [min_eq_left h, abs_of_nonneg (by linarith)]
    linarith
  · refine ⟨⌊x⌋ + 1, ?_⟩
    push_cast
    rw [min_eq_right h, abs_of_nonpos (by linarith)]
    linarith

lemma cdist_add_le (x y : ℝ) : cdist (x + y) ≤ cdist x + cdist y := by
  obtain ⟨k, hk⟩ := exists_cdist_lift x
  obtain ⟨j, hj⟩ := exists_cdist_lift y
  calc
    cdist (x + y) = cdist ((x - k) + (y - j)) := by
      rw [← cdist_int_shift ((x - k) + (y - j)) (k + j)]
      congr 1
      push_cast
      ring
    _ ≤ |(x - k) + (y - j)| := cdist_le_abs _
    _ ≤ cdist x + cdist y := by simpa [hk, hj] using abs_add_le (x - k) (y - j)

/-- Expression for the interval quadratic in terms of the circular distance to its center. -/
lemma arcQuadratic_eq {L : ℝ} (hL : 0 ≤ L) (hL' : L ≤ 1) (a x : ℝ) :
    arcQuadratic L a x = max 0 (L^2 / 4 - cdist (x - (a + L / 2))^2) := by
  set r := Int.fract (x - a)
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hr1 : r < 1 := Int.fract_lt_one _
  have he : x - (a + L / 2) = r - L / 2 + (⌊x - a⌋ : ℝ) := by
    linarith [Int.fract_add_floor (x - a)]
  rw [he, cdist_int_shift]
  change min L r * (L - min L r) = _
  rcases le_total r L with h | h
  · have hd : |r - L / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [min_eq_right h, cdist_eq_abs hd, sq_abs,
      max_eq_right (by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr h)])]
    ring
  · have hfr : Int.fract (r - L / 2) = r - L / 2 :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have hd : L / 2 ≤ cdist (r - L / 2) := by
      unfold cdist
      rw [hfr]
      exact le_min (by linarith) (by linarith)
    rw [min_eq_left h, max_eq_left, sub_self, mul_zero]
    nlinarith [sq_nonneg (cdist (r - L / 2) - L / 2),
      mul_nonneg hL (sub_nonneg.mpr hd)]

/-- The interval quadratic with its midpoint at zero. -/
noncomputable def arcBump (L x : ℝ) : ℝ := max 0 (L^2 / 4 - cdist x^2)

lemma arcBump_continuous (L : ℝ) : Continuous (arcBump L) :=
  continuous_const.max (continuous_const.sub (cdist_continuous.pow 2))

lemma arcBump_periodic (L : ℝ) : Periodic (arcBump L) 1 := by
  intro t
  simp only [arcBump, cdist_periodic t]

lemma arcBump_nonneg (L x : ℝ) : 0 ≤ arcBump L x := le_max_left _ _

lemma arcBump_zero {L : ℝ} (hL : 0 ≤ L) {x : ℝ} (hx : L / 2 ≤ cdist x) :
    arcBump L x = 0 := by
  unfold arcBump
  rw [max_eq_left]
  nlinarith [pow_le_pow_left₀ (show 0 ≤ L / 2 by linarith) hx 2]

lemma arcQuadratic_continuous_comp {X : Type*} [TopologicalSpace X] {a x : X → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hL' : L ≤ 1) (ha : Continuous a) (hx : Continuous x) :
    Continuous fun t => arcQuadratic L (a t) (x t) := by
  simp_rw [arcQuadratic_eq hL hL']
  exact (arcBump_continuous L).comp (hx.sub (ha.add continuous_const))

lemma arcGreen_continuous_comp {X : Type*} [TopologicalSpace X] {a x y : X → ℝ}
    {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1) (ha : Continuous a) (hx : Continuous x)
    (hy : Continuous y) : Continuous fun t => arcGreen L (a t) (x t) (y t) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hzero (x y : X → ℝ) (hx : Continuous x) (hz : Int.fract (x t - a t) = 0) :
      ContinuousAt (fun w => arcGreen L (a w) (x w) (y w)) t := by
    have hp : arcPosition L (a t) (x t) = 0 := by
      simp only [arcPosition, hz, min_eq_right hL.le]
    have hg : arcGreen L (a t) (x t) (y t) = 0 := by
      rw [arcGreen, hp, min_eq_left (arcPosition_mem hL.le _ _).1, zero_mul, zero_div, sub_zero]
    change Filter.Tendsto (fun w => arcGreen L (a w) (x w) (y w)) (nhds t)
      (nhds (arcGreen L (a t) (x t) (y t)))
    rw [hg]
    have hd := (arcQuadratic_continuous_comp hL.le hL' ha hx).continuousAt (x := t)
      |>.div_const L
    have hd0 : arcQuadratic L (a t) (x t) / L = 0 := by
      simp [arcQuadratic, hp]
    change Filter.Tendsto (fun w => arcQuadratic L (a w) (x w) / L) (nhds t)
      (nhds (arcQuadratic L (a t) (x t) / L)) at hd
    rw [hd0] at hd
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun w => (arcGreen_bounds hL (a w) (x w) (y w)).1)
      (fun w => (arcGreen_bounds hL (a w) (x w) (y w)).2)
  by_cases hhx : Int.fract (x t - a t) = 0
  · exact hzero x y hx hhx
  by_cases hhy : Int.fract (y t - a t) = 0
  · have he : (fun w => arcGreen L (a w) (x w) (y w)) =
        (fun w => arcGreen L (a w) (y w) (x w)) := funext fun w => arcGreen_symm L _ _ _
    rw [he]
    exact hzero y x hy hhy
  have hpos (u : X → ℝ) (hu : Continuous u) (hn : Int.fract (u t - a t) ≠ 0) :
      ContinuousAt (fun w => arcPosition L (a w) (u w)) t :=
    continuousAt_const.min ((continuousAt_fract (sub_ne_zero.mp hn)).comp (f := fun w : X => u w - a w) (x := t)
      (hu.sub ha).continuousAt)
  exact ((hpos x hx hhx).min (hpos y hy hhy)).sub
    (((hpos x hx hhx).mul (hpos y hy hhy)).div_const L)

lemma arcBump_mean {L : ℝ} (hL : 0 < L) (hL' : L < 1) :
    mean (arcBump L) = L^3 / 6 := by
  let A := arcQuadratic L 0
  have hA : Continuous A := arcQuadratic_continuous_comp hL.le hL'.le
    continuous_const continuous_id
  have hB : mean A = mean (arcBump L) := by
    have he (t : ℝ) : A t = arcBump L (t - L / 2) := by
      simp only [A, arcQuadratic_eq hL.le hL'.le, zero_add, arcBump]
    rw [show A = (fun t => arcBump L (t - L / 2)) from funext he]
    exact mean_shift (arcBump_periodic L) _
  have hAB : ∫ t in (0 : ℝ)..L, A t = L^3 / 6 := by
    calc
      _ = ∫ t in (0 : ℝ)..L, L * t - t^2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hL.le] at ht
        have hf := Int.fract_eq_self.mpr ⟨ht.1, ht.2.trans_lt hL'⟩
        simp only [A, arcQuadratic, arcPosition, sub_zero, hf, min_eq_right ht.2]
        ring
      _ = _ := by
        have h1 : IntervalIntegrable (fun t : ℝ => L * t) volume 0 L :=
          (continuous_const.mul continuous_id).intervalIntegrable _ _
        have h2 : IntervalIntegrable (fun t : ℝ => t^2) volume 0 L :=
          (continuous_id.pow 2).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
          integral_id, integral_pow]
        ring
  have hAC : ∫ t in L..(1 : ℝ), A t = 0 := by
    rw [← intervalIntegral.integral_zero (a := L) (b := (1 : ℝ))]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hL'.le] at ht
    rcases eq_or_lt_of_le ht.2 with he | he
    · subst t
      simp [A, arcQuadratic, arcPosition, min_eq_right hL.le]
    · have hf := Int.fract_eq_self.mpr ⟨hL.le.trans ht.1, he⟩
      simp [A, arcQuadratic, arcPosition, hf, min_eq_left ht.1]
  rw [← hB, mean, ← intervalIntegral.integral_add_adjacent_intervals
    (hA.intervalIntegrable 0 L) (hA.intervalIntegrable L 1), hAB, hAC, add_zero]

private lemma f_lift (a x y : ℝ) :
    f (x - y) = f (a + Int.fract (x - a) - y) := by
  have he : x - y = a + Int.fract (x - a) - y + (⌊x - a⌋ : ℝ) := by
    linarith [Int.fract_add_floor (x - a)]
  rw [he] at ⊢
  have h := f_periodic.int_mul ⌊x - a⌋ (a + Int.fract (x - a) - y)
  simpa only [zsmul_eq_mul, mul_one] using h

private lemma chord_max_identity {L s q : ℝ} (hL : 0 < L) (hsL : s ≤ L) :
    s / L * max 0 (L - q) - max 0 (s - q) =
      min s (min L q) - s * min L q / L := by
  rcases le_total q L with h | h
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    rcases le_total s q with h' | h'
    · rw [min_eq_left h', max_eq_left (sub_nonpos.mpr h')]
      field_simp
      ring
    · rw [min_eq_right h', max_eq_right (sub_nonneg.mpr h')]
      field_simp
      ring
  · rw [min_eq_left h, min_eq_left hsL, max_eq_left (sub_nonpos.mpr h),
      max_eq_left (sub_nonpos.mpr (hsL.trans h))]
    field_simp
    ring

/-- Exact chord difference for a translated Bernoulli factor on an interval. -/
theorem arc_chord_difference {L : ℝ} (hL : 0 < L) (hL' : L < 1)
    (a x y : ℝ) (hx : Int.fract (x - a) ≤ L) :
    f (x - y) - ((1 - Int.fract (x - a) / L) * f (a - y) +
      Int.fract (x - a) / L * f (a + L - y)) =
      2 * arcGreen L a x y - arcQuadratic L a x := by
  let s := Int.fract (x - a)
  let q := 1 - Int.fract (a - y)
  have hs : 0 ≤ s := Int.fract_nonneg _
  have hi := term_right_eq (a - y) s hs (hx.trans hL'.le)
  have hI := term_right_eq (a - y) L hL.le hL'.le
  rw [show a - y + s = a + s - y by ring] at hi
  rw [show a - y + L = a + L - y by ring] at hI
  have hg : arcGreen L a x y = min s (min L q) - s * min L q / L := by
    unfold arcGreen arcPosition
    rw [min_eq_right hx]
    by_cases he : Int.fract (a - y) = 0
    · have hy : Int.fract (y - a) = 0 := by
        rw [show y - a = -(a - y) by ring, Int.fract_neg_eq_zero]
        exact he
      rw [hy, min_eq_right hL.le, min_eq_right hs]
      dsimp [q, s]
      rw [he, sub_zero, min_eq_left hL'.le, min_eq_left hx]
      field_simp
      ring
    · have hy : Int.fract (y - a) = q := by
        exact (congrArg Int.fract (show y - a = -(a - y) by ring)).trans (Int.fract_neg he)
      rw [hy]
  have hd : arcQuadratic L a x = s * (L - s) := by
    simp only [arcQuadratic, arcPosition, min_eq_right hx, s]
  have hmax := chord_max_identity (q := q) hL hx
  have hshift : s / L * L = s := by field_simp
  rw [f_lift a x y, hg, hd, ← hmax]
  change f (a + s - y) - ((1 - s / L) * f (a - y) + s / L * f (a + L - y)) = _
  rw [show f (a + s - y) = f (a - y) - 2 *
      (s * (1 / 2 - Int.fract (a - y)) - s ^ 2 / 2 + max 0 (s - q)) by
        unfold f
        dsimp [q]
        rw [show s - (1 - Int.fract (a - y)) = Int.fract (a - y) + s - 1 by ring]
        linarith,
    show f (a + L - y) = f (a - y) - 2 *
      (L * (1 / 2 - Int.fract (a - y)) - L ^ 2 / 2 + max 0 (L - q)) by
        unfold f
        dsimp [q]
        rw [show L - (1 - Int.fract (a - y)) = Int.fract (a - y) + L - 1 by ring]
        linarith]
  have hLsq : s / L * L^2 = s * L := by linear_combination (norm := ring) L * hshift
  linear_combination (norm := ring)
    (1 - 2 * Int.fract (a - y)) * hshift - hLsq

/-- Outside the interval, the chord difference vanishes. -/
lemma arc_chord_outside {L : ℝ} (hL : 0 < L) {a x : ℝ} (hx : L ≤ Int.fract (x - a))
    (y : ℝ) :
    2 * arcGreen L a x y - arcQuadratic L a x = 0 := by
  have hy := (arcPosition_mem hL.le a y).2
  unfold arcGreen arcQuadratic
  rw [show arcPosition L a x = L from min_eq_left hx,
    min_eq_right hy, sub_self, mul_zero, sub_zero, mul_div_cancel_left₀ _ hL.ne', sub_self,
    mul_zero]

private lemma pot_f_slice (second : Bool) (xs : List Point) (z : Point) :
    pot K xs z =
      (xs.map fun y =>
        f ((if second then z.2 else z.1) - (if second then y.2 else y.1)) *
          f ((if second then z.1 else z.2) - (if second then y.1 else y.2))).sum -
        xs.length * (1 / 9) := by
  unfold pot
  rw [← sum_map_const, ← sum_map_sub]
  congr 1
  apply List.map_congr_left
  intro y _
  cases second
  · rfl
  · change _ = f (z.2 - y.2) * f (z.1 - y.1) - _
    rw [K]
    change f (z.1 - y.1) * f (z.2 - y.2) - _ = _
    rw [mul_comm]

/-- An axial chord difference has nonpositive potential at an insertion minimizer. -/
theorem step_arc_chord_nonpos {xs : List Point} {z : Point} (hz : IsStep K xs z)
    (second : Bool) {L : ℝ} (hL : 0 < L) (hL' : L < 1) (a : ℝ) :
    (xs.map fun y =>
      (2 * arcGreen L a (if second then z.2 else z.1) (if second then y.2 else y.1) -
        arcQuadratic L a (if second then z.2 else z.1)) *
      f ((if second then z.1 else z.2) - (if second then y.1 else y.2))).sum ≤ 0 := by
  let x := if second then z.2 else z.1
  let v := if second then z.1 else z.2
  let p (t : ℝ) : Point := if second then (v, t) else (t, v)
  have hp (t : ℝ) : (if second then (p t).2 else (p t).1) = t := by cases second <;> rfl
  have hq (t : ℝ) : (if second then (p t).1 else (p t).2) = v := by cases second <;> rfl
  set s := Int.fract (x - a)
  change (xs.map fun y =>
    (2 * arcGreen L a x (if second then y.2 else y.1) - arcQuadratic L a x) *
      f (v - (if second then y.1 else y.2))).sum ≤ 0
  by_cases hs : s ≤ L
  · have hmul (A B C D : ℝ) :
        (A - ((1 - s / L) * B + s / L * C)) * D =
          A * D - ((1 - s / L) * (B * D) + s / L * (C * D)) := by ring
    dsimp only [s] at hmul
    simp_rw [← arc_chord_difference hL hL' a x _ hs, hmul,
      sum_map_sub, sum_map_add, sum_map_mul_left]
    have hleft := hz (p a)
    have hright := hz (p (a + L))
    rw [pot_f_slice second xs z, pot_f_slice second xs (p a), hp, hq] at hleft
    rw [pot_f_slice second xs z, pot_f_slice second xs (p (a + L)), hp, hq] at hright
    have ht : 0 ≤ s / L := div_nonneg (Int.fract_nonneg _) hL.le
    have ht' : 0 ≤ 1 - s / L := by
      apply sub_nonneg.mpr
      exact (div_le_iff₀ hL).mpr (by simpa using hs)
    dsimp only [x, v, s] at ht ht' ⊢
    nlinarith [mul_nonneg ht' (sub_nonneg.mpr hleft), mul_nonneg ht (sub_nonneg.mpr hright)]
  · simp [arc_chord_outside hL (le_of_not_ge hs)]

end GreedyDiscrepancy.Torus
