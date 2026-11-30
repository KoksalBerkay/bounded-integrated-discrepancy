import GreedyDiscrepancy.EnergySharpCover
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open MeasureTheory intervalIntegral

noncomputable def decayLog (x : ℝ) : ℝ := -Real.log 2 - Real.log x

lemma decayLog_eq {x : ℝ} (hx : 0 < x) : decayLog x = Real.log (1 / (2 * x)) := by
  unfold decayLog
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_mul (by norm_num) hx.ne']
  ring

private noncomputable def loglin (a b c x : ℝ) := a * decayLog x + b * x + c

private noncomputable def primitive (a b c x : ℝ) :=
  a * (x * (decayLog x + 1)) + b * (x ^ 2 / 2) + c * x

private noncomputable def sqPrimitive (a b c x : ℝ) :=
  a ^ 2 * (x * (decayLog x ^ 2 + 2 * decayLog x + 2)) + a * b * (x ^ 2 * (decayLog x + 1 / 2)) +
    2 * a * c * (x * (decayLog x + 1)) + b ^ 2 / 3 * x ^ 3 + b * c * x ^ 2 + c ^ 2 * x

private lemma hasDerivAt_L {x : ℝ} (hx : 0 < x) : HasDerivAt decayLog (-x⁻¹) x := by
  convert (hasDerivAt_const x (-Real.log 2)).sub (Real.hasDerivAt_log hx.ne') using 1 <;> try rfl
  simp

private lemma hasDerivAt_primitive (a b c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (primitive a b c) (loglin a b c x) x := by
  have h := hasDerivAt_id x
  have hL := hasDerivAt_L hx
  convert (((h.mul (hL.add_const 1)).const_mul a).add (((h.pow 2).div_const 2).const_mul b)).add
    (h.const_mul c) using 1 <;> try rfl
  simp [loglin]
  field_simp [hx.ne']
  simp

private lemma hasDerivAt_sqPrimitive (a b c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (sqPrimitive a b c) (loglin a b c x ^ 2) x := by
  have h := hasDerivAt_id x
  have hL := hasDerivAt_L hx
  convert ((((((h.mul (((hL.pow 2).add (hL.const_mul 2)).add_const 2)).const_mul (a ^ 2)).add
    (((h.pow 2).mul (hL.add_const (1 / 2))).const_mul (a * b))).add
    ((h.mul (hL.add_const 1)).const_mul (2 * a * c))).add ((h.pow 3).const_mul (b ^ 2 / 3))).add
    ((h.pow 2).const_mul (b * c))).add (h.const_mul (c ^ 2)) using 1 <;> try rfl
  simp [loglin]
  field_simp [hx.ne']
  ring

private lemma continuous_mul_L : Continuous (fun x : ℝ => x * decayLog x) := by
  have h := (continuous_id.mul (continuous_const (y := -Real.log 2))).sub Real.continuous_mul_log
  simpa only [decayLog, mul_sub, Pi.mul_apply, id_eq] using h

private lemma continuous_primitive (a b c : ℝ) : Continuous (primitive a b c) := by
  have h := (((continuous_mul_L.add continuous_id).const_mul a).add
    (((continuous_id.pow 2).div_const 2).const_mul b)).add (continuous_id.const_mul c)
  convert h using 1
  funext x
  simp [primitive, mul_add]

private lemma continuousOn_mul_L_sq : ContinuousOn (fun x : ℝ => x * decayLog x ^ 2) (Set.Ici 0) := by
  have hc : Continuous (fun x : ℝ => (Real.sqrt x * (-Real.log 2) -
      2 * (Real.sqrt x * Real.log (Real.sqrt x))) ^ 2) :=
    (((Real.continuous_sqrt.mul continuous_const).sub
      ((Real.continuous_mul_log.comp Real.continuous_sqrt).const_mul 2))).pow 2
  refine hc.continuousOn.congr ?_
  intro x hx
  dsimp only
  rw [Real.log_sqrt hx, show (Real.sqrt x * (-Real.log 2) -
      2 * (Real.sqrt x * (Real.log x / 2))) ^ 2 = (Real.sqrt x) ^ 2 * decayLog x ^ 2 by unfold decayLog; ring,
    Real.sq_sqrt hx]

private lemma continuousOn_sqPrimitive (a b c : ℝ) :
    ContinuousOn (sqPrimitive a b c) (Set.Ici 0) := by
  have hL : ContinuousOn (fun x : ℝ => x * decayLog x) (Set.Ici 0) := continuous_mul_L.continuousOn
  have hx : ContinuousOn (fun x : ℝ => x) (Set.Ici 0) := continuous_id.continuousOn
  have h₁ : ContinuousOn (fun x : ℝ => x * (decayLog x ^ 2 + 2 * decayLog x + 2)) (Set.Ici 0) := by
    convert (continuousOn_mul_L_sq.add (hL.const_mul 2)).add (hx.const_mul 2) using 1
    funext x
    simp only [Pi.add_apply]
    ring
  have h₂ : ContinuousOn (fun x : ℝ => x ^ 2 * (decayLog x + 1 / 2)) (Set.Ici 0) := by
    convert (hx.mul hL).add ((hx.pow 2).div_const 2) using 1
    funext x
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  have h₃ : ContinuousOn (fun x : ℝ => x * (decayLog x + 1)) (Set.Ici 0) := by
    rw [show (fun x : ℝ => x * (decayLog x + 1)) = (fun x : ℝ => x * decayLog x + x) by funext x; ring]
    exact hL.add hx
  exact (((((h₁.const_mul (a ^ 2)).add (h₂.const_mul (a * b))).add
    (h₃.const_mul (2 * a * c))).add ((hx.pow 3).const_mul (b ^ 2 / 3))).add
    ((hx.pow 2).const_mul (b * c))).add (hx.const_mul (c ^ 2))

private lemma loglin_interval (a b c : ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (loglin a b c) volume u v ∧
      (∫ x in u..v, loglin a b c x) = primitive a b c v - primitive a b c u := by
  have hL : IntervalIntegrable decayLog volume u v :=
    intervalIntegrable_const.sub intervalIntegrable_log'
  have hi : IntervalIntegrable (loglin a b c) volume u v :=
    ((hL.const_mul a).add ((continuous_id.intervalIntegrable u v).const_mul b)).add intervalIntegral.intervalIntegrable_const
  refine ⟨hi, integral_eq_sub_of_hasDerivAt_of_le huv (continuous_primitive a b c).continuousOn ?_ hi⟩
  exact fun x hx => hasDerivAt_primitive a b c (hu.trans_lt hx.1)

private lemma sqLoglin_interval (a b c : ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (fun x => loglin a b c x ^ 2) volume u v ∧
      (∫ x in u..v, loglin a b c x ^ 2) = sqPrimitive a b c v - sqPrimitive a b c u := by
  have hcont : ContinuousOn (sqPrimitive a b c) (Set.Icc u v) :=
    (continuousOn_sqPrimitive a b c).mono (fun _ hx => hu.trans hx.1)
  have hd (x : ℝ) (hx : x ∈ Set.Ioo u v) :
      HasDerivAt (sqPrimitive a b c) (loglin a b c x ^ 2) x :=
    hasDerivAt_sqPrimitive a b c (hu.trans_lt hx.1)
  have hi : IntervalIntegrable (fun x => loglin a b c x ^ 2) volume u v := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
    exact integrableOn_deriv_of_nonneg hcont hd (fun _ _ => sq_nonneg _)
  exact ⟨hi, integral_eq_sub_of_hasDerivAt_of_le huv hcont hd hi⟩

/-- The rational cutoff used in the comparison profile. -/
noncomputable def decayCut : ℝ := 479 / 1000

private lemma decayCut_pos : 0 < decayCut := by norm_num [decayCut]
private lemma decayCut_le_half : decayCut ≤ 1 / 2 := by norm_num [decayCut]

/-- The derivative of the comparison profile, using the rational cutoff. -/
noncomputable def decaySlope (x : ℝ) : ℝ :=
  if x ≤ decayCut then loglin 2 1 (-decayCut) x
  else if x ≤ 1 / 2 then loglin 2 (-1) 0 x
  else loglin 0 (-1) (-1) x

private lemma slope_on_left {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ decayCut) :
    Set.EqOn decaySlope (loglin 2 1 (-decayCut)) (Set.uIoo 0 v) := by
  rw [Set.uIoo_of_le hv0]
  intro x hx
  simp only [decaySlope, if_pos (hx.2.le.trans hv)]

private lemma slope_on_middle {v : ℝ} (hv0 : decayCut ≤ v) (hv : v ≤ 1 / 2) :
    Set.EqOn decaySlope (loglin 2 (-1) 0) (Set.uIoo decayCut v) := by
  rw [Set.uIoo_of_le hv0]
  intro x hx
  simp only [decaySlope, if_neg (not_le.mpr hx.1), if_pos (hx.2.le.trans hv)]

private lemma slope_on_right {v : ℝ} (hv : 1 / 2 ≤ v) :
    Set.EqOn decaySlope (loglin 0 (-1) (-1)) (Set.uIoo (1 / 2) v) := by
  rw [Set.uIoo_of_le hv]
  intro x hx
  simp only [decaySlope, if_neg (not_le.mpr (decayCut_le_half.trans_lt hx.1)), if_neg (not_le.mpr hx.1)]

private lemma slope_interval_piece {a b c u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (he : Set.EqOn decaySlope (loglin a b c) (Set.uIoo u v)) :
    IntervalIntegrable decaySlope volume u v ∧
      (∫ x in u..v, decaySlope x) = primitive a b c v - primitive a b c u := by
  have hf := loglin_interval a b c hu huv
  exact ⟨hf.1.congr_uIoo he.symm, (integral_congr_uIoo he).trans hf.2⟩

private lemma slope_sq_interval_piece {a b c u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (he : Set.EqOn decaySlope (loglin a b c) (Set.uIoo u v)) :
    IntervalIntegrable (fun x => decaySlope x ^ 2) volume u v ∧
      (∫ x in u..v, decaySlope x ^ 2) = sqPrimitive a b c v - sqPrimitive a b c u := by
  have hf := sqLoglin_interval a b c hu huv
  have he' : Set.EqOn (fun x => decaySlope x ^ 2) (fun x => loglin a b c x ^ 2) (Set.uIoo u v) :=
    fun x hx => congrArg (fun y : ℝ => y ^ 2) (he hx)
  exact ⟨hf.1.congr_uIoo he'.symm, (integral_congr_uIoo he').trans hf.2⟩

private lemma slope_left :
    IntervalIntegrable decaySlope volume 0 decayCut ∧
      (∫ x in (0 : ℝ)..decayCut, decaySlope x) = primitive 2 1 (-decayCut) decayCut := by
  have h := slope_interval_piece le_rfl decayCut_pos.le (slope_on_left decayCut_pos.le le_rfl)
  have h0 : primitive 2 1 (-decayCut) 0 = 0 := by simp [primitive]
  simpa only [h0, sub_zero] using h

private lemma slope_middle :
    IntervalIntegrable decaySlope volume decayCut (1 / 2) ∧
      (∫ x in decayCut..(1 / 2 : ℝ), decaySlope x) =
        primitive 2 (-1) 0 (1 / 2) - primitive 2 (-1) 0 decayCut :=
  slope_interval_piece decayCut_pos.le decayCut_le_half (slope_on_middle decayCut_le_half le_rfl)

private lemma L_half : decayLog (1 / 2) = 0 := by rw [decayLog_eq (by norm_num)]; norm_num

theorem intervalIntegrable_decaySlope : IntervalIntegrable decaySlope volume 0 1 :=
  (slope_left.1.trans slope_middle.1).trans
    (slope_interval_piece (by norm_num) (by norm_num) (slope_on_right (by norm_num))).1

/-- The integral of the comparison slope gives the mesh partial-sum envelope. -/
theorem integral_decaySlope_from_zero {p : ℝ} (hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    (∫ x in (0 : ℝ)..p, decaySlope x) =
      if p ≤ decayCut then 2 * p * (1 + decayLog p) - decayCut * p + p ^ 2 / 2
      else if p ≤ 1 / 2 then 2 * p * (1 + decayLog p) - p ^ 2 / 2
      else 2 * (1 - p) - (1 - p) ^ 2 / 2 := by
  by_cases hp : p ≤ decayCut
  · rw [if_pos hp, (slope_interval_piece le_rfl hp0 (slope_on_left hp0 hp)).2]
    unfold primitive
    ring
  have hdp : decayCut ≤ p := (le_of_not_ge hp)
  have hjoin : primitive 2 1 (-decayCut) decayCut = primitive 2 (-1) 0 decayCut := by
    unfold primitive
    ring
  by_cases hhalf : p ≤ 1 / 2
  · have hm := slope_interval_piece decayCut_pos.le hdp (slope_on_middle hdp hhalf)
    rw [if_neg hp, if_pos hhalf, ← integral_add_adjacent_intervals slope_left.1 hm.1,
      slope_left.2, hm.2, hjoin]
    unfold primitive
    ring
  have hr := slope_interval_piece (by norm_num) (le_of_not_ge hhalf) (slope_on_right (le_of_not_ge hhalf))
  rw [if_neg hp, if_neg hhalf, ← integral_add_adjacent_intervals (slope_left.1.trans slope_middle.1) hr.1,
    ← integral_add_adjacent_intervals slope_left.1 slope_middle.1, slope_left.2, slope_middle.2,
    hr.2, hjoin]
  unfold primitive
  rw [L_half]
  ring

theorem integral_decaySlope_zero : (∫ x in (0 : ℝ)..1, decaySlope x) = 0 := by
  rw [integral_decaySlope_from_zero (by norm_num) le_rfl]
  norm_num [decayCut]

/-- Exact squared norm of the comparison slope. -/
theorem integral_sq_decaySlope :
    IntervalIntegrable (fun x => decaySlope x ^ 2) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, decaySlope x ^ 2) = 16 / 3 - 2 * decayCut ^ 2 := by
  have h₁ := slope_sq_interval_piece le_rfl decayCut_pos.le (slope_on_left decayCut_pos.le le_rfl)
  have h₂ := slope_sq_interval_piece decayCut_pos.le decayCut_le_half (slope_on_middle decayCut_le_half le_rfl)
  have h₃ := slope_sq_interval_piece (by norm_num) (by norm_num) (slope_on_right (by norm_num : (1 / 2 : ℝ) ≤ 1))
  refine ⟨(h₁.1.trans h₂.1).trans h₃.1, ?_⟩
  rw [← integral_add_adjacent_intervals (h₁.1.trans h₂.1) h₃.1,
    ← integral_add_adjacent_intervals h₁.1 h₂.1, h₁.2, h₂.2, h₃.2]
  unfold sqPrimitive
  rw [L_half]
  ring

end GreedyDiscrepancy.Circle
