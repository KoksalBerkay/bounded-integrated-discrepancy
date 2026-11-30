import GreedyDiscrepancy.ConstQ1bMatchedContact
import GreedyDiscrepancy.ConstQ1bFLongCert
import GreedyDiscrepancy.ConstQ1bBandPhase
import GreedyDiscrepancy.ConstQ1bSharpReduction
import GreedyDiscrepancy.ConstQ1bReverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GreedyDiscrepancy.Circle

open Finset Fourier MeasureTheory Real

noncomputable def q1bPhysicalTent (xs : List ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  (N : ℝ) * (Qp xs (t + 1 / N) + Qp xs (t - 1 / N) - 2 * Qp xs t)

private noncomputable def bandFactor (s : ℝ) (k : ℕ) : ℝ :=
  2 * s * sinc (π * ((k : ℝ) + 1) * s) ^ 2

private lemma bandFactor_eq (k : ℕ) {N : ℕ} (hN : 0 < N) :
      -(N : ℝ) * (2 * cB2 k) * (2 * cos (om k * (1 / N)) - 2) / 2 =
        bandFactor (1 / N) k := by
    let X := π * ((k : ℝ) + 1)
    have hX : 0 < X := by dsimp [X]; positivity
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    have hm : om k * (1 / N) = 2 * (X * (1 / N)) := by unfold om X; ring
    rw [hm, two_cos_sub_two, bandFactor, ← show X = π * ((k : ℝ) + 1) from rfl,
      sinc_of_ne_zero (mul_pos hX (one_div_pos.mpr hn)).ne']
    unfold cB2 X
    field_simp [hX.ne', Real.pi_ne_zero]
    ring

private lemma q1b_tent_eq_tser (xs : List ℝ) {N : ℕ} (hN : 0 < N) (t : ℝ) :
    q1bPhysicalTent xs N t =
      tser (fun k => bandFactor (1 / N) k * CS k xs)
        (fun k => bandFactor (1 / N) k * SN k xs) t := by
  have hg : B2 = kser cB2 := funext (fun u => (kser_B2 u).symm)
  calc
    q1bPhysicalTent xs N t = -(1 / 2 : ℝ) *
       ((N : ℝ) * (pot (kser cB2) xs (t + 1 / N) + pot (kser cB2) xs (t - 1 / N) -
            2 * pot (kser cB2) xs t)) := by rw [← hg]; unfold q1bPhysicalTent Qp; ring
    _ = _ := by
      rw [D2_pot_kser summable_cB2]
      unfold tser
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      dsimp only
      rw [← bandFactor_eq k hN]
      ring

private lemma bandFactor_summable {N : ℕ} (hN : 0 < N) :
    Summable fun k => |bandFactor (1 / (N : ℝ)) k| := by
  let f (k : ℕ) := -(N : ℝ) * (2 * cB2 k) / 2
  have hf : Summable fun k => |f k| := by
    have he (k : ℕ) : |f k| = |(N : ℝ)| * |cB2 k| := by
      dsimp [f]
      rw [show -(N : ℝ) * (2 * cB2 k) / 2 = -(N : ℝ) * cB2 k by ring, abs_mul, abs_neg]
    simp_rw [he]
    exact summable_cB2.mul_left _
  have hw (k : ℕ) : |2 * cos (om k * (1 / (N : ℝ))) - 2| ≤ (4 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [neg_one_le_cos (om k * (1 / (N : ℝ))),
      cos_le_one (om k * (1 / (N : ℝ)))]
  refine (summable_mul_bdd hf hw).congr (fun k => congrArg abs ?_)
  dsimp [f]
  rw [← bandFactor_eq k hN]
  ring

private lemma tser_sq_integral {A B : ℕ → ℝ} (hA : Summable fun k => |A k|)
    (hB : Summable fun k => |B k|) :
    (∫ t in (0 : ℝ)..1, tser A B t ^ 2) = ∑' k, (A k ^ 2 + B k ^ 2) / 2 := by
  let F := tser A B
  let C := ∑' k, (|A k| + |B k|)
  have hF : Continuous F := tser_continuous hA hB
  have hbound (t : ℝ) : |F t| ≤ C := by
    unfold F tser
    have hnorm := norm_tsum_le_tsum_norm (f:=fun k => A k * cos (om k * t) + B k * sin (om k * t))
      (by simpa only [Real.norm_eq_abs] using (summable_term hA hB t).abs)
    rw [Real.norm_eq_abs] at hnorm
    simp only [Real.norm_eq_abs] at hnorm
    exact hnorm.trans
      (Summable.tsum_le_tsum (fun k => abs_term_le A B k t) ((summable_term hA hB t).abs) (hA.add hB))
  have he (t : ℝ) : F t ^ 2 =
      ∑' k, (A k * cos (om k * t) + B k * sin (om k * t)) * F t := by
    rw [tsum_mul_right, pow_two]
    rfl
  change (∫ t in (0 : ℝ)..1, F t ^ 2) = _
  simp_rw [he]
  rw [integral_tsum_bound (u:=fun k t => (A k * cos (om k * t) + B k * sin (om k * t)) * F t) (M:=fun k => (|A k| + |B k|) * C)
    (fun k => (cont_term A B k).mul hF) (fun k t => by
      rw [abs_mul]
      exact mul_le_mul (abs_term_le A B k t) (hbound t) (abs_nonneg _) (by positivity))
    ((hA.add hB).mul_right C)]
  apply tsum_congr
  intro k
  have hex (t : ℝ) :
      (A k * cos (om k * t) + B k * sin (om k * t)) * F t =
      A k * (F t * cos (om k * t)) + B k * (F t * sin (om k * t)) := by ring
  simp_rw [hex]
  rw [intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show F = tser A B from rfl, tser_coef_cos hA hB, tser_coef_sin hA hB]
  · ring
  · exact (show Continuous (fun t => A k * (F t * cos (om k * t))) by fun_prop).intervalIntegrable _ _
  · exact (show Continuous (fun t => B k * (F t * sin (om k * t))) by fun_prop).intervalIntegrable _ _

theorem q1b_hScale_eq_physical_tent (xs : List ℝ) {N : ℕ} (hN : 0 < N) :
    hScale (1 / (N : ℝ)) xs = (∫ t in (0 : ℝ)..1, q1bPhysicalTent xs N t ^ 2) / 2 := by
  have hS := bandFactor_summable hN
  have hA := summable_mul_bdd hS (fun k => abs_CS_le k xs)
  have hB := summable_mul_bdd hS (fun k => abs_SN_le k xs)
  simp_rw [q1b_tent_eq_tser xs hN]
  rw [tser_sq_integral hA hB, ← tsum_div_const]
  unfold hScale
  apply tsum_congr
  intro k
  unfold tentW bandFactor
  ring

/-- Right box difference quotient. -/
noncomputable def q1bBoxSlope (P : ℝ → ℝ) (h x : ℝ) : ℝ :=
  (P (x+h)-P x)/h

noncomputable def q1bBoxEnergy (P : ℝ → ℝ) (h : ℝ) : ℝ :=
  (∫ t in (0:ℝ)..1, q1bBoxSlope P h t ^ 2)/2

private lemma q1b_integral_period_one_shift {f : ℝ → ℝ} (hf : Function.Periodic f 1)
    (c : ℝ) : (∫ t in (0:ℝ)..1, f (t+c)) = ∫ t in (0:ℝ)..1, f t := by
  rw [intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm 1 c] using hf.intervalIntegral_add_eq c 0

/-- The variance lost by doubling the box equals the squared centered
difference, evaluated at the original width. -/
theorem q1b_physical_box_band (P : ℝ → ℝ) (hP : Continuous P)
    (hp : Function.Periodic P 1) {h : ℝ} (hh : h ≠ 0) :
    q1bBoxEnergy P h-q1bBoxEnergy P (2*h) =
      (∫ t in (0:ℝ)..1, ((2*P t-P (t+h)-P (t-h))/(2*h))^2)/2 := by
  let f := q1bBoxSlope P h
  let g := fun t => f (t+h)
  let q := fun t => (f t-g t)/2
  have hf : Continuous f := by
    change Continuous (fun t : ℝ => (P (t+h)-P t)/h)
    fun_prop
  have hg : Continuous g := hf.comp (continuous_id.add continuous_const)
  have hfper : Function.Periodic f 1 := by
    intro x
    change (P (x+1+h)-P (x+1))/h = (P (x+h)-P x)/h
    rw [show x+1+h=x+h+1 by ring, hp (x+h), hp x]
  have hg₂ : (∫ t in (0:ℝ)..1, g t^2) = ∫ t in (0:ℝ)..1, f t^2 :=
    q1b_integral_period_one_shift (f := fun t => f t^2) (fun t =>
      congrArg (fun u : ℝ => u^2) (hfper t)) h
  have hd (t : ℝ) : q1bBoxSlope P (2*h) t = (f t+g t)/2 := by
    dsimp [f, g, q1bBoxSlope]
    rw [show t+h+h=t+2*h by ring]
    field_simp
    ring
  have hq (t : ℝ) : q (t-h) = (2*P t-P (t+h)-P (t-h))/(2*h) := by
    dsimp [q, f, g, q1bBoxSlope]
    rw [show t-h+h=t by ring]
    field_simp
    ring
  have hqper : Function.Periodic (fun t => q t^2) 1 := by
    intro t
    have he : g (t+1) = g t := by dsimp [g]; rw [show t+1+h=t+h+1 by ring, hfper]
    change ((f (t+1)-g (t+1))/2)^2 = ((f t-g t)/2)^2
    rw [hfper t, he]
  have hq₂ : (∫ t in (0:ℝ)..1, ((2*P t-P (t+h)-P (t-h))/(2*h))^2) =
      ∫ t in (0:ℝ)..1, q t^2 := by
    simp_rw [← hq, sub_eq_add_neg]
    exact q1b_integral_period_one_shift hqper (-h)
  have hin : (∫ t in (0:ℝ)..1, ((f t+g t)/2)^2) +
      (∫ t in (0:ℝ)..1, q t^2) =
      ((∫ t in (0:ℝ)..1, f t^2)+(∫ t in (0:ℝ)..1, g t^2))/2 := by
    have ha : Continuous (fun t => ((f t+g t)/2)^2) := by fun_prop
    have hb : Continuous (fun t => q t^2) := by dsimp [q]; fun_prop
    rw [← intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
      ← intervalIntegral.integral_add ((hf.pow 2).intervalIntegrable _ _)
        ((hg.pow 2).intervalIntegrable _ _), ← intervalIntegral.integral_div]
    congr 1
    funext t
    dsimp [q]
    ring
  unfold q1bBoxEnergy
  simp_rw [hd]
  rw [hq₂]
  change (∫ t in (0:ℝ)..1, f t^2)/2 - _ = _
  linarith only [hin,hg₂]

/-- In a Bernoulli prefix the continuous box increment is the Fourier
band used by the sharp reduction. -/
theorem q1b_hScale_eq_physical_box (xs : List ℝ) {N : ℕ} (hN : 0 < N) :
    hScale (1/(N:ℝ)) xs =
      q1bBoxEnergy (pot B2 xs) (1/(N:ℝ)) - q1bBoxEnergy (pot B2 xs) (2*(1/(N:ℝ))) := by
  rw [q1b_hScale_eq_physical_tent _ hN,
    q1b_physical_box_band _ (pot_continuous B2_continuous _) (pot_periodic B2_add_one xs)
      (by positivity : (1:ℝ)/N ≠ 0)]
  congr 2
  funext t
  unfold q1bPhysicalTent Qp
  have hn : (N:ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The sum of the first dyadic bands is the physical box energy at the
last width, including the empty sum at width one. -/
theorem q1b_physical_box_prefix (xs : List ℝ) (N : ℕ) :
    q1bBoxEnergy (pot B2 xs) (1/2^N) = ∑ j ∈ range N, hScale (dyScale j) xs := by
  induction N with
  | zero =>
    simp only [pow_zero, div_one, range_zero, sum_empty]
    simp [q1bBoxEnergy, q1bBoxSlope, pot_periodic B2_add_one]
  | succ N ih =>
    rw [sum_range_succ, ← ih]
    have hn : 0 < (2:ℕ)^(N+1) := by positivity
    have h := q1b_hScale_eq_physical_box xs hn
    push_cast at h
    rw [show (2:ℝ)*(1/(2:ℝ)^(N+1))=1/(2:ℝ)^N by rw [pow_succ]; field_simp] at h
    rw [show hScale (dyScale N) xs = hScale (1/(2:ℝ)^(N+1)) xs from rfl, h]
    ring

lemma q1b_box_slope_continuous {P : ℝ → ℝ} (hP : Continuous P) (h : ℝ) :
    Continuous (q1bBoxSlope P h) := by
  change Continuous (fun x : ℝ => (P (x+h)-P x)/h)
  fun_prop

lemma q1b_box_energy_nonneg (P : ℝ → ℝ) (h : ℝ) : 0 ≤ q1bBoxEnergy P h := by
  unfold q1bBoxEnergy
  exact div_nonneg (intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _))
    (by norm_num)

/-- Triangle inequality for the continuous box seminorm. -/
theorem q1b_box_sqrt_add {P Q : ℝ → ℝ} (hP : Continuous P) (hQ : Continuous Q) (h : ℝ) :
    Real.sqrt (q1bBoxEnergy (P+Q) h) ≤
      Real.sqrt (q1bBoxEnergy P h)+Real.sqrt (q1bBoxEnergy Q h) := by
  apply q1b_sqrt_le_of_weighted (q1b_box_energy_nonneg _ _) (q1b_box_energy_nonneg _ _)
  intro c hc
  let f := q1bBoxSlope P h
  let g := q1bBoxSlope Q h
  have hf : Continuous f := q1b_box_slope_continuous hP h
  have hg : Continuous g := q1b_box_slope_continuous hQ h
  have hpt (t : ℝ) : q1bBoxSlope (P+Q) h t^2 ≤ (1+c)*f t^2+(1+1/c)*g t^2 := by
    have he : q1bBoxSlope (P+Q) h t = f t+g t := by
      simp only [q1bBoxSlope,f,g,Pi.add_apply]
      ring
    rw [he]
    have hsq := div_nonneg (sq_nonneg (c*f t-g t)) hc.le
    have heq : (1+c)*f t^2+(1+1/c)*g t^2-(f t+g t)^2 = (c*f t-g t)^2/c := by
      field_simp
      ring
    linarith only [heq,hsq]
  have hF := (hf.pow 2).const_mul (1+c)
  have hG := (hg.pow 2).const_mul (1+1/c)
  have hh := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1) zero_le_one
    (((q1b_box_slope_continuous (hP.add hQ) h).pow 2).intervalIntegrable _ _)
    ((hF.add hG).intervalIntegrable _ _) (fun t _ => hpt t)
  simp only [Pi.add_apply] at hh
  rw [intervalIntegral.integral_add (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hh
  unfold q1bBoxEnergy
  change _ ≤ (1+c)*((∫ t in (0:ℝ)..1, f t^2)/2)+(1+1/c)*((∫ t in (0:ℝ)..1, g t^2)/2)
  linarith only [hh]

/-- An increment bound gives an energy bound, with the width canceled. -/
theorem q1b_box_energy_le_of_increment {P : ℝ → ℝ} (hP : Continuous P) {h C : ℝ}
    (hh : 0 < h) (hC : 0 ≤ C) (hinc : ∀ t, |P (t+h)-P t| ≤ C*h) :
    q1bBoxEnergy P h ≤ C^2/2 := by
  have hpt (t : ℝ) : q1bBoxSlope P h t^2 ≤ C^2 := by
    have habs : |q1bBoxSlope P h t| ≤ C := by
      unfold q1bBoxSlope
      rw [abs_div,abs_of_pos hh,div_le_iff₀ hh]
      exact hinc t
    rwa [← sq_abs, sq_le_sq₀ (abs_nonneg _) hC]
  have hi := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1) zero_le_one
    (((q1b_box_slope_continuous hP h).pow 2).intervalIntegrable _ _) intervalIntegrable_const
    (fun t _ => hpt t)
  rw [intervalIntegral.integral_const] at hi
  simp only [sub_zero, one_smul] at hi
  exact div_le_div_of_nonneg_right hi (by norm_num)

/-- The old background can be compared with a Lipschitz interpolant
using only its sup-norm error and the slopes of the interpolant. -/
theorem q1b_box_energy_approx_lipschitz {P S : ℝ → ℝ} (hP : Continuous P)
    {h A e : ℝ} (hh : 0 < h) (hA : 0 ≤ A) (he : 0 ≤ e)
    (hlip : ∀ t, |S (t+h)-S t| ≤ A*h) (hclose : ∀ t, |P t-S t| ≤ e) :
    q1bBoxEnergy P h ≤ (A+2*e/h)^2/2 := by
  apply q1b_box_energy_le_of_increment hP hh (by positivity)
  intro t
  rw [show P (t+h)-P t = (P (t+h)-S (t+h))+(S (t+h)-S t)-(P t-S t) by ring]
  calc
    _ ≤ |(P (t+h)-S (t+h))+(S (t+h)-S t)|+|P t-S t| := abs_sub _ _
    _ ≤ (|P (t+h)-S (t+h)|+|S (t+h)-S t|)+|P t-S t| :=
      add_le_add_left (abs_add_le _ _) _
    _ ≤ (e+A*h)+e := add_le_add (add_le_add (hclose _) (hlip t)) (hclose _)
    _ = _ := by field_simp; ring

/-- A field with a uniformly bounded discrepancy slope has bounded box energy,
even if its two constituent lists have large separate energies. -/
theorem q1b_box_energy_of_Kp_difference (A B : List ℝ) {h C : ℝ} (hh : 0 < h)
    (hC : 0 ≤ C) (hK : ∀ t, |Kp A t-Kp B t| ≤ C) :
    q1bBoxEnergy (fun t => pot B2 A t-pot B2 B t) h ≤ 2*C^2 := by
  have hP := (pot_continuous B2_continuous A).sub (pot_continuous B2_continuous B)
  suffices hs : q1bBoxEnergy (fun t => pot B2 A t-pot B2 B t) h ≤ (2*C)^2/2 by
    exact hs.trans_eq (by ring)
  apply q1b_box_energy_le_of_increment hP hh (by positivity)
  intro t
  have hai := ii_of_bound (Kp_meas A) _ (abs_Kp_le A) t (t+h)
  have hbi := ii_of_bound (Kp_meas B) _ (abs_Kp_le B) t (t+h)
  have hs : (∫ x in t..t+h, Kp A x-Kp B x) = Qp A (t+h)-Qp A t-(Qp B (t+h)-Qp B t) := by
    rw [intervalIntegral.integral_sub hai hbi,integral_Kp_eq_Qp_sub,integral_Kp_eq_Qp_sub]
  have hut := intervalIntegral.integral_mono_on (by linarith : t ≤ t+h)
    (hai.sub hbi) intervalIntegrable_const (fun x _ => (abs_le.mp (hK x)).2)
  have hlt := intervalIntegral.integral_mono_on (by linarith : t ≤ t+h)
    intervalIntegrable_const (hai.sub hbi) (fun x _ => (abs_le.mp (hK x)).1)
  rw [hs,intervalIntegral.integral_const] at hut hlt
  simp only [add_sub_cancel_left,smul_eq_mul,Qp] at hut hlt
  simp only [abs_le]
  constructor <;> linarith only [hut,hlt]

section CyclicGapBounds

open Cover

-- Reuse the cyclic partition proof from EnergySharpCover.lean here because its
-- gap bound is private and the translated stop-loss needs every prefix length.
private noncomputable def cyclicLeft (Q : ℝ → ℝ) (N : ℕ) (x : ℕ) : ℝ :=
  sl Q (((x : ℝ) - 1) / N) ((x : ℝ) / N)

private lemma tx_eq_cyclicLeft (Q : ℝ → ℝ) (N x : ℕ) :
    tx Q N x = cyclicLeft Q N (x + 1) - cyclicLeft Q N x := by
  simp [tx, cyclicLeft]

private lemma cyclicLeft_add_period {Q : ℝ → ℝ} {N : ℕ}
    (hper : ∀ u, Q (u + 1) = Q u) (hN : 0 < N) (x : ℕ) :
    cyclicLeft Q N (x + N) = cyclicLeft Q N x := by
  have hN₀ : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hshift (a : ℝ) : (a + N) / N = a / N + 1 := by rw [add_div, div_self hN₀]
  simp only [cyclicLeft, Nat.cast_add]
  rw [show (x : ℝ) + N - 1 = ((x : ℝ) - 1) + N by ring, hshift, hshift]
  unfold sl
  rw [hper, hper, add_sub_add_right_eq_sub]

/-- Sum the cell-slope bounds over the cyclic gaps of a subset. -/
private lemma sum_neg_tx_le_gaps {Q : ℝ → ℝ} {B : ℝ} {N : ℕ}
    (hper : ∀ u, Q (u + 1) = Q u) (hQ : LogChordBound Q (1 / (N : ℝ)) B)
    (hB : 0 ≤ B) (hN : 2 ≤ N) (S : Finset ℕ) (hS : S ⊆ range N) (hk : 0 < S.card) :
    ∃ M : ℕ → ℕ, (∀ i ∈ range S.card, 0 < M i) ∧ (∑ i ∈ range S.card, M i) = N ∧
      (∑ x ∈ S, -tx Q N x) ≤ ∑ i ∈ range S.card, B * (1 + Real.log ((M i : ℝ) / 2)) := by
  let k := S.card
  -- `orderEmbOfFin` indexes `S.sort` (see `Finset.orderEmbOfFin_apply`).
  let e := S.orderEmbOfFin (rfl : S.card = k)
  let a := e ⟨0, hk⟩
  let s (i : ℕ) := if hi : i < k then e ⟨i, hi⟩ else a + N
  have hs₀ : s 0 = a := dif_pos hk
  have hsk : s k = a + N := dif_neg (Nat.lt_irrefl k)
  have hmem (i : Fin k) : e i ∈ S := Finset.orderEmbOfFin_mem _ _ _
  have hgrid (i : Fin k) : e i < N := Finset.mem_range.mp (hS (hmem i))
  have hstep (i : ℕ) (hi : i < k) : s i < s (i + 1) ∧ s (i + 1) ≤ s i + N := by
    dsimp only [s]
    by_cases hj : i + 1 < k
    · rw [dif_pos hi, dif_pos hj]
      exact ⟨e.strictMono (show (⟨i, hi⟩ : Fin k) < ⟨i + 1, hj⟩ from Nat.lt_succ_self i),
        by have := hgrid ⟨i + 1, hj⟩; omega⟩
    · rw [dif_pos hi, dif_neg hj]
      have ha : a ≤ e ⟨i, hi⟩ := e.monotone (Nat.zero_le i)
      have hiN := hgrid ⟨i, hi⟩
      omega
  let M (i : ℕ) := s (i + 1) - s i
  have hgap (i : ℕ) (hi : i < k) : 0 < M i ∧ M i ≤ N ∧ s i + M i = s (i + 1) := by
    have := hstep i hi
    dsimp [M]
    omega
  have hsum : ∑ i ∈ Finset.range k, M i = N := by
    have hcast : ∑ i ∈ Finset.range k, (M i : ℤ) = N := calc
      _ = ∑ i ∈ Finset.range k, ((s (i + 1) : ℤ) - s i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Int.ofNat_sub (Nat.le_of_lt (hstep i (Finset.mem_range.mp hi)).1)
      _ = N := by rw [Finset.sum_range_sub (fun i => (s i : ℤ)), hs₀, hsk, Nat.cast_add]; ring
    exact_mod_cast hcast
  have hindex (f : ℕ → ℝ) : ∑ i ∈ Finset.range k, f (s i) = ∑ x ∈ S, f x := by
    refine Finset.sum_bij (fun i hi => e ⟨i, Finset.mem_range.mp hi⟩) (fun i hi => hmem _) ?_ ?_ ?_
    · intro i hi j hj hij
      exact congrArg Fin.val (e.injective hij)
    · intro x hx
      let j := (S.orderIsoOfFin (rfl : S.card = k)).symm ⟨x, hx⟩
      exact ⟨j, Finset.mem_range.mpr j.isLt,
        congrArg Subtype.val ((S.orderIsoOfFin (rfl : S.card = k)).apply_symm_apply ⟨x, hx⟩)⟩
    · intro i hi
      dsimp only [s]
      rw [dif_pos (Finset.mem_range.mp hi)]
  have hcycle : ∑ i ∈ Finset.range k, (cyclicLeft Q N (s (i + 1)) - cyclicLeft Q N (s i + 1)) =
      ∑ x ∈ S, -tx Q N x := by
    have hshift : ∑ i ∈ Finset.range k, (cyclicLeft Q N (s (i + 1)) - cyclicLeft Q N (s i)) = 0 := by
      rw [Finset.sum_range_sub (fun i => cyclicLeft Q N (s i)), hs₀, hsk,
        cyclicLeft_add_period hper (by omega), sub_self]
    have hdiff := hindex (fun x => -tx Q N x)
    simp only [tx_eq_cyclicLeft, neg_sub, Finset.sum_sub_distrib] at hdiff ⊢
    rw [Finset.sum_sub_distrib] at hshift
    linarith
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hchain (i : ℕ) (hi : i ∈ Finset.range k) :
      cyclicLeft Q N (s (i + 1)) - cyclicLeft Q N (s i + 1) ≤
        B * (1 + Real.log ((M i : ℝ) / 2)) := by
    obtain ⟨hm, hmN, heq⟩ := hgap i (Finset.mem_range.mp hi)
    have hmN' : (M i : ℝ) ≤ N := by exact_mod_cast hmN
    have heq' : (s i : ℝ) + M i = s (i + 1) := by exact_mod_cast heq
    have hlen : (M i : ℝ) * (1 / N) ≤ 1 := by
      rw [mul_one_div]
      exact (div_le_iff₀ hN₀).2 (by simpa using hmN')
    have hc := chain_log hQ (by positivity) hB (M i) hm ((s i : ℝ) / N) hlen
    simp only [mul_one_div, ← add_div, heq', show (s i : ℝ) + (M i - 1) = (s (i + 1) : ℝ) - 1 by
      linarith] at hc
    simpa only [cyclicLeft, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, mul_right_comm] using hc
  refine ⟨M, fun i hi => (hgap i (Finset.mem_range.mp hi)).1, hsum, ?_⟩
  calc
    _ = ∑ i ∈ Finset.range k, (cyclicLeft Q N (s (i + 1)) - cyclicLeft Q N (s i + 1)) := hcycle.symm
    _ ≤ ∑ i ∈ Finset.range k, B * (1 + Real.log ((M i : ℝ) / 2)) := Finset.sum_le_sum hchain

end CyclicGapBounds

open Cover in
/-- A normalized finite stop-loss estimate valid on every translated mesh.
This uses the logarithmic chord bound without a restriction on prefix length. -/
theorem q1b_mesh_stop_loss {Q : ℝ → ℝ} {B : ℝ} {N : ℕ}
    (hper : ∀ u, Q (u+1) = Q u) (hQ : LogChordBound Q (1/(N:ℝ)) B)
    (hB : 0 < B) (hN : 2 ≤ N) (t : ℝ) :
    ∑ i ∈ range N, max (-tx Q N i/B-t) 0 ≤ N*(Real.exp (-t)/2) := by
  let z (i : ℕ) := -tx Q N i/B
  change (∑ i ∈ range N, max (z i-t) 0) ≤ _
  let S := (range N).filter (fun i => t < z i)
  have hsum : (∑ i ∈ range N, max (z i - t) 0) = ∑ i ∈ S, (z i - t) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : t < z i
    · simp [hi, max_eq_left (sub_nonneg.mpr hi.le)]
    · simp [hi, max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))]
  rw [hsum]
  by_cases hk : 0 < S.card
  · obtain ⟨M, hM, hsumM, hgap⟩ := sum_neg_tx_le_gaps hper hQ hB.le hN S
      (filter_subset _ _) hk
    have hm (i : ℕ) (hi : i ∈ range S.card) :
        1 + Real.log ((M i : ℝ) / 2) - t ≤ (M i : ℝ) * (Real.exp (-t) / 2) := by
      have hm' : (0 : ℝ) < (M i : ℝ) / 2 := by
        have : (0 : ℝ) < M i := by exact_mod_cast hM i hi
        positivity
      have he := Real.exp_pos t
      have hl := Real.log_le_sub_one_of_pos (div_pos hm' he)
      rw [Real.log_div hm'.ne' he.ne', Real.log_exp, show (M i : ℝ) / 2 / Real.exp t =
        (M i : ℝ) / 2 * Real.exp (-t) by rw [Real.exp_neg, div_eq_mul_inv (a := (M i : ℝ) / 2)]] at hl
      linarith only [hl, show (M i : ℝ) / 2 * Real.exp (-t) = M i * (Real.exp (-t) / 2) by ring]
    calc
      _ ≤ ∑ i ∈ range S.card, (1 + Real.log ((M i : ℝ) / 2) - t) := by
        rw [sum_sub_distrib, sum_sub_distrib]
        simp only [sum_const, card_range]
        apply sub_le_sub_right
        simp only [z, ← sum_div]
        apply (div_le_iff₀ hB).mpr
        rw [mul_comm, mul_sum]
        exact hgap
      _ ≤ ∑ i ∈ range S.card, (M i : ℝ) * (Real.exp (-t) / 2) :=
        sum_le_sum fun i hi => hm i hi
      _ = _ := by
        rw [← sum_mul]
        congr 1
        exact_mod_cast hsumM
  · rw [card_eq_zero.mp (by omega : S.card = 0), sum_empty]
    positivity

/-- Tiling a full period by translates of an origin interval. -/
theorem q1b_translated_grid_integral {g : ℝ → ℝ} (hgc : Continuous g) {N : ℕ}
    (hN : 0 < N) :
    (∫ x in (0:ℝ)..1, g x) =
      ∫ τ in (0:ℝ)..1/N, ∑ i ∈ range N, g (τ+(i:ℝ)/N) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := g) (a := fun i : ℕ => (i:ℝ)/N) (n := N) (fun k _ => hgc.intervalIntegrable _ _)
  simp only [Nat.cast_zero, zero_div, div_self hN0.ne'] at hsplit
  rw [← hsplit]
  have hshift : ∀ i ∈ range N,
      ∫ x in (i:ℝ)/N..((i+1:ℕ):ℝ)/N, g x =
        ∫ τ in (0:ℝ)..1/N, g (τ+(i:ℝ)/N) := by
    intro i _
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> push_cast <;> ring
  have hswap : ∑ i ∈ range N, ∫ τ in (0:ℝ)..1/N, g (τ+(i:ℝ)/N) =
      ∫ τ in (0:ℝ)..1/N, ∑ i ∈ range N, g (τ+(i:ℝ)/N) :=
    (intervalIntegral.integral_finsetSum (f := fun i : ℕ => fun τ : ℝ => g (τ+(i:ℝ)/N))
      (fun i _ => (hgc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)).symm
  rw [sum_congr rfl hshift, hswap]

/-- Average a uniform translated-grid bound to turn it into a circle integral. -/
lemma q1b_integral_le_of_translated_grid {g : ℝ → ℝ} (hgc : Continuous g) {N : ℕ}
    (hN : 0 < N) {S : ℝ}
    (hS : ∀ τ : ℝ, ∑ i ∈ range N, g (τ+(i:ℝ)/N) ≤ S) :
    (∫ x in (0:ℝ)..1, g x) ≤ S/N := by
  rw [q1b_translated_grid_integral hgc hN]
  calc
    _ ≤ ∫ τ in (0:ℝ)..1/N, S := by
      apply intervalIntegral.integral_mono_on (by positivity)
      · exact (continuous_finsetSum _ fun i _ =>
          hgc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
      · exact intervalIntegrable_const
      · exact fun τ _ => hS τ
    _ = _ := by rw [intervalIntegral.integral_const]; simp; ring

/-- Uniform spatial stop-loss of the normalized physical tent field. -/
theorem q1b_physical_tent_stop_loss {init xs : List ℝ} (hg : GreedyFrom B2 init xs)
    {N : ℕ} (hN : 2 ≤ N) (v : ℝ) :
    (∫ x in (0:ℝ)..1, max (-q1bPhysicalTent xs N x/(2+(init.length:ℝ))-v) 0) ≤
      Real.exp (-v)/2 := by
  let B : ℝ := 2+(init.length:ℝ)
  let S : ℝ := (N:ℝ)*(Real.exp (-v)/2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hN0 : 0 < N := by omega
  have hQcont : Continuous (Qp xs) := (pot_continuous B2_continuous xs).neg.div_const _
  have hT : Continuous (q1bPhysicalTent xs N) := by
    change Continuous (fun t : ℝ =>
      (N:ℝ)*(Qp xs (t+1/N)+Qp xs (t-1/N)-2*Qp xs t))
    fun_prop
  have hc : Continuous (fun x => max (-q1bPhysicalTent xs N x/B-v) 0) :=
    (((hT.neg.div_const _).sub continuous_const).max continuous_const)
  have he : S/N=Real.exp (-v)/2 := by dsimp [S]; field_simp
  rw [← he]
  apply q1b_integral_le_of_translated_grid hc hN0
  intro α
  have hper (u : ℝ) : Qp xs (α+(u+1)) = Qp xs (α+u) := by
    rw [← add_assoc,Qp_per]
  have hQ : Cover.LogChordBound (fun u => Qp xs (α+u)) (1/(N:ℝ)) B := by
    intro u w y hu hw hy
    have hpos : 0 < (1:ℝ)/N := by positivity
    have h := Qp_chordGap_log_uniform hg (a := α+u) (t := α+w) (b := α+y)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hB' : B/2=1+(init.length:ℝ)/2 := by dsimp [B]; ring
    simpa only [hB',chordGap,add_sub_add_left_eq_sub] using h
  have h := q1b_mesh_stop_loss hper hQ hB hN v
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro i _
  have h₀ : 1 ≤ N := by omega
  have hx : Cover.tx (fun u => Qp xs (α+u)) N i = q1bPhysicalTent xs N (α+(i:ℝ)/N) := by
    have hh := tx_shift (Qp xs) N h₀ α i
    have hf : (fun u => Qp xs (u+α)) = (fun u => Qp xs (α+u)) := by
      funext u
      rw [add_comm u α]
    rw [hf] at hh
    exact hh
  rw [hx]

/-- The lower tail of the physical tent field in the period-one spatial law. -/
theorem q1b_physical_tent_lower_tail {init xs : List ℝ} (hg : GreedyFrom B2 init xs)
    {N : ℕ} (hN : 2 ≤ N) (v : ℝ) :
    (volume.restrict (Set.Ioc (0:ℝ) 1)).real
        {x | v+1 ≤ -q1bPhysicalTent xs N x/(2+(init.length:ℝ))} ≤ Real.exp (-v)/2 := by
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  let T := fun x => -q1bPhysicalTent xs N x/(2+(init.length:ℝ))
  let f := fun x => max (T x-v) 0
  have hQ : Continuous (Qp xs) := (pot_continuous B2_continuous xs).neg.div_const _
  have hT : Continuous T := by
    change Continuous (fun x : ℝ =>
      -((N:ℝ)*(Qp xs (x+1/N)+Qp xs (x-1/N)-2*Qp xs x))/(2+(init.length:ℝ)))
    fun_prop
  have hf : Continuous f := (hT.sub continuous_const).max continuous_const
  have hi : Integrable f μ := by
    exact (hf.intervalIntegrable (0:ℝ) 1).1
  have hpos : 0 ≤ᵐ[μ] f :=
    Filter.Eventually.of_forall (fun x => le_max_right (T x-v) 0)
  have h := mul_meas_ge_le_integral_of_nonneg hpos hi 1
  rw [one_mul, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)] at h
  have he : {x | (1:ℝ) ≤ f x} = {x | v+1 ≤ T x} := by
    ext x
    simp only [f, Set.mem_setOf_eq, le_max_iff, not_le.mpr (zero_lt_one (α:=ℝ)), or_false]
    constructor <;> intro hv <;> linarith only [hv]
  rw [he] at h
  exact h.trans (q1b_physical_tent_stop_loss hg hN v)

theorem q1b_physical_tent_upper {init xs : List ℝ} (hg : GreedyFrom B2 init xs)
    {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    q1bPhysicalTent xs N t ≤ 2 + (init.length : ℝ) := by
  let s : ℝ := 1 / (N : ℝ)
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₂ : s ≤ 1 / 2 := (one_div_le_one_div_of_le (by norm_num) hNr)
  have hc := Qp_chordGap_log_uniform hg (a:=t-s) (t:=t) (b:=t+s)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show t - (t-s) = s by ring, show t+s-t = s by ring] at hc
  have hprofile : logChordProfile s s = s := by
    unfold logChordProfile
    rw [min_self, if_pos hs, show s+s=2*s by ring, div_self (by positivity), Real.log_one,
      add_zero, mul_one]
  rw [hprofile] at hc
  have he : chordGap (Qp xs) (t-s) t (t+s) =
      (Qp xs (t+s) + Qp xs (t-s) - 2 * Qp xs t) / 2 := by
    unfold chordGap
    rw [show t+s-t=s by ring, show t-(t-s)=s by ring, show t+s-(t-s)=2*s by ring]
    field_simp [hs.ne']
    ring
  rw [he] at hc
  have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ (2 : ℝ) * N by positivity)
  have hns : (N : ℝ) * s = 1 := by dsimp [s]; field_simp
  unfold q1bPhysicalTent
  change (N : ℝ) * (Qp xs (t+s) + Qp xs (t-s) - 2 * Qp xs t) ≤ _
  nlinarith only [hm, hns, congrArg (fun z : ℝ => z * (init.length : ℝ)) hns]


lemma q1b_physical_tent_append (A B : List ℝ) (N : ℕ) (t : ℝ) :
    q1bPhysicalTent (A++B) N t = q1bPhysicalTent A N t+q1bPhysicalTent B N t := by
  simp only [q1bPhysicalTent,Qp,pot,List.map_append,List.sum_append]
  ring

/-- In the interior of a gap, a box of half-width 1/N sees only the constant
background curvature of the block. The fractional-coordinate hypotheses
allow endpoints of the box to land on sites. -/
theorem q1b_physical_tent_empty_box (A : List ℝ) {N : ℕ} (hN : 0 < N) (t : ℝ)
    (hgap : ∀ y ∈ A, 1/(N:ℝ) ≤ Int.fract (t-y) ∧ Int.fract (t-y) ≤ 1-1/(N:ℝ)) :
    q1bPhysicalTent A N t = -(A.length:ℝ)/N := by
  let s : ℝ := 1/(N:ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hₛ : (N:ℝ)*s=1 := by dsimp [s]; field_simp
  induction A with
  | nil => simp [q1bPhysicalTent,Qp,pot_nil]
  | cons a A ih =>
    obtain ⟨hlo,hhi⟩ := hgap a (by simp)
    change s ≤ Int.fract (t-a) at hlo
    change Int.fract (t-a) ≤ 1-s at hhi
    have ha : q1bPhysicalTent [a] N t = -s := by
      have hform (v : ℝ) (hv0 : 0 ≤ Int.fract (t-a)+v) (hv1 : Int.fract (t-a)+v ≤ 1) :
          B2 (t-a+v) = (Int.fract (t-a)+v)^2-(Int.fract (t-a)+v)+1/6 := by
        rw [show t-a+v=Int.fract (t-a)+v+(⌊t-a⌋:ℝ) by
          linarith only [Int.fract_add_floor (t-a)],
          B2_kernel.int_shift, B2_eq_on hv0 hv1]
      unfold q1bPhysicalTent Qp
      simp only [pot_cons,pot_nil,add_zero]
      change (N:ℝ)*(-B2 (t+s-a)/2 + -B2 (t-s-a)/2 - 2*(-B2 (t-a)/2)) = -s
      rw [show t+s-a=t-a+s by ring,show t-s-a=t-a+(-s) by ring,
        hform s (by linarith) (by linarith),hform (-s) (by linarith) (by linarith),
        ← add_zero (t-a), hform 0 (by linarith) (by linarith)]
      simp only [add_zero]
      have hh := congrArg (fun z : ℝ => z*s) hₛ
      nlinarith only [hh]
    rw [show a::A=[a]++A from rfl,q1b_physical_tent_append,ha,
      ih (by intro y hy; exact hgap y (by simp [hy]))]
    simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one,s]
    ring

/-- Transferring the lower tail to arbitrarily late temporal blocks. A
large negative block field forces a large negative terminal field because
the prefix being subtracted has a uniform one-sided bound. -/
theorem q1b_temporal_tent_lower_tail {init A B : List ℝ}
    (ha : GreedyFrom B2 init A) (hb : GreedyFrom B2 init (B++A))
    {N : ℕ} (hN : 2 ≤ N) (v : ℝ) :
    (volume.restrict (Set.Ioc (0:ℝ) 1)).real
        {x | v+2 ≤ -q1bPhysicalTent B N x/(2+(init.length:ℝ))} ≤ Real.exp (-v)/2 := by
  apply le_trans _ (q1b_physical_tent_lower_tail hb hN v)
  apply measureReal_mono (h₂ := ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
    (by rw [Measure.restrict_apply_univ]; simp)))
  intro x hx
  change v+2 ≤ -q1bPhysicalTent B N x/(2+(init.length:ℝ)) at hx
  change v+1 ≤ -q1bPhysicalTent (B++A) N x/(2+(init.length:ℝ))
  have hpos : 0 < 2+(init.length:ℝ) := by positivity
  have hl := (le_div_iff₀ hpos).1 hx
  have hu := q1b_physical_tent_upper ha hN x
  rw [q1b_physical_tent_append]
  apply (le_div_iff₀ hpos).2
  linarith only [hl,hu]

/-- Exponential smallness of the mass of locations whose centered mesh box
has empty interior in a temporal block. The block may begin arbitrarily late. -/
theorem q1b_temporal_empty_box_tail {init A B : List ℝ}
    (ha : GreedyFrom B2 init A) (hb : GreedyFrom B2 init (B++A))
    {N : ℕ} (hN : 2 ≤ N) :
    (volume.restrict (Set.Ioc (0:ℝ) 1)).real
        {x | ∀ y ∈ B, 1/(N:ℝ) ≤ Int.fract (x-y) ∧ Int.fract (x-y) ≤ 1-1/(N:ℝ)} ≤
      Real.exp (2-(B.length:ℝ)/N/(2+(init.length:ℝ)))/2 := by
  let W := (B.length:ℝ)/N/(2+(init.length:ℝ))
  have h := q1b_temporal_tent_lower_tail ha hb hN (W-2)
  rw [show -(W-2)=2-W by ring] at h
  apply le_trans _ h
  apply measureReal_mono (h₂ := ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
    (by rw [Measure.restrict_apply_univ]; simp)))
  intro x hx
  change (W-2)+2 ≤ -q1bPhysicalTent B N x/(2+(init.length:ℝ))
  rw [q1b_physical_tent_empty_box B (by omega : 0<N) x hx]
  dsimp [W]
  ring_nf
  exact le_rfl

/-- Periodic increments of one full cell give zero box energy. -/
theorem q1b_box_energy_eq_zero_of_period {P : ℝ → ℝ} {h : ℝ}
    (hp : Function.Periodic P h) : q1bBoxEnergy P h=0 := by
  simp only [q1bBoxEnergy,q1bBoxSlope,show ∀ t, P (t+h)=P t from hp,
    sub_self,zero_div,zero_pow (by decide : (2:ℕ) ≠ 0),intervalIntegral.integral_zero]

/-- The standalone fragment contributes its exact dyadic phase cap,
independently of the tie choices. -/
theorem q1b_binary_box_le {xs : List ℝ} (hx : GreedyFrom B2 [] xs) (d : ℕ) :
    q1bBoxEnergy (pot B2 xs) (1/2^d) ≤ (d:ℝ)/18 := by
  rw [q1b_physical_box_prefix]
  calc
    _ ≤ ∑ _j ∈ range d, (1/18:ℝ) := by
      apply sum_le_sum
      intro j _
      rw [q1b_hScale_binary_phase j hx]
      exact gS_le _
    _ = _ := by simp [div_eq_mul_inv]

/-- Continuous near-binary box comparison once the discrepancy bounds on the
two block displacements and the old chord interpolant have been supplied. -/
theorem q1b_near_window_box (A G T G₀ T₀ : List ℝ) (d : ℕ)
    (S : ℝ → ℝ) {A₀ e C : ℝ} (hA : 0 ≤ A₀) (he : 0 ≤ e) (hC : 0 ≤ C)
    (hL : ∀ t, |S (t+1/2^d)-S t| ≤ A₀*(1/2^d))
    (herr : ∀ t, |pot B2 A t-S t| ≤ e)
    (hG : Function.Periodic (pot B2 G₀) (1/2^d))
    (hT : GreedyFrom B2 [] T₀)
    (hGc : ∀ t, |Kp G t-Kp G₀ t| ≤ C) (hTc : ∀ t, |Kp T t-Kp T₀ t| ≤ C) :
    Real.sqrt (q1bBoxEnergy (pot B2 (T++G++A)) (1/2^d)) ≤
      Real.sqrt ((d:ℝ)/18)+Real.sqrt ((A₀+2*e/(1/2^d))^2/2)+
        2*Real.sqrt (2*C^2) := by
  let h : ℝ := 1/2^d
  let old := pot B2 A
  let P := pot B2 G₀
  let Q := pot B2 T₀
  let D := fun t => pot B2 G t-pot B2 G₀ t
  let R := fun t => pot B2 T t-pot B2 T₀ t
  have hpos : 0 < h := by dsimp [h]; positivity
  have hold : Continuous old := pot_continuous B2_continuous _
  have hP : Continuous P := pot_continuous B2_continuous _
  have hQ : Continuous Q := pot_continuous B2_continuous _
  have hD : Continuous D := (pot_continuous B2_continuous _).sub (pot_continuous B2_continuous _)
  have hR : Continuous R := (pot_continuous B2_continuous _).sub (pot_continuous B2_continuous _)
  have h0 := q1b_box_energy_eq_zero_of_period hG
  have hc := q1b_box_energy_approx_lipschitz hold hpos hA he hL herr
  have hD' := q1b_box_energy_of_Kp_difference G G₀ hpos hC hGc
  have hR' := q1b_box_energy_of_Kp_difference T T₀ hpos hC hTc
  have hQ' := q1b_binary_box_le hT d
  have heq : pot B2 (T++G++A) = (((Q+P)+old)+D)+R := by
    funext t
    simp only [pot,List.map_append,List.sum_append,Pi.add_apply,old,P,Q,D,R]
    ring
  rw [heq]
  have h1 := q1b_box_sqrt_add hQ hP h
  have h2 := q1b_box_sqrt_add (hQ.add hP) hold h
  have h3 := q1b_box_sqrt_add ((hQ.add hP).add hold) hD h
  have h4 := q1b_box_sqrt_add (((hQ.add hP).add hold).add hD) hR h
  change q1bBoxEnergy P h=0 at h0
  rw [h0,Real.sqrt_zero,add_zero] at h1
  have h5 := Real.sqrt_le_sqrt hc
  have h6 := Real.sqrt_le_sqrt hD'
  have h7 := Real.sqrt_le_sqrt hR'
  have h8 := Real.sqrt_le_sqrt hQ'
  change Real.sqrt (q1bBoxEnergy Q h) ≤ _ at h8
  change Real.sqrt (q1bBoxEnergy D h) ≤ _ at h6
  change Real.sqrt (q1bBoxEnergy R h) ≤ _ at h7
  change Real.sqrt (q1bBoxEnergy ((((Q+P)+old)+D)+R) h) ≤
    Real.sqrt ((d:ℝ)/18)+Real.sqrt ((A₀+2*e/h)^2/2)+2*Real.sqrt (2*C^2)
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8]

/-- The translated regular mesh, evaluated at one grid origin. -/
noncomputable def q1bRegularMeshEnergy (P : ℝ → ℝ) (N : ℕ) (τ : ℝ) : ℝ :=
  (∑ i ∈ range N, q1bBoxSlope P (1/(N:ℝ)) (τ+(i:ℝ)/N)^2)/(2*(N:ℝ))

/-- The exact grid-origin average used for the comparison with the forward
partition. The integral is divided by the length 1/N of one origin period. -/
theorem q1b_regular_mesh_average (P : ℝ → ℝ) (hP : Continuous P)
    {N : ℕ} (hN : 0<N) :
    (N:ℝ)*(∫ τ in (0:ℝ)..1/N, q1bRegularMeshEnergy P N τ) =
      q1bBoxEnergy P (1/(N:ℝ)) := by
  let f := fun t => q1bBoxSlope P (1/(N:ℝ)) t^2
  have hc : Continuous f := (q1b_box_slope_continuous hP _).pow 2
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  change (N:ℝ)*(∫ τ in (0:ℝ)..1/N, (∑ i ∈ range N, f (τ+(i:ℝ)/N))/(2*N)) =
    (∫ t in (0:ℝ)..1, f t)/2
  rw [intervalIntegral.integral_div, ← q1b_translated_grid_integral hc hN]
  field_simp

/-- The old background estimate can be obtained on the node chain directly.
In particular, no global construction of an interpolant is required. -/
theorem q1b_box_energy_of_node_chain {P : ℝ → ℝ} (hP : Continuous P)
    (node : ℤ → ℝ) (hmono : Monotone node)
    {h g A C : ℝ} (hh : 0 < h) (hg : 0 ≤ g) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hcover : ∀ x : ℝ, ∃ i : ℤ, node i ≤ x ∧ x ≤ node (i+1))
    (hgap : ∀ i : ℤ, node (i+1)-node i ≤ g)
    (hstep : ∀ i : ℤ, |P (node (i+1))-P (node i)| ≤ A*(node (i+1)-node i))
    (hlocal : ∀ (i : ℤ) (x : ℝ), node i ≤ x → x ≤ node (i+1) →
      |P x-P (node i)| ≤ C*g) :
    q1bBoxEnergy P h ≤ (A+(2*A+2*C)*g/h)^2/2 := by
  have hgridNat (i : ℤ) (n : ℕ) :
      |P (node (i+(n:ℤ)))-P (node i)| ≤ A*(node (i+(n:ℤ))-node i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      set j := i+(n:ℤ) with hj
      calc
        _ ≤ |P (node (j+1))-P (node j)|+|P (node j)-P (node i)| := by
          calc
            _ = |(P (node (j+1))-P (node j))+(P (node j)-P (node i))| :=
              congrArg abs (by ring)
            _ ≤ _ := abs_add_le _ _
        _ ≤ A*(node (j+1)-node j)+A*(node j-node i) := add_le_add (hstep j) ih
        _ = _ := by ring
  have hgrid_le (i j : ℤ) (hij : i ≤ j) :
      |P (node j)-P (node i)| ≤ A*|node j-node i| := by
    have ht : i+((j-i).toNat:ℤ)=j := by omega
    have hgN := hgridNat i (j-i).toNat
    rw [ht] at hgN
    rwa [abs_of_nonneg (sub_nonneg.mpr (hmono hij))]
  have hgrid (i j : ℤ) : |P (node j)-P (node i)| ≤ A*|node j-node i| := by
    rcases le_total i j with hij | hji
    · exact hgrid_le i j hij
    · rw [abs_sub_comm (P (node j)),abs_sub_comm (node j)]
      exact hgrid_le j i hji
  apply q1b_box_energy_le_of_increment hP hh (by positivity)
  intro x
  obtain ⟨i,hi,hxi⟩ := hcover x
  obtain ⟨j,hj,hxj⟩ := hcover (x+h)
  have hix : |x-node i| ≤ g := by
    rw [abs_of_nonneg (sub_nonneg.mpr hi)]
    linarith only [hxi,hgap i]
  have hjx : |x+h-node j| ≤ g := by
    rw [abs_of_nonneg (sub_nonneg.mpr hj)]
    linarith only [hxj,hgap j]
  have hnodes : |node j-node i| ≤ h+2*g := by
    rw [show node j-node i = -(x+h-node j)+h+(x-node i) by ring]
    calc
      _ ≤ |-(x+h-node j)+h|+|x-node i| := abs_add_le _ _
      _ ≤ (|-(x+h-node j)|+|h|)+|x-node i| := add_le_add_left (abs_add_le _ _) _
      _ ≤ _ := by rw [abs_neg,abs_of_pos hh]; linarith only [hix,hjx]
  rw [show P (x+h)-P x =
    (P (x+h)-P (node j))+(P (node j)-P (node i))-(P x-P (node i)) by ring]
  calc
    _ ≤ |(P (x+h)-P (node j))+(P (node j)-P (node i))|+|P x-P (node i)| := abs_sub _ _
    _ ≤ (|P (x+h)-P (node j)|+|P (node j)-P (node i)|)+|P x-P (node i)| :=
      add_le_add_left (abs_add_le _ _) _
    _ ≤ C*g + A*(h+2*g) + C*g := add_le_add
      (add_le_add (hlocal j (x+h) hj hxj) ((hgrid i j).trans (mul_le_mul_of_nonneg_left hnodes hA)))
      (hlocal i x hi hxi)
    _ = _ := by field_simp; ring

lemma q1b_log_chord_profile_le_half {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    logChordProfile u v ≤ (u+v)/2 := by
  unfold logChordProfile
  split_ifs with hz
  · have hp : 0 < (u+v)/(2*min u v) := by
      exact div_pos (by linarith [lt_of_lt_of_le hz (min_le_left u v)]) (by positivity)
    have he := Real.log_le_sub_one_of_pos hp
    have hm := mul_le_mul_of_nonneg_left he (le_of_lt hz)
    have hh : min u v*((u+v)/(2*min u v))=(u+v)/2 := by field_simp
    nlinarith only [hm,hh]
  · linarith

/-- A greedy old prefix, bracketed by both adjacent actual contact rows,
has bounded box energy. The width need only dominate the maximum mesh
gap up to a constant. -/
theorem q1b_old_box_of_contact_nodes {init A : List ℝ} (hgreedy : GreedyFrom B2 init A)
    (node : ℤ → ℝ) (hmono : StrictMono node)
    {h g b : ℝ} (hh : 0 < h) (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hb : 0 ≤ b)
    (hcover : ∀ x : ℝ, ∃ i : ℤ, node i ≤ x ∧ x ≤ node (i+1))
    (hgap : ∀ i : ℤ, node (i+1)-node i ≤ g)
    (hleft : ∀ (i : ℤ) (x : ℝ), node i ≤ x → x ≤ node (i+1) →
      pot B2 A (node i)-b*(x-node i) ≤ pot B2 A x)
    (hright : ∀ (i : ℤ) (x : ℝ), node i ≤ x → x ≤ node (i+1) →
      pot B2 A (node (i+1))-b*(node (i+1)-x) ≤ pot B2 A x) :
    let C := b+1+(init.length:ℝ)/2
    q1bBoxEnergy (pot B2 A) h ≤ (b+(2*b+2*C)*g/h)^2/2 := by
  dsimp only
  let P := pot B2 A
  let C : ℝ := b+1+(init.length:ℝ)/2
  have hm : 0 ≤ 1+(init.length:ℝ)/2 := by positivity
  have hlt (i : ℤ) : node i < node (i+1) := hmono (by omega)
  have hstep (i : ℤ) : |P (node (i+1))-P (node i)| ≤ b*(node (i+1)-node i) := by
    have h₁ := hleft i (node (i+1)) (hlt i).le le_rfl
    have h₂ := hright i (node i) le_rfl (hlt i).le
    rw [abs_le]
    exact ⟨by dsimp [P]; linarith only [h₁],by dsimp [P]; linarith only [h₂]⟩
  have hlocal (i : ℤ) (x : ℝ) (hL : node i ≤ x) (hR : x ≤ node (i+1)) :
      |P x-P (node i)| ≤ C*g := by
    let l := node i
    let r := node (i+1)
    let v := (x-l)/(r-l)
    have hlr : l < r := hlt i
    have hg' : r-l ≤ g := hgap i
    have hv₀ : 0 ≤ v := div_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hlr.le)
    have hv₁ : v ≤ 1 := (div_le_one (sub_pos.mpr hlr)).2 (by linarith only [hR])
    have hl := hleft i x hL hR
    have hupper := Qp_chordGap_log_uniform hgreedy hL hR hlr (by linarith only [hg',hg₁])
    have hprofile := mul_le_mul_of_nonneg_left
      (q1b_log_chord_profile_le_half (sub_nonneg.mpr hL) (sub_nonneg.mpr hR)) hm
    have hchord : chordGap (Qp A) l x r = (P x-P l-v*(P r-P l))/2 := by
      unfold chordGap Qp
      dsimp [v,P]
      field_simp [sub_ne_zero.mpr hlr.ne']
      ring
    change chordGap (Qp A) l x r ≤ _ at hupper
    rw [hchord] at hupper
    have hs := (abs_le.mp (hstep i)).2
    have hu : v*(P r-P l) ≤ b*g := by
      calc
        _ ≤ v*(b*(r-l)) := mul_le_mul_of_nonneg_left hs hv₀
        _ ≤ 1*(b*g) :=
          mul_le_mul hv₁ (mul_le_mul_of_nonneg_left hg' hb)
            (mul_nonneg hb (sub_nonneg.mpr hlr.le)) (by norm_num)
        _ = _ := one_mul _
    have hcl : (1+(init.length:ℝ)/2)*((x-l+(r-x))/2) ≤
        (1+(init.length:ℝ)/2)*g/2 := by
      have hh := mul_le_mul_of_nonneg_left hg' hm
      linarith only [hh]
    have hbl := mul_le_mul_of_nonneg_left (show x-l≤g by linarith only [hR,hg']) hb
    have he := mul_nonneg hm hg
    rw [abs_le]
    change -(C*g) ≤ P x-P l ∧ P x-P l ≤ C*g
    change P l-b*(x-l) ≤ P x at hl
    dsimp [C]
    constructor <;> linarith only [hupper,hprofile,hcl,hu,hl,hbl,he]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  exact q1b_box_energy_of_node_chain (pot_continuous B2_continuous _) node hmono.monotone
    hh hg hb hC hcover hgap hstep hlocal

/-- On any arm that contains no intervening cusp, the Bernoulli field has
the exact quadratic increment about the selected endpoint. -/
theorem q1b_block_taylor_no_cusp (B : List ℝ) (u v : ℝ)
    (hB : ∀ z ∈ B, 0 ≤ Int.fract (u-z)+(v-u) ∧ Int.fract (u-z)+(v-u) ≤ 1) :
    pot B2 B v-pot B2 B u =
      -2*Kp B u*(v-u)+(B.length:ℝ)*(v-u)^2 := by
  induction B with
  | nil => simp [pot_nil,Kp]
  | cons z B ih =>
    obtain ⟨h₀,h₁⟩ := hB z (by simp)
    have hy : B2 (v-z) = (Int.fract (u-z)+(v-u))^2-(Int.fract (u-z)+(v-u))+1/6 := by
      rw [show v-z=Int.fract (u-z)+(v-u)+(⌊u-z⌋:ℝ) by
        linarith only [Int.fract_add_floor (u-z)],
        B2_kernel.int_shift,B2_eq_on h₀ h₁]
    have hK : Kp (z::B) u = saw (u-z)+Kp B u := by
      simp only [Kp_eq_saw,List.map_cons,List.sum_cons]
    rw [pot_cons,pot_cons,hy,hK]
    have h := ih (fun w hw => hB w (by simp [hw]))
    simp only [saw,List.length_cons,Nat.cast_succ,B2] at ⊢
    linarith only [h, show
      ((Int.fract (u-z)+(v-u))^2-(Int.fract (u-z)+(v-u))+1/6) -
        (Int.fract (u-z)^2-Int.fract (u-z)+1/6) =
          -2*(1/2-Int.fract (u-z))*(v-u)+(v-u)^2 by ring,
      show -2*(1/2-Int.fract (u-z)+Kp B u)*(v-u)+((B.length:ℝ)+1)*(v-u)^2 =
        -2*(1/2-Int.fract (u-z))*(v-u)+(v-u)^2+(-2*Kp B u*(v-u)+(B.length:ℝ)*(v-u)^2) by ring]

/-- Exact optimality at an actual contact brackets the old potential by a
uniform multiple of the distance, once the incremental block is nearly
stationary there. -/
theorem q1b_old_contact_bracket {A B : List ℝ} {u v H : ℝ} (hH : 0 < H)
    (hstep : IsStep B2 (B++A) u) (hstationary : |Kp B u| ≤ 1/2)
    (hlen : (B.length:ℝ) ≤ H) (hd : |v-u| ≤ (3/2)/H)
    (hB : ∀ z ∈ B, 0 ≤ Int.fract (u-z)+(v-u) ∧ Int.fract (u-z)+(v-u) ≤ 1) :
    pot B2 A u-(5/2)*|v-u| ≤ pot B2 A v := by
  have ht := q1b_block_taylor_no_cusp B u v hB
  have hs := hstep v
  simp only [pot,List.map_append,List.sum_append] at hs
  change pot B2 B u+pot B2 A u ≤ pot B2 B v+pot B2 A v at hs
  have hlin : -2*Kp B u*(v-u) ≤ |v-u| := by
    calc
      _ ≤ |-2*Kp B u*(v-u)| := le_abs_self _
      _ = (2*|Kp B u|)*|v-u| := by rw [abs_mul,abs_mul]; norm_num
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hstationary (abs_nonneg (v-u))]
  have hsq : (B.length:ℝ)*(v-u)^2 ≤ (3/2)*|v-u| := by
    rw [← sq_abs, sq, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hg := (le_div_iff₀ hH).1 hd
    have hf := mul_le_mul_of_nonneg_right hlen (abs_nonneg (v-u))
    nlinarith only [hg,hf]
  linarith only [hs,ht,hlin,hsq]

/-- Summing over trimmed gaps converts the spatial empty-box bound to a
length-weighted bound. The family may be any disjoint choice of large gaps,
in coordinates with the period cut at one of the block sites. -/
theorem q1b_temporal_trimmed_gap_bound {init A B : List ℝ}
    (ha : GreedyFrom B2 init A) (hb : GreedyFrom B2 init (B++A))
    {N : ℕ} (hN : 2 ≤ N) {ι : Type*} (s : Finset ι) (l r : ι → ℝ)
    (hbound : ∀ i ∈ s, 0 ≤ l i ∧ r i ≤ 1)
    (hbig : ∀ i ∈ s, 4/(N:ℝ) ≤ r i-l i)
    (hdis : Set.PairwiseDisjoint (↑s : Set ι)
      (fun i => Set.Ioc (l i+1/(N:ℝ)) (r i-1/(N:ℝ))))
    (hfree : ∀ i ∈ s, ∀ x ∈ Set.Ioc (l i+1/(N:ℝ)) (r i-1/(N:ℝ)),
      ∀ y ∈ B, 1/(N:ℝ) ≤ Int.fract (x-y) ∧ Int.fract (x-y) ≤ 1-1/(N:ℝ)) :
    ∑ i ∈ s, (r i-l i) ≤ Real.exp (2-(B.length:ℝ)/N/(2+(init.length:ℝ))) := by
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  let F := fun i => Set.Ioc (l i+1/(N:ℝ)) (r i-1/(N:ℝ))
  let E := {x | ∀ y ∈ B, 1/(N:ℝ) ≤ Int.fract (x-y) ∧ Int.fract (x-y) ≤ 1-1/(N:ℝ)}
  have hfin (U : Set ℝ) : μ U ≠ ⊤ := by
    apply ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) _)
    dsimp [μ]
    rw [Measure.restrict_apply_univ]
    simp
  have hN' : 0 < (1:ℝ)/N := by positivity
  have hsub (i : ι) (hi : i ∈ s) : F i ⊆ Set.Ioc (0:ℝ) 1 := by
    intro x hx
    have hl := (hbound i hi).1
    have hr := (hbound i hi).2
    exact ⟨by linarith only [hx.1,hl,hN'],by linarith only [hx.2,hr,hN']⟩
  have hmeasure (i : ι) (hi : i ∈ s) : μ.real (F i) = (r i-l i)-2/N := by
    unfold Measure.real
    simp only [μ,F]
    rw [Measure.restrict_apply measurableSet_Ioc,Set.inter_eq_left.mpr (hsub i hi),
      Real.volume_Ioc,ENNReal.toReal_ofReal]
    · ring
    · have h := hbig i hi
      linarith only [h,hN',show (4:ℝ)/N=4*(1/(N:ℝ)) by ring]
  have hsum := measureReal_biUnion_finset (μ := μ) (s := s) (f := F)
    hdis (fun _ _ => measurableSet_Ioc) (fun i _ => hfin (F i))
  have hset : (⋃ i ∈ s, F i) ⊆ E := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨i,hi,hx⟩ := hx
    exact hfree i hi x hx
  have hup := (measureReal_mono hset (hfin E)).trans (q1b_temporal_empty_box_tail ha hb hN)
  rw [hsum] at hup
  have hpoint (i : ι) (hi : i ∈ s) : (r i-l i)/2 ≤ μ.real (F i) := by
    have h := hbig i hi
    rw [hmeasure i hi]
    linarith only [h, show (4:ℝ)/N=2*((2:ℝ)/N) by ring]
  have hmass := sum_le_sum hpoint
  rw [← sum_div] at hmass
  linarith only [hmass,hup]

lemma q1b_matched_length_spec (m : ℕ) (ys : List ℝ)
    (h : q1bSharpMatchedLength m ys ≠ 0) :
    q1bSharpMatched m ys (q1bSharpMatchedLength m ys) := by
  classical
  let S := (range (ys.length+1)).filter (q1bSharpMatched m ys)
  have hsl : q1bSharpMatchedLength m ys = S.sup id := rfl
  have hn : S.Nonempty := by
    by_contra he
    have hz : S = ∅ := not_nonempty_iff_eq_empty.mp he
    apply h
    simp [hsl,hz]
  obtain ⟨H,hm,he⟩ := S.exists_mem_eq_sup hn id
  have hp := (mem_filter.mp hm).2
  rwa [hsl,he]

/-- Convert a square-root bound at the boundary box into the signed covered
budget in the sharp theorem. Only a box comparison at one width is required. -/
theorem q1b_sharp_covered_from_box (m : ℕ) (ys : List ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbox : ∀ H d : ℕ, q1bSharpMatched m ys H → 2^d ≤ H →
      Real.sqrt (q1bBoxEnergy (pot B2 ys) (1/2^d)) ≤ Real.sqrt ((d:ℝ)/18)+C) :
    q1bSharpCovered m ys -
      (q1bSharpCoveredCount ys.length (q1bSharpMatchedLength m ys):ℝ)/9 ≤
        (1/18+2*C+C^2)*((q1bSharpDepth ys.length:ℝ)+1) := by
  let a := ys.length
  let H := q1bSharpMatchedLength m ys
  let u := q1bSharpCoveredCount a H
  let L := q1bSharpDepth a
  let d := L+2*u
  change (∑ i ∈ range u, q1bSharpPair ys (L+2*i))-(u:ℝ)/9 ≤ _
  by_cases hu : u=0
  · simp only [hu,range_zero,sum_empty,Nat.cast_zero,zero_div,sub_zero]
    positivity
  have hlH : d ≤ Nat.log 2 H := by
    have h₁ : u ≤ (Nat.log 2 H-L)/2 := min_le_right _ _
    dsimp only [d]
    omega
  have hnz : H ≠ 0 := by
    intro he
    simp only [he,Nat.log_zero_right] at hlH
    dsimp [d] at hlH
    omega
  have hpow := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hlH).trans
    (Nat.pow_log_le_self 2 hnz)
  have hb := hbox H d (q1b_matched_length_spec m ys hnz) hpow
  let S := q1bBoxEnergy (pot B2 ys) (1/2^d)
  have hSq : S ≤ (Real.sqrt ((d:ℝ)/18)+C)^2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
    rw [Real.sq_sqrt (q1b_box_energy_nonneg _ _)] at h
    exact h
  have hplain : S ≤ (d:ℝ)/18 + 2*C*Real.sqrt ((d:ℝ)/18)+C^2 := by
    have he := Real.sq_sqrt (show 0 ≤ (d:ℝ)/18 by positivity)
    nlinarith only [he,hSq]
  have hD : d ≤ Nat.log 2 a := by
    have h₁ := (q1b_sharp_cutoff_arithmetic a).1
    have h₂ : u ≤ q1bSharpPairs a := min_le_left _ _
    dsimp only [d,L]; omega
  have hroot : Real.sqrt ((d:ℝ)/18) ≤ (L:ℝ)+1 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    have hh := (Nat.lt_succ_sqrt' (Nat.log 2 a)).le
    have hhc : (d:ℝ) ≤ ((L:ℝ)+1)^2 := by
      exact_mod_cast (hD.trans hh)
    linarith only [hhc,Nat.cast_nonneg (α := ℝ) d]
  have hsum : (∑ i ∈ range u, q1bSharpPair ys (L+2*i)) ≤ S := by
    let f := fun i => hScale (dyScale i) ys
    have hid : S = (∑ i ∈ range L, f i) + ∑ i ∈ range u, q1bSharpPair ys (L+2*i) := by
      dsimp only [S,d]
      rw [q1b_physical_box_prefix,sum_range_add]
      rw [q1b_sharp_pair_sum f L u]
      rfl
    have hnon : 0 ≤ ∑ i ∈ range L, f i :=
      sum_nonneg fun i _ => q1b_sharp_hScale_nonneg _ _
    linarith only [hid,hnon]
  have hd : (d:ℝ) = (L:ℝ)+2*(u:ℝ) := by simp [d]
  have hcroot := mul_le_mul_of_nonneg_left hroot (show 0≤2*C by positivity)
  have hCs := mul_nonneg (sq_nonneg C) (Nat.cast_nonneg (α := ℝ) L)
  change _ ≤ (1/18+2*C+C^2)*((L:ℝ)+1)
  nlinarith only [hplain,hsum,hd,hcroot,hCs]

/-- Translating a full mesh gives the rescaled Bernoulli formula
about any one of its sites. -/
theorem q1b_dyadic_grid_potential {G : List ℝ} {j : ℕ} (hg : FullDyadicGrid j G)
    {c : ℝ} (hc : c∈G) (t : ℝ) :
    pot B2 G t = B2 ((2:ℝ)^j*(t-c))/(2:ℝ)^j := by
  let V := G.map (fun x => x-c)
  have hv : FullDyadicGrid j V := by
    obtain ⟨hlen,v,hv⟩ := hg
    refine ⟨by simpa only [V,List.length_map] using hlen,v-c,?_⟩
    intro y
    have he : (∃ x ∈ V, Int.fract (y-x)=0) ↔
        ∃ x ∈ G, Int.fract ((y+c)-x)=0 := by
      constructor
      · rintro ⟨x,hx,h⟩
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
        refine ⟨w,hw,?_⟩
        rwa [show y+c-w=y-(w-c) by ring]
      · rintro ⟨w,hw,h⟩
        refine ⟨w-c,List.mem_map.mpr ⟨w,hw,rfl⟩,?_⟩
        rwa [show y-(w-c)=y+c-w by ring]
    rw [he,hv,show y+c-v=y-(v-c) by ring]
  have hz : (0:ℝ) ∈ V := List.mem_map.mpr ⟨c,hc,sub_self _⟩
  have he : pot B2 V (t-c)=pot B2 G t := by
    unfold pot
    simp only [V,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    change B2 (t-c-(x-c))=B2 (t-x)
    rw [show t-c-(x-c)=t-x by ring]
  rw [← he,q1b_anchored_dyadic_potential hv hz]

/-- A full grid has zero box energy at every coarser dyadic width. -/
theorem q1b_dyadic_grid_periodic_box {G : List ℝ} {j d : ℕ}
    (hg : FullDyadicGrid j G) (hd : d≤j) :
    Function.Periodic (pot B2 G) (1/2^d) := by
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil (l := G) (by
    intro hh
    have h := hg.1
    rw [hh,List.length_nil] at h
    exact (Nat.pow_pos (by decide : 0<(2:ℕ))).ne' h.symm)
  intro t
  rw [q1b_dyadic_grid_potential hg hc,q1b_dyadic_grid_potential hg hc]
  have hpow : (2:ℝ)^j*(1/(2:ℝ)^d) = ((2^(j-d):ℤ):ℝ) := by
    push_cast
    conv_lhs => rw [← Nat.add_sub_of_le hd,pow_add]
    field_simp
  rw [show (2:ℝ)^j*(t+1/2^d-c)=(2:ℝ)^j*(t-c)+(2:ℝ)^j*(1/2^d) by ring,
    hpow, B2_kernel.int_shift]

/-- If no previous block site lies in the open lifted segment, then its
quadratic Taylor formula from the contact is valid up to the competitor. -/
theorem q1b_no_cusp_from_open_segment {A B : List ℝ} {u v : ℝ}
    (hstep : IsStep B2 (B++A) u)
    (hopen : ∀ z ∈ B, ∀ k : ℤ, z+(k:ℝ) ∉ Set.Ioo (min u v) (max u v)) :
    ∀ z ∈ B, 0 ≤ Int.fract (u-z)+(v-u) ∧ Int.fract (u-z)+(v-u) ≤ 1 := by
  intro z hz
  have hx : z ∈ B++A := List.mem_append.mpr (Or.inl hz)
  have hp : 0 < ((B++A).length:ℝ) := by exact_mod_cast List.length_pos_of_mem hx
  have hf : 0 < Int.fract (u-z) := (by positivity :
    (0:ℝ)<1/(2*(B++A).length)).trans_le (b2_separation hstep hx).1
  have hu : u < z+(⌊u-z⌋:ℝ)+1 := by
    linarith only [Int.lt_floor_add_one (u-z)]
  have hl : z+(⌊u-z⌋:ℝ) < u := by
    linarith only [Int.fract_add_floor (u-z),hf]
  constructor
  · by_contra! hh
    have hv : v < z+(⌊u-z⌋:ℝ) := by linarith only [Int.fract_add_floor (u-z),hh]
    exact hopen z hz ⌊u-z⌋ ⟨(min_le_right _ _).trans_lt hv,hl.trans_le (le_max_left _ _)⟩
  · by_contra! hh
    have hv : z+(⌊u-z⌋:ℝ)+1 < v := by linarith only [Int.fract_add_floor (u-z),hh]
    apply hopen z hz (⌊u-z⌋+1)
    push_cast
    rw [← add_assoc]
    exact ⟨(min_le_left _ _).trans_lt hu,hv.trans_le (le_max_right _ _)⟩

/-- Geometric version of the old-prefix bracket. All sites are handled
modulo one and competitors may include the next grid endpoint. -/
theorem q1b_old_contact_bracket_gap {A B : List ℝ} {u v H : ℝ} (hH : 0 < H)
    (hstep : IsStep B2 (B++A) u) (hstationary : |Kp B u| ≤ 1/2)
    (hlen : (B.length:ℝ) ≤ H) (hd : |v-u| ≤ (3/2)/H)
    (hopen : ∀ z ∈ B, ∀ k : ℤ, z+(k:ℝ) ∉ Set.Ioo (min u v) (max u v)) :
    pot B2 A u-(5/2)*|v-u| ≤ pot B2 A v :=
  q1b_old_contact_bracket hH hstep hstationary hlen hd (q1b_no_cusp_from_open_segment hstep hopen)

/-- The mean of the grid's length-weighted squared slope jumps is exactly
eight times the physical band. The factor 1/N in the cell lengths cancels
the normalization of the grid origin. -/
theorem q1b_regular_mesh_jump_mean (xs : List ℝ) {N : ℕ} (hN : 0<N) :
    let P := pot B2 xs
    let h : ℝ := 1/N
    let jump := fun t => q1bBoxSlope P h t-q1bBoxSlope P h (t-h)
    (∫ τ in (0:ℝ)..1/N, ∑ i ∈ range N, jump (τ+(i:ℝ)/N)^2) =
      8*hScale h xs := by
  let P := pot B2 xs
  let h : ℝ := 1/N
  let jump := fun t => q1bBoxSlope P h t-q1bBoxSlope P h (t-h)
  let f := fun t => jump t^2
  have hc : Continuous (q1bBoxSlope P h) :=
    q1b_box_slope_continuous (pot_continuous B2_continuous _) h
  have hf : Continuous f := (hc.sub (hc.comp (continuous_id.sub continuous_const))).pow 2
  change (∫ τ in (0:ℝ)..1/N, ∑ i ∈ range N, f (τ+(i:ℝ)/N))=8*hScale h xs
  rw [← q1b_translated_grid_integral hf hN]
  change (∫ t in (0:ℝ)..1, f t)=8*hScale (1/(N:ℝ)) xs
  rw [q1b_hScale_eq_physical_tent xs hN]
  have he (t : ℝ) : jump t=-2*q1bPhysicalTent xs N t := by
    dsimp [jump,q1bBoxSlope,q1bPhysicalTent,Qp,h,P]
    rw [show t-1/(N:ℝ)+1/N=t by ring]
    have hnum : (N:ℝ)≠0 := by positivity
    field_simp [hnum]
    ring
  have hm (t : ℝ) : f t=4*(q1bPhysicalTent xs N t)^2 := by
    dsimp only [f]
    rw [he]
    ring
  simp_rw [hm,intervalIntegral.integral_const_mul]
  ring

end GreedyDiscrepancy.Circle

#print axioms GreedyDiscrepancy.Circle.q1b_hScale_eq_physical_tent
#print axioms GreedyDiscrepancy.Circle.q1b_physical_box_band
#print axioms GreedyDiscrepancy.Circle.q1b_hScale_eq_physical_box
#print axioms GreedyDiscrepancy.Circle.q1b_physical_box_prefix
#print axioms GreedyDiscrepancy.Circle.q1b_box_sqrt_add
#print axioms GreedyDiscrepancy.Circle.q1b_box_energy_le_of_increment
#print axioms GreedyDiscrepancy.Circle.q1b_box_energy_approx_lipschitz
#print axioms GreedyDiscrepancy.Circle.q1b_box_energy_of_Kp_difference
#print axioms GreedyDiscrepancy.Circle.q1b_mesh_stop_loss
#print axioms GreedyDiscrepancy.Circle.q1b_integral_le_of_translated_grid
#print axioms GreedyDiscrepancy.Circle.q1b_physical_tent_stop_loss
#print axioms GreedyDiscrepancy.Circle.q1b_physical_tent_lower_tail
#print axioms GreedyDiscrepancy.Circle.q1b_physical_tent_upper
#print axioms GreedyDiscrepancy.Circle.q1b_physical_tent_append
#print axioms GreedyDiscrepancy.Circle.q1b_physical_tent_empty_box
#print axioms GreedyDiscrepancy.Circle.q1b_temporal_tent_lower_tail
#print axioms GreedyDiscrepancy.Circle.q1b_temporal_empty_box_tail
#print axioms GreedyDiscrepancy.Circle.q1b_box_energy_eq_zero_of_period
#print axioms GreedyDiscrepancy.Circle.q1b_binary_box_le
#print axioms GreedyDiscrepancy.Circle.q1b_near_window_box
#print axioms GreedyDiscrepancy.Circle.q1b_regular_mesh_average
#print axioms GreedyDiscrepancy.Circle.q1b_box_energy_of_node_chain
#print axioms GreedyDiscrepancy.Circle.q1b_log_chord_profile_le_half
#print axioms GreedyDiscrepancy.Circle.q1b_old_box_of_contact_nodes
#print axioms GreedyDiscrepancy.Circle.q1b_block_taylor_no_cusp
#print axioms GreedyDiscrepancy.Circle.q1b_old_contact_bracket
#print axioms GreedyDiscrepancy.Circle.q1b_temporal_trimmed_gap_bound
#print axioms GreedyDiscrepancy.Circle.q1b_matched_length_spec
#print axioms GreedyDiscrepancy.Circle.q1b_sharp_covered_from_box
#print axioms GreedyDiscrepancy.Circle.q1b_dyadic_grid_potential
#print axioms GreedyDiscrepancy.Circle.q1b_dyadic_grid_periodic_box
#print axioms GreedyDiscrepancy.Circle.q1b_no_cusp_from_open_segment
#print axioms GreedyDiscrepancy.Circle.q1b_old_contact_bracket_gap
#print axioms GreedyDiscrepancy.Circle.q1b_translated_grid_integral
#print axioms GreedyDiscrepancy.Circle.q1b_regular_mesh_jump_mean
