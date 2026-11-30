import GreedyDiscrepancy.NonConvexExample
import GreedyDiscrepancy.CircleChordal
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The chordal kernel has logarithmic energy

The mean-zero chordal kernel `chordK + 4/π = -2|sin(π·)| + 4/π` is the cosine series with
coefficients `4/(π(4m²-1))`, `m ≥ 1` (`kser_chord`). These lie between `1/(πm²)` and
`4/(3πm²)`, and the kernel is convex with endpoint slopes `2π`. So the main theorem of the
non-convex part applies with no polynomial part: greedy sequences for the sum of chordal distances
have energy `O(log n)` from any initial list (`chord_energy_log`), although the curvature
`2π² sin(πx)` of the kernel vanishes at the endpoints.
-/

namespace GreedyDiscrepancy
namespace Fourier

open Real Circle

local notation "𝕌" => UnitAddCircle

/-- The Fourier coefficients of `sin(πx)` on `[0,1]`. -/
noncomputable def sCo (n : ℤ) : ℝ := -2 / (π * (4 * (n : ℝ) ^ 2 - 1))

lemma four_sq_sub_one_ne (n : ℤ) : (4 * (n : ℝ) ^ 2 - 1) ≠ 0 := by
  intro h
  have h' : (4 * n ^ 2 - 1 : ℤ) = 0 := by exact_mod_cast h
  have : (4 * n ^ 2 - 1 : ℤ) % 4 = 3 := by
    have e : (4 * n ^ 2 - 1 : ℤ) = 4 * (n ^ 2 - 1) + 3 := by ring
    rw [e]; omega
  rw [h'] at this; norm_num at this

lemma hasDerivAt_sinpi (x : ℝ) :
    HasDerivAt (fun y : ℝ => ((Real.sin (π * y) : ℝ) : ℂ)) (((Real.cos (π * x) * π : ℝ)) : ℂ) x := by
  have h := ((hasDerivAt_id x).const_mul π).sin
  simp only [id, mul_one] at h
  exact h.ofReal_comp

lemma hasDerivAt_cospi (x : ℝ) :
    HasDerivAt (fun y : ℝ => ((Real.cos (π * y) : ℝ) : ℂ)) (((-Real.sin (π * x) * π : ℝ)) : ℂ) x := by
  have h := ((hasDerivAt_id x).const_mul π).cos
  simp only [id, mul_one] at h
  have h2 := h.ofReal_comp
  convert h2 using 2

lemma sinCoeff_eq (n : ℤ) :
    fourierCoeffOn zero_lt_one (fun y : ℝ => ((Real.sin (π * y) : ℝ) : ℂ)) n = (sCo n : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul, sub_zero, div_one]
    rw [intervalIntegral.integral_ofReal]
    have hI : ∫ x in (0 : ℝ)..1, Real.sin (π * x) = 2 / π := by
      rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) pi_ne_zero, integral_sin]
      simp; ring
    rw [hI, sCo]; push_cast; field_simp; ring
  · set S := fourierCoeffOn zero_lt_one (fun y : ℝ => ((Real.sin (π * y) : ℝ) : ℂ)) n with hS
    set C := fourierCoeffOn zero_lt_one (fun y : ℝ => ((Real.cos (π * y) : ℝ) : ℂ)) n with hC
    have e1 : S = 1 / (-2 * π * Complex.I * n) * (-(π * C)) := by
      rw [hS, fourierCoeffOn_of_hasDerivAt zero_lt_one hn (fun x _ => hasDerivAt_sinpi x)
        ((by fun_prop : Continuous fun x : ℝ =>
          ((Real.cos (π * x) * π : ℝ) : ℂ)).intervalIntegrable _ _)]
      have hc : (fun x : ℝ => ((Real.cos (π * x) * π : ℝ) : ℂ)) =
          fun x => (π : ℂ) * ((Real.cos (π * x) : ℝ) : ℂ) := by
        funext x; push_cast; ring
      rw [hc, fourierCoeffOn.const_mul, QuotientAddGroup.mk_zero, fourier_eval_zero, ← hC]
      simp only [mul_one, mul_zero, Real.sin_pi, Real.sin_zero, Complex.ofReal_zero, sub_self,
        sub_zero, zero_sub, Complex.ofReal_one, one_mul]
    have e2 : C = 1 / (-2 * π * Complex.I * n) * (-2 + π * S) := by
      rw [hC, fourierCoeffOn_of_hasDerivAt zero_lt_one hn (fun x _ => hasDerivAt_cospi x)
        ((by fun_prop : Continuous fun x : ℝ =>
          ((-Real.sin (π * x) * π : ℝ) : ℂ)).intervalIntegrable _ _)]
      have hc : (fun x : ℝ => ((-Real.sin (π * x) * π : ℝ) : ℂ)) =
          fun x => (-π : ℂ) * ((Real.sin (π * x) : ℝ) : ℂ) := by
        funext x; push_cast; ring
      rw [hc, fourierCoeffOn.const_mul, QuotientAddGroup.mk_zero, fourier_eval_zero, ← hS]
      simp only [mul_one, mul_zero, Real.cos_zero, Real.cos_pi, one_mul]
      push_cast; ring
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hq : (4 * (n : ℂ) ^ 2 - 1) ≠ 0 := by
      have := four_sq_sub_one_ne n
      intro h; apply this; exact_mod_cast h
    rw [e2] at e1
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    have hd : (-2 * (π : ℂ) * Complex.I * n) ≠ 0 := by
      have : Complex.I ≠ 0 := Complex.I_ne_zero
      have h2 : (-2 : ℂ) ≠ 0 := by norm_num
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hπ) this) hn'
    have key : S * (-2 * (π : ℂ) * Complex.I * n) ^ 2 = -(π * (-2 + π * S)) := by
      conv_lhs => rw [e1]
      field_simp
    have hd2 : (-2 * (π : ℂ) * Complex.I * n) ^ 2 = -4 * π ^ 2 * n ^ 2 := by
      linear_combination (4 * (π : ℂ) ^ 2 * n ^ 2) * hI
    unfold sCo; push_cast
    rw [eq_div_iff (mul_ne_zero hπ hq)]
    apply mul_left_cancel₀ hπ
    linear_combination (-1 : ℂ) * key + S * hd2

lemma sCo_neg (n : ℤ) : sCo (-n) = sCo n := by unfold sCo; push_cast; ring

lemma sCo_summable : Summable sCo := by
  have hg : Summable fun n : ℤ => |1 / (n : ℝ) ^ 2| := by
    rw [summable_abs_iff]; exact Real.summable_one_div_int_pow.mpr one_lt_two
  refine Summable.of_norm_bounded_eventually hg ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ n ^ 2 := by nlinarith [sq_nonneg n, Int.one_le_abs hn, sq_abs n]
    exact_mod_cast this
  have hpos : 0 < π * (4 * (n : ℝ) ^ 2 - 1) := by nlinarith [pi_pos]
  rw [Real.norm_eq_abs, sCo, abs_div, abs_of_pos hpos, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ) ^ 2)]
  rw [div_le_div_iff₀ hpos (by positivity)]
  norm_num
  nlinarith [pi_gt_three]

lemma sinpi_hasSum {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun n : ℤ => (sCo n : ℂ) * fourier n (y : 𝕌)) ((Real.sin (π * y) : ℝ) : ℂ) := by
  set g : ℝ → ℂ := fun x => ((Real.sin (π * x) : ℝ) : ℂ) with hg
  have hcont : Continuous (AddCircle.liftIco 1 0 g) :=
    AddCircle.liftIco_zero_continuous (by simp [hg])
      (by fun_prop : Continuous g).continuousOn
  let P : C(𝕌, ℂ) := ⟨AddCircle.liftIco 1 0 g, hcont⟩
  have hco : ∀ n, fourierCoeff P n = (sCo n : ℂ) := by
    intro n
    rw [ContinuousMap.coe_mk, fourierCoeff_liftIco_eq]
    simpa only [zero_add] using! sinCoeff_eq n
  have hsum : Summable (fourierCoeff P) :=
    (Complex.summable_ofReal.mpr sCo_summable).congr fun n => (hco n).symm
  have h := has_pointwise_sum_fourier_series_of_summable hsum (y : 𝕌)
  simp_rw [hco, smul_eq_mul] at h
  convert h using 1
  rw [ContinuousMap.coe_mk, AddCircle.liftIco_coe_apply (show y ∈ Set.Ico 0 (0 + 1) by rwa [zero_add])]

lemma sinpi_cos_series {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun k : ℕ => sCo ((k : ℤ) + 1) * (2 * Real.cos (om k * y)))
      (Real.sin (π * y) - 2 / π) := by
  have h := (sinpi_hasSum hy).nat_add_neg
  have hF : ∀ m : ℕ, (sCo (m : ℤ) : ℂ) * fourier (m : ℤ) (y : 𝕌) +
      (sCo (-(m : ℤ)) : ℂ) * fourier (-(m : ℤ)) (y : 𝕌) =
      ((sCo m * (2 * Real.cos (2 * π * m * y)) : ℝ) : ℂ) := by
    intro m
    rw [sCo_neg, fourier_coe_apply, fourier_coe_apply, ← mul_add]
    push_cast
    rw [Complex.two_cos]
    congr 2
    · congr 1; ring
    · congr 1; ring
  simp_rw [hF, fourier_zero, mul_one] at h
  have h0 : ((Real.sin (π * y) : ℝ) : ℂ) + (sCo ((0 : ℕ) : ℤ) : ℂ) =
      ((Real.sin (π * y) + 2 / π : ℝ) : ℂ) := by
    unfold sCo; push_cast; field_simp; ring
  rw [show ((0 : ℕ) : ℤ) = 0 from rfl] at h0
  rw [h0, Complex.hasSum_ofReal] at h
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_mul,
    Real.cos_zero] at h1
  have e : Real.sin (π * y) + 2 / π - sCo 0 * (2 * 1) = Real.sin (π * y) - 2 / π := by
    unfold sCo; push_cast; field_simp; ring
  rw [e] at h1
  have hfun : (fun k : ℕ => sCo ((k : ℤ) + 1) * (2 * Real.cos (om k * y))) =
      fun n : ℕ => sCo (((n + 1 : ℕ) : ℤ)) * (2 * Real.cos (2 * π * ((n + 1 : ℕ) : ℝ) * y)) := by
    funext n
    rw [show om n * y = 2 * π * ((n + 1 : ℕ) : ℝ) * y by unfold om; push_cast; ring]
    push_cast; ring_nf
  rw [hfun]; exact h1

/-- The cosine coefficients of the mean-zero chordal kernel. -/
noncomputable def cCh (k : ℕ) : ℝ := 4 / (π * (4 * ((k : ℝ) + 1) ^ 2 - 1))

lemma kser_chord (t : ℝ) : kser cCh t = chordK t + 4 / π := by
  set y := Int.fract t with hydef
  have hy : y ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  have ht : t = y + (⌊t⌋ : ℝ) := by rw [hydef]; exact (Int.fract_add_floor t).symm
  have hper : ∀ k, cos (om k * t) = cos (om k * y) := by
    intro k
    rw [ht]
    have : om k * (y + (⌊t⌋ : ℝ)) = om k * y + (((k + 1 : ℕ) : ℤ) * ⌊t⌋ : ℤ) * (2 * π) := by
      unfold om; push_cast; ring
    rw [this, cos_add_int_mul_two_pi]
  have hchord : chordK t = -(2 * Real.sin (π * y)) := by
    unfold chordK
    have hs : 0 ≤ Real.sin (π * y) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos, hy.1])
        (by nlinarith [pi_pos, hy.2])
    rw [ht, show π * (y + (⌊t⌋ : ℝ)) = π * y + (⌊t⌋ : ℝ) * π by ring, sin_add_int_mul_pi, abs_mul,
      abs_of_nonneg hs]
    simp [abs_zpow]
  have hs := ((sinpi_cos_series hy).mul_left (-2)).tsum_eq
  unfold kser tser
  rw [hchord]
  have hterm : ∀ k : ℕ, 2 * cCh k * cos (om k * t) + 0 * sin (om k * t) =
      -2 * (sCo ((k : ℤ) + 1) * (2 * Real.cos (om k * y))) := by
    intro k
    rw [hper]
    unfold cCh sCo
    push_cast
    have hp : (0 : ℝ) < π * (4 * ((k : ℝ) + 1) ^ 2 - 1) := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [pi_pos]
    field_simp
    ring
  simp_rw [hterm]
  rw [hs]
  ring

lemma chordShift_kernel : Kernel (fun t => chordK t + 4 / π) (2 * π) where
  periodic u := by simp only [chordK_kernel.periodic u]
  convex := chordK_kernel.convex.add_const _
  slope0 w h0 h1 := by have := chordK_kernel.slope0 w h0 h1; linarith
  slope1 w h0 h1 := by have := chordK_kernel.slope1 w h0 h1; linarith

lemma ncKernel_chord : NCKernel (1 / π) (4 / (3 * π)) (2 * π) 0 cCh (fun _ => 0) where
  ha := by positivity
  hlo := by
    intro k
    have hk : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith
    have hp : (0 : ℝ) < π * (4 * ((k : ℝ) + 1) ^ 2 - 1) := by nlinarith [pi_pos]
    unfold cCh
    rw [div_div, div_le_div_iff₀ (by positivity) hp]
    nlinarith [pi_pos]
  hup := by
    intro k
    have hk : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith
    have hp : (0 : ℝ) < π * (4 * ((k : ℝ) + 1) ^ 2 - 1) := by nlinarith [pi_pos]
    unfold cCh
    rw [div_div, div_le_div_iff₀ hp (by positivity)]
    nlinarith [pi_pos]
  hq := fun _ _ => rfl
  hF := by
    have e : (kser fun k => cCh k - (fun _ : ℕ => (0 : ℝ)) k) = fun t => chordK t + 4 / π := by
      funext t; simp only [sub_zero]; exact kser_chord t
    rw [e]; exact chordShift_kernel

/-- **Logarithmic energy for sums of chordal distances.** Greedy sequences for the mean-zero
chordal kernel `-|2 sin(π·)| + 4/π`, started from any list, have energy `O(log n)`. -/
theorem chord_energy_log {init xs : List ℝ}
    (hxs : GreedyFrom (fun t => chordK t + 4 / π) init xs) :
    energyF (fun t => chordK t + 4 / π) xs ≤
      ncM (1 / π) (4 / (3 * π)) (2 * π) cCh (fun _ => 0) 0 init.length xs.length := by
  have hk : kser cCh = fun t => chordK t + 4 / π := funext kser_chord
  rw [← hk] at hxs ⊢
  exact nc_energy_log ncKernel_chord hxs

/-- The potential of the mean-zero chordal kernel is `O(√log n)`. -/
theorem chord_pot_log {init xs : List ℝ}
    (hxs : GreedyFrom (fun t => chordK t + 4 / π) init xs) (t : ℝ) :
    |pot (fun t => chordK t + 4 / π) xs t| ≤ Real.sqrt (ncF0 cCh *
      ncM (1 / π) (4 / (3 * π)) (2 * π) cCh (fun _ => 0) 0 init.length xs.length) := by
  have hk : kser cCh = fun t => chordK t + 4 / π := funext kser_chord
  rw [← hk] at hxs ⊢
  exact nc_pot_log ncKernel_chord hxs t

end Fourier
end GreedyDiscrepancy
