import GreedyDiscrepancy.NonConvexExample
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Bernoulli energy as a sum over dyadic scales

For a list of points with exponential sums `S_k`, put
`h(s) = ∑_{k ≥ 1} s² sinc⁴(π k s) |S_k|²`. This is half the mean square of `T_s - n s`, where `T_s`
is the sum of tents of half-width `s` centred at the points. The Bernoulli energy is the sum of
`h` over the dyadic scales `s = 2^{-j-1}` (`scale_identity`). The proof is the telescoping identity
`∑_{i=1}^{L} 4^i sin⁴(x/2^i) = 4^L sin²(x/2^L) - sin² x` at `x = π k`, where `sin x = 0`.
-/

namespace GreedyDiscrepancy
namespace Fourier

open Real Circle Filter Topology

lemma sin_sq_two_mul' (y : ℝ) : sin (2 * y) ^ 2 = 4 * sin y ^ 2 - 4 * sin y ^ 4 := by
  rw [sin_two_mul]
  have h := cos_sq' y
  calc (2 * sin y * cos y) ^ 2 = 4 * sin y ^ 2 * cos y ^ 2 := by ring
    _ = 4 * sin y ^ 2 * (1 - sin y ^ 2) := by rw [h]
    _ = _ := by ring

/-- The telescoping identity. -/
lemma sum_four_pow_sin_four (x : ℝ) (L : ℕ) :
    ∑ i ∈ Finset.range L, (4 : ℝ) ^ (i + 1) * sin (x / 2 ^ (i + 1)) ^ 4 =
      (4 : ℝ) ^ L * sin (x / 2 ^ L) ^ 2 - sin x ^ 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    have e : x / 2 ^ L = 2 * (x / 2 ^ (L + 1)) := by
      rw [pow_succ]; field_simp
    rw [e, sin_sq_two_mul']
    ring

lemma sin_eq_mul_sinc (y : ℝ) : sin y = y * sinc y := by
  by_cases h : y = 0
  · simp [h]
  · rw [sinc_of_ne_zero h]; field_simp

lemma tendsto_four_pow_sin_sq (x : ℝ) :
    Tendsto (fun L : ℕ => (4 : ℝ) ^ L * sin (x / 2 ^ L) ^ 2) atTop (𝓝 (x ^ 2)) := by
  have h0 : Tendsto (fun L : ℕ => x / 2 ^ L) atTop (𝓝 0) := by
    have : Tendsto (fun L : ℕ => x * (1 / 2 : ℝ) ^ L) atTop (𝓝 (x * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul x
    rw [mul_zero] at this
    refine this.congr (fun L => ?_)
    rw [one_div, inv_pow, div_eq_mul_inv]
  have hs : Tendsto (fun L : ℕ => sinc (x / 2 ^ L)) atTop (𝓝 1) := by
    have := (continuous_sinc.tendsto 0).comp h0
    rwa [sinc_zero] at this
  have h1 : Tendsto (fun L : ℕ => x ^ 2 * sinc (x / 2 ^ L) ^ 2) atTop (𝓝 (x ^ 2 * 1 ^ 2)) :=
    (hs.pow 2).const_mul _
  rw [one_pow, mul_one] at h1
  refine h1.congr (fun L => ?_)
  rw [sin_eq_mul_sinc (x / 2 ^ L)]
  have h2 : (2 : ℝ) ^ L ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ L = ((2 : ℝ) ^ L) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4]; field_simp

/-- `∑_{i ≥ 1} 4^i sin⁴(x/2^i) = x² - sin² x`. -/
lemma hasSum_four_pow_sin_four (x : ℝ) :
    HasSum (fun i : ℕ => (4 : ℝ) ^ (i + 1) * sin (x / 2 ^ (i + 1)) ^ 4) (x ^ 2 - sin x ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity)]
  simp_rw [sum_four_pow_sin_four]
  exact (tendsto_four_pow_sin_sq x).sub_const _

/-- The weight of mode `k` (frequency `k+1`) at scale `s`. -/
noncomputable def tentW (s : ℝ) (k : ℕ) : ℝ := s ^ 2 * sinc (π * ((k : ℝ) + 1) * s) ^ 4

/-- The dyadic scales `2^{-j-1}`. -/
noncomputable def dyScale (j : ℕ) : ℝ := 1 / 2 ^ (j + 1)

lemma tentW_dyScale (j k : ℕ) :
    tentW (dyScale j) k =
      (4 : ℝ) ^ (j + 1) * sin (π * ((k : ℝ) + 1) / 2 ^ (j + 1)) ^ 4 / (π * ((k : ℝ) + 1)) ^ 4 := by
  unfold tentW dyScale
  have hX : π * ((k : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
  have harg : π * ((k : ℝ) + 1) * (1 / 2 ^ (j + 1)) = π * ((k : ℝ) + 1) / 2 ^ (j + 1) := by ring
  rw [harg, sinc_of_ne_zero (div_ne_zero hX h2)]
  have h4 : (4 : ℝ) ^ (j + 1) = ((2 : ℝ) ^ (j + 1)) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4]; field_simp

lemma tentW_nonneg (s : ℝ) (k : ℕ) : 0 ≤ tentW s k := by
  unfold tentW
  refine mul_nonneg (sq_nonneg _) ?_
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact sq_nonneg _

/-- **The weights over dyadic scales sum to the Bernoulli weight.** -/
lemma hasSum_tentW (k : ℕ) : HasSum (fun j => tentW (dyScale j) k) (2 * cB2 k) := by
  set X := π * ((k : ℝ) + 1) with hX
  have hXpos : 0 < X := by positivity
  have hsin : sin X = 0 := by
    have := sin_nat_mul_pi (k + 1); rw [hX]; push_cast at this ⊢; rw [mul_comm]; exact this
  have h := (hasSum_four_pow_sin_four X).div_const (X ^ 4)
  rw [hsin] at h
  have e1 : (fun j => tentW (dyScale j) k) =
      fun i : ℕ => (4 : ℝ) ^ (i + 1) * sin (X / 2 ^ (i + 1)) ^ 4 / X ^ 4 := by
    funext j; rw [tentW_dyScale, ← hX]
  have e2 : 2 * cB2 k = (X ^ 2 - 0 ^ 2) / X ^ 4 := by
    unfold cB2; rw [hX]; field_simp; ring
  rw [e1, e2]; exact h

/-- The scale-`s` energy `h(s) = ∑_k s² sinc⁴(π(k+1)s) |S_{k+1}|²`. -/
noncomputable def hScale (s : ℝ) (xs : List ℝ) : ℝ :=
  ∑' k, tentW s k * (CS k xs ^ 2 + SN k xs ^ 2)

lemma summable_cB2 : Summable fun k => |cB2 k| := by
  have : ∀ k, cB2 k ≤ 1 / (2 * π ^ 2) / ((k : ℝ) + 1) ^ 2 := fun k => by unfold cB2; rw [div_div]
  exact summable_c_of_le this (fun k => by unfold cB2; positivity)

/-- **Scale identity.** The Bernoulli energy is the sum of the dyadic scale energies. -/
theorem scale_identity (xs : List ℝ) :
    HasSum (fun j => hScale (dyScale j) xs) (energyF B2 xs) := by
  set A : ℕ → ℝ := fun k => CS k xs ^ 2 + SN k xs ^ 2 with hA
  have hA0 : ∀ k, 0 ≤ A k := fun k => by positivity
  set f : ℕ × ℕ → ℝ := fun p => tentW (dyScale p.1) p.2 * A p.2 with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => mul_nonneg (tentW_nonneg _ _) (hA0 _)
  -- fibres over k
  have hfib : ∀ k, HasSum (fun j => f (j, k)) (2 * cB2 k * A k) :=
    fun k => (hasSum_tentW k).mul_right (A k)
  have hE : energyF B2 xs = ∑' k, 2 * cB2 k * A k := by
    have : (B2 : ℝ → ℝ) = kser cB2 := funext fun t => (kser_B2 t).symm
    rw [this, energy_kser summable_cB2]
  have hsumE : Summable fun k => 2 * cB2 k * A k :=
    summable_termE summable_cB2 (fun k => by unfold cB2; positivity) xs
  -- the swapped family, indexed by (k, j)
  set g : ℕ × ℕ → ℝ := fun p => f (p.2, p.1) with hg
  have hg0 : 0 ≤ g := fun p => hf0 _
  have hgs : Summable g := by
    rw [summable_prod_of_nonneg hg0]
    refine ⟨fun k => (hfib k).summable, ?_⟩
    exact hsumE.congr (fun k => ((hfib k).tsum_eq).symm)
  set T := ∑' p, g p
  have hgT : HasSum g T := hgs.hasSum
  have hT : T = ∑' k, 2 * cB2 k * A k := (hgT.prod_fiberwise (fun k => hfib k)).tsum_eq.symm
  have hfT : HasSum f T := by
    have : HasSum (f ∘ (Equiv.prodComm ℕ ℕ)) T := hgT
    exact (Equiv.prodComm ℕ ℕ).hasSum_iff.mp this
  rw [hE, ← hT]
  exact hfT.prod_fiberwise (fun j => (hfT.summable.prod_factor j).hasSum)

lemma tentW_le_sq (s : ℝ) (k : ℕ) : tentW s k ≤ s ^ 2 := by
  unfold tentW
  have h := abs_sinc_le_one (π * ((k : ℝ) + 1) * s)
  have h4 : sinc (π * ((k : ℝ) + 1) * s) ^ 4 ≤ 1 := by
    have : sinc (π * ((k : ℝ) + 1) * s) ^ 4 = |sinc (π * ((k : ℝ) + 1) * s)| ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    rw [this]; exact pow_le_one₀ (abs_nonneg _) h
  nlinarith [sq_nonneg s]

lemma summable_tentW_dy (j : ℕ) : Summable fun k => tentW (dyScale j) k := by
  refine Summable.of_nonneg_of_le (fun k => tentW_nonneg _ k) (fun k => ?_)
    ((summable_cB2.of_abs).mul_left (2 * 4 ^ (j + 1)))
  have h := hasSum_tentW k
  have hle : tentW (dyScale j) k ≤ 2 * cB2 k :=
    h.summable.le_tsum j (fun i _ => tentW_nonneg _ k) |>.trans_eq h.tsum_eq
  have hc : 0 ≤ cB2 k := by unfold cB2; positivity
  have : (1 : ℝ) ≤ 4 ^ (j + 1) := one_le_pow₀ (by norm_num)
  nlinarith

/-- **Scale energy increment.** For any new point `x`, the scale energy grows by the self term plus
twice the scale potential at `x`. -/
theorem hScale_cons (j : ℕ) (x : ℝ) (ys : List ℝ) :
    hScale (dyScale j) (x :: ys) = hScale (dyScale j) ys + (∑' k, tentW (dyScale j) k) +
      2 * ∑' k, tentW (dyScale j) k * (CS k ys * cos (om k * x) + SN k ys * sin (om k * x)) := by
  unfold hScale
  have hw := summable_tentW_dy j
  have hA : Summable fun k => tentW (dyScale j) k * (CS k ys ^ 2 + SN k ys ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (tentW_nonneg _ k) (by positivity))
      (fun k => ?_) (hw.mul_left (2 * (ys.length : ℝ) ^ 2))
    have h1 : CS k ys ^ 2 ≤ (ys.length : ℝ) ^ 2 := by
      have := abs_CS_le k ys; nlinarith [abs_nonneg (CS k ys), sq_abs (CS k ys)]
    have h2 : SN k ys ^ 2 ≤ (ys.length : ℝ) ^ 2 := by
      have := abs_SN_le k ys; nlinarith [abs_nonneg (SN k ys), sq_abs (SN k ys)]
    have := tentW_nonneg (dyScale j) k; nlinarith
  have hB : Summable fun k => tentW (dyScale j) k * (CS k ys * cos (om k * x) + SN k ys * sin (om k * x)) := by
    refine Summable.of_norm_bounded (hw.mul_left (2 * (ys.length : ℝ))) (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tentW_nonneg _ k)]
    have h1 := abs_CS_le k ys; have h2 := abs_SN_le k ys
    have : |CS k ys * cos (om k * x) + SN k ys * sin (om k * x)| ≤ 2 * ys.length := by
      calc _ ≤ |CS k ys| * |cos (om k * x)| + |SN k ys| * |sin (om k * x)| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |CS k ys| * 1 + |SN k ys| * 1 := by
            gcongr; exact abs_cos_le_one _; exact abs_sin_le_one _
        _ ≤ 2 * ys.length := by linarith
    have := tentW_nonneg (dyScale j) k; nlinarith
  have e : ∀ k, tentW (dyScale j) k * (CS k (x :: ys) ^ 2 + SN k (x :: ys) ^ 2) =
      tentW (dyScale j) k * (CS k ys ^ 2 + SN k ys ^ 2) + tentW (dyScale j) k +
        2 * (tentW (dyScale j) k * (CS k ys * cos (om k * x) + SN k ys * sin (om k * x))) := by
    intro k; rw [CS_cons, SN_cons]; have := sin_sq_add_cos_sq (om k * x)
    linear_combination tentW (dyScale j) k * this
  simp_rw [e]
  rw [Summable.tsum_add (hA.add hw) (hB.mul_left 2), Summable.tsum_add hA hw, tsum_mul_left]

end Fourier
end GreedyDiscrepancy
