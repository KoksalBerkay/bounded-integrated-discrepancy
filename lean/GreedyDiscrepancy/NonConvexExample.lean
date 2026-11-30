import GreedyDiscrepancy.NonConvexMain
import Mathlib.NumberTheory.ZetaValues

/-!
# A non-convex example: `B₂ + 2λ cos(2πx)`

`B₂` is the cosine series with coefficients `1/(2π²(k+1)²)` (`kser_B2`, from Mathlib's Fourier
series of Bernoulli polynomials). Hence `B₂ + 2λ cos(2π·)` with `λ ≥ 0` satisfies the hypotheses of
`nc_energy_log` with `F = B₂` and `p = 2λ cos(2π·)` (`ncKernel_B2_cos`). For `λ > 1/(4π²)` this
kernel is not convex near `0`.
-/

namespace GreedyDiscrepancy
namespace Fourier

open Real Circle

/-- The cosine coefficients of `B₂`. -/
noncomputable def cB2 (k : ℕ) : ℝ := 1 / (2 * π ^ 2 * ((k : ℝ) + 1) ^ 2)

lemma kser_B2 (t : ℝ) : kser cB2 t = B2 t := by
  set x := Int.fract t with hxdef
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  set g : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ (2 * 1) * Real.cos (2 * π * n * x) with hg
  have hval : (-1 : ℝ) ^ (1 + 1) * (2 * π) ^ (2 * 1) / 2 / ((2 * 1).factorial : ℝ) *
      (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval x = π ^ 2 * B2 t := by
    have hb : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval x =
        x ^ 2 - x + 6⁻¹ := bernoulliFun_two x
    rw [hb]
    unfold B2
    rw [← hxdef]
    have hf : (((2 * 1).factorial : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hf]; ring
  rw [hval] at h
  have hshift := h.summable.tsum_eq_zero_add
  rw [h.tsum_eq] at hshift
  have hg0 : g 0 = 0 := by simp [hg]
  rw [hg0, zero_add] at hshift
  unfold kser tser
  have hterm : ∀ k : ℕ, 2 * cB2 k * cos (om k * t) + 0 * sin (om k * t) = g (k + 1) / π ^ 2 := by
    intro k
    have hper : cos (om k * t) = cos (2 * π * ((k + 1 : ℕ) : ℝ) * x) := by
      have ht : t = x + (⌊t⌋ : ℝ) := by rw [hxdef]; exact (Int.fract_add_floor t).symm
      rw [ht]
      have : om k * (x + (⌊t⌋ : ℝ)) =
          2 * π * ((k + 1 : ℕ) : ℝ) * x + (((k + 1 : ℕ) : ℤ) * ⌊t⌋ : ℤ) * (2 * π) := by
        unfold om; push_cast; ring
      rw [this, cos_add_int_mul_two_pi]
    rw [hper]
    simp only [hg, cB2]
    have hπ : π ≠ 0 := pi_ne_zero
    push_cast
    field_simp
    ring
  simp_rw [hterm]
  rw [tsum_div_const, ← hshift]
  field_simp

/-- `B₂ + 2λ cos(2π·)` as a cosine series. -/
noncomputable def cB2cos (lam : ℝ) (k : ℕ) : ℝ := cB2 k + if k = 0 then lam else 0

/-- **The non-convex example satisfies the hypotheses of the main theorem.** -/
lemma ncKernel_B2_cos {lam : ℝ} (hlam : 0 ≤ lam) :
    NCKernel (1 / (2 * π ^ 2)) (1 / (2 * π ^ 2) + lam) 1 1 (cB2cos lam)
      (fun k => if k = 0 then lam else 0) where
  ha := by positivity
  hlo := by
    intro k
    unfold cB2cos cB2
    have : 1 / (2 * π ^ 2) / ((k : ℝ) + 1) ^ 2 = 1 / (2 * π ^ 2 * ((k : ℝ) + 1) ^ 2) := by
      rw [div_div]
    split_ifs <;> linarith
  hup := by
    intro k
    unfold cB2cos cB2
    have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have := Nat.cast_nonneg (α := ℝ) k; nlinarith
    have e : 1 / (2 * π ^ 2 * ((k : ℝ) + 1) ^ 2) = 1 / (2 * π ^ 2) / ((k : ℝ) + 1) ^ 2 := by
      rw [div_div]
    split_ifs with h
    · subst h; simp
    · rw [e, add_zero]
      exact div_le_div_of_nonneg_right (by linarith [hlam]) (by positivity)
  hq := by intro k hk; simp [show k ≠ 0 by omega]
  hF := by
    have : (kser fun k => cB2cos lam k - (if k = 0 then lam else 0)) = B2 := by
      funext t
      have e : (fun k => cB2cos lam k - (if k = 0 then lam else 0)) = cB2 := by
        funext k; unfold cB2cos; ring
      rw [e, kser_B2]
    rw [this]; exact B2_kernel

/-- **Logarithmic energy for the non-convex kernel `B₂ + 2λ cos(2π·)`.** -/
theorem B2_cos_energy_log {lam : ℝ} (hlam : 0 ≤ lam) {init xs : List ℝ}
    (hxs : GreedyFrom (kser (cB2cos lam)) init xs) :
    energyF (kser (cB2cos lam)) xs ≤
      ncM (1 / (2 * π ^ 2)) (1 / (2 * π ^ 2) + lam) 1 (cB2cos lam)
        (fun k => if k = 0 then lam else 0) 1 init.length xs.length :=
  nc_energy_log (ncKernel_B2_cos hlam) hxs

lemma kser_B2cos (lam t : ℝ) : kser (cB2cos lam) t = B2 t + 2 * lam * cos (2 * π * t) := by
  have hc : Summable fun k => |cB2 k| := by
    have : ∀ k, cB2 k ≤ 1 / (2 * π ^ 2) / ((k : ℝ) + 1) ^ 2 := fun k => by
      unfold cB2; rw [div_div]
    exact summable_c_of_le this (fun k => by unfold cB2; positivity)
  have hq : Summable fun k => |(if k = 0 then lam else 0 : ℝ)| := summable_finite 1 (fun k hk => by
    simp [show k ≠ 0 by omega])
  have hsplit := kser_add_sub (c := cB2cos lam) (q := fun k => if k = 0 then lam else 0)
    (by
      refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) (hc.add hq)
      unfold cB2cos; exact abs_add_le _ _) hq t
  rw [hsplit]
  have e : (fun k => cB2cos lam k - (if k = 0 then lam else 0)) = cB2 := by
    funext k; unfold cB2cos; ring
  rw [e, kser_B2]
  congr 1
  unfold kser tser
  rw [tsum_eq_single 0]
  · simp [om]
  · intro k hk; simp [hk]

end Fourier
end GreedyDiscrepancy
