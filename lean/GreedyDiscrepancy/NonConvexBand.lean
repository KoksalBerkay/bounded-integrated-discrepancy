import GreedyDiscrepancy.NonConvexKernel
import GreedyDiscrepancy.NonConvexChord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The dyadic band estimate

If `R = −pot F xs` satisfies the one-sided secant bound with linear error, then on every grid the
squared second differences are controlled (`Cover.sum_sq_leL`). Averaging over translations of the
grid gives `∫ (D_N R)² ≤ 280 B² + 700 D²/N` (`integral_D2_sq_le`). Since `D_N` multiplies the
Fourier coefficients by `N (2cos(2πm/N) − 2)`, which is of size `≳ N` in the band `K ≤ m < 2K` for
`N = 8K`, Bessel's inequality bounds the energy of the points in that band (`band_energy_le`).
-/

namespace GreedyDiscrepancy
namespace Fourier

open Real Circle

lemma tser_periodic {A B : ℕ → ℝ} (t : ℝ) : tser A B (t + 1) = tser A B t := by
  unfold tser
  congr 1; funext k
  have h : om k * (t + 1) = om k * t + ((k : ℕ) + 1 : ℕ) * (2 * π) := by unfold om; push_cast; ring
  rw [h, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

lemma kser_periodic (c : ℕ → ℝ) (t : ℝ) : kser c (t + 1) = kser c t := tser_periodic t

lemma pot_periodic {f : ℝ → ℝ} (hf : ∀ u, f (u + 1) = f u) (xs : List ℝ) (t : ℝ) :
    pot f xs (t + 1) = pot f xs t := by
  unfold pot; congr 1; apply List.map_congr_left; intro x _
  rw [show t + 1 - x = (t - x) + 1 by ring, hf]

/-- The grid second difference in terms of a translated function. -/
lemma tx_shift (G : ℝ → ℝ) (N : ℕ) (hN : 1 ≤ N) (τ : ℝ) (i : ℕ) :
    Cover.tx (fun u => G (u + τ)) N i =
      (N : ℝ) * (G ((τ + i / N) + 1 / N) + G ((τ + i / N) - 1 / N) - 2 * G (τ + i / N)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  unfold Cover.tx Cover.sl
  push_cast
  have e1 : ((i : ℝ) + 1) / N - (i : ℝ) / N = 1 / N := by ring
  have e2 : (i : ℝ) / N - ((i : ℝ) - 1) / N = 1 / N := by ring
  rw [e1, e2, show ((i : ℝ) + 1) / N + τ = (τ + i / N) + 1 / N by ring,
    show ((i : ℝ) - 1) / N + τ = (τ + i / N) - 1 / N by ring,
    show (i : ℝ) / N + τ = τ + i / N by ring]
  field_simp
  ring

/-- **Averaging over translations of the grid.** -/
lemma integral_D2_sq_le {G : ℝ → ℝ} (hG : Continuous G) {N : ℕ} (hN : 1 ≤ N) {S : ℝ}
    (hS : ∀ τ : ℝ, ∑ i ∈ Finset.range N, (Cover.tx (fun u => G (u + τ)) N i) ^ 2 ≤ S) :
    ∫ t in (0 : ℝ)..1, ((N : ℝ) * (G (t + 1 / N) + G (t - 1 / N) - 2 * G t)) ^ 2 ≤ S / N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set g : ℝ → ℝ := fun t => ((N : ℝ) * (G (t + 1 / N) + G (t - 1 / N) - 2 * G t)) ^ 2 with hg
  have hgc : Continuous g := by
    simp only [hg]; fun_prop
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
    (f := g) (a := fun i : ℕ => (i : ℝ) / N) (n := N) (fun k _ => hgc.intervalIntegrable _ _)
  simp only [Nat.cast_zero, zero_div, div_self hN0.ne'] at hsplit
  rw [← hsplit]
  have hshift : ∀ i ∈ Finset.range N,
      ∫ x in ((i : ℕ) : ℝ) / N..(((i + 1 : ℕ)) : ℝ) / N, g x =
        ∫ τ in (0 : ℝ)..1 / N, g (τ + i / N) := by
    intro i _
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> push_cast <;> ring
  have hswap : ∑ i ∈ Finset.range N, ∫ τ in (0 : ℝ)..1 / N, g (τ + (i : ℝ) / N) =
      ∫ τ in (0 : ℝ)..1 / N, ∑ i ∈ Finset.range N, g (τ + (i : ℝ) / N) :=
    (intervalIntegral.integral_finsetSum
      (fun i _ => (hgc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)).symm
  rw [Finset.sum_congr rfl hshift, hswap]
  have hpt : ∀ τ, ∑ i ∈ Finset.range N, g (τ + i / N) ≤ S := by
    intro τ
    refine le_trans (le_of_eq ?_) (hS τ)
    apply Finset.sum_congr rfl
    intro i _
    rw [tx_shift G N hN τ i]
  calc
    _ ≤ ∫ τ in (0 : ℝ)..1 / N, S := by
      apply intervalIntegral.integral_mono_on (by positivity)
      · exact (continuous_finsetSum _ fun i _ =>
          hgc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
      · exact intervalIntegrable_const
      · intro τ _; exact hpt τ
    _ = S / N := by rw [intervalIntegral.integral_const]; simp; ring

variable {d c : ℕ → ℝ}

lemma summable_bdd_mul {u : ℕ → ℝ} (hu : Summable fun k => |u k|) (C : ℝ) {v : ℕ → ℝ}
    (hv : ∀ k, |v k| ≤ C) : Summable fun k => |u k * v k| := summable_mul_bdd hu hv

/-- `D_N` applied to the potential of a cosine-series kernel. -/
lemma D2_pot_kser (hd : Summable fun k => |d k|) (xs : List ℝ) (N : ℕ) (t : ℝ) :
    (N : ℝ) * (pot (kser d) xs (t + 1 / N) + pot (kser d) xs (t - 1 / N) - 2 * pot (kser d) xs t)
      = tser (fun k => (N : ℝ) * (2 * d k * CS k xs) * (2 * cos (om k * (1 / N)) - 2))
             (fun k => (N : ℝ) * (2 * d k * SN k xs) * (2 * cos (om k * (1 / N)) - 2)) t := by
  have hA := summable_mul_bdd (summable_two_mul hd) (fun k => abs_CS_le k xs)
  have hB := summable_mul_bdd (summable_two_mul hd) (fun k => abs_SN_le k xs)
  simp_rw [pot_kser hd xs]
  rw [tser_d2 hA hB]
  unfold tser
  rw [← tsum_mul_left]
  congr 1; funext k; ring

lemma sin_lower (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ π / 2) : 2 / π * x ≤ sin x := mul_le_sin h0 h1

lemma two_cos_sub_two (y : ℝ) : 2 * cos (2 * y) - 2 = -(4 * sin y ^ 2) := by
  have h1 := cos_two_mul y
  have h2 := sin_sq_add_cos_sq y
  linarith

/-- **Bessel on the band.** -/
lemma band_bessel (hd : Summable fun k => |d k|) (xs : List ℝ) {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D)
    (hR : HTBoundE (fun u => -pot (kser d) xs u) B D) (N : ℕ) (hN : 2 ≤ N) (T : Finset ℕ) :
    ∑ k ∈ T, 2 * (N : ℝ) ^ 2 * d k ^ 2 * (2 * cos (om k * (1 / N)) - 2) ^ 2 *
        (CS k xs ^ 2 + SN k xs ^ 2) ≤ (280 * N * B ^ 2 + 700 * D ^ 2) / N := by
  set R : ℝ → ℝ := fun u => -pot (kser d) xs u with hRdef
  have hkc : Continuous (kser d) := tser_continuous (summable_two_mul hd) (by simp)
  have hRc : Continuous R := (pot_continuous hkc xs).neg
  have hRper : ∀ u, R (u + 1) = R u := fun u => by
    simp only [hRdef]; rw [pot_periodic (kser_periodic d)]
  have hN1 : 1 ≤ N := by omega
  have hS : ∀ τ : ℝ, ∑ i ∈ Finset.range N, (Cover.tx (fun u => R (u + τ)) N i) ^ 2 ≤
      280 * N * B ^ 2 + 700 * D ^ 2 := by
    intro τ
    have hper' : ∀ u, R (u + 1 + τ) = R (u + τ) := fun u => by
      rw [show u + 1 + τ = (u + τ) + 1 by ring, hRper]
    have hL : Cover.HTBoundL (fun u => R (u + τ)) B D := by
      intro a t b h1 h2 h3 h4 h5
      have := hR (a + τ) (t + τ) (b + τ) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith)
      unfold Cover.sl at this ⊢
      rw [show b + τ - (t + τ) = b - t by ring, show t + τ - (a + τ) = t - a by ring,
        show b + τ - (a + τ) = b - a by ring] at this
      exact this
    exact Cover.sum_sq_leL hper' hL hB hD hN
  have hint := integral_D2_sq_le hRc hN1 hS
  have hA := summable_mul_bdd (summable_two_mul hd) (fun k => abs_CS_le k xs)
  have hB' := summable_mul_bdd (summable_two_mul hd) (fun k => abs_SN_le k xs)
  have hw : ∀ k, |(N : ℝ) * (2 * cos (om k * (1 / N)) - 2)| ≤ N * 4 := by
    intro k
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ N)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := neg_one_le_cos (om k * (1 / N)); have := cos_le_one (om k * (1 / N))
    rw [abs_le]; constructor <;> linarith
  have hA2 : Summable fun k => |(N : ℝ) * (2 * d k * CS k xs) * (2 * cos (om k * (1 / N)) - 2)| := by
    have := summable_mul_bdd hA hw
    refine this.congr (fun k => ?_); ring_nf
  have hB2 : Summable fun k => |(N : ℝ) * (2 * d k * SN k xs) * (2 * cos (om k * (1 / N)) - 2)| := by
    have := summable_mul_bdd hB' hw
    refine this.congr (fun k => ?_); ring_nf
  have hbes := bessel_tser hA2 hB2 T
  have hsq : ∫ t in (0 : ℝ)..1,
      tser (fun k => (N : ℝ) * (2 * d k * CS k xs) * (2 * cos (om k * (1 / N)) - 2))
        (fun k => (N : ℝ) * (2 * d k * SN k xs) * (2 * cos (om k * (1 / N)) - 2)) t ^ 2 =
      ∫ t in (0 : ℝ)..1, ((N : ℝ) * (R (t + 1 / N) + R (t - 1 / N) - 2 * R t)) ^ 2 := by
    congr 1; funext t
    rw [← D2_pot_kser hd xs N t]
    simp only [hRdef]; ring
  rw [hsq] at hbes
  refine le_trans (le_of_eq ?_) (hbes.trans hint)
  apply Finset.sum_congr rfl
  intro k _; ring

/-- **The band estimate.** For `N = 8K`, the energy of the frequencies `K ≤ m < 2K` is at most
`(b/(4a²)) (280 B² + 700 D²/N)`. -/
lemma band_energy_le (hd : Summable fun k => |d k|) (xs : List ℝ) {B D : ℝ} (hB : 0 < B)
    (hD : 0 ≤ D) (hR : HTBoundE (fun u => -pot (kser d) xs u) B D) {a b : ℝ} (ha : 0 < a)
    (hb0 : 0 ≤ b) (K : ℕ) (hK : 1 ≤ K)
    (hc_up : ∀ k, K ≤ k + 1 → k + 1 < 2 * K → c k ≤ b / ((k : ℝ) + 1) ^ 2)
    (hd_lo : ∀ k, K ≤ k + 1 → k + 1 < 2 * K → a / ((k : ℝ) + 1) ^ 2 ≤ d k) :
    ∑ k ∈ Finset.Ico (K - 1) (2 * K - 1), 2 * c k * (CS k xs ^ 2 + SN k xs ^ 2) ≤
      b / (4 * a ^ 2) * ((280 * (8 * K) * B ^ 2 + 700 * D ^ 2) / (8 * K)) := by
  have hb := band_bessel hd xs hB hD hR (8 * K) (by omega) (Finset.Ico (K - 1) (2 * K - 1))
  push_cast at hb
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hterm : ∀ k ∈ Finset.Ico (K - 1) (2 * K - 1),
      2 * c k * (CS k xs ^ 2 + SN k xs ^ 2) ≤ b / (4 * a ^ 2) *
        (2 * (8 * (K : ℝ)) ^ 2 * d k ^ 2 * (2 * cos (om k * (1 / (8 * K))) - 2) ^ 2 *
          (CS k xs ^ 2 + SN k xs ^ 2)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk1 : K ≤ k + 1 := by omega
    have hk2 : k + 1 < 2 * K := by omega
    have hm : (K : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hk1
    have hm2 : (k : ℝ) + 1 ≤ 2 * K := by have : k + 1 ≤ 2 * K := by omega
                                         exact_mod_cast this
    have hS0 : 0 ≤ CS k xs ^ 2 + SN k xs ^ 2 := by positivity
    -- the multiplier
    set y := π * ((k : ℝ) + 1) / (8 * K) with hy
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ π / 2 := by
      rw [hy, div_le_iff₀ (by positivity)]; nlinarith [pi_pos]
    have hθ : om k * (1 / (8 * K)) = 2 * y := by unfold om; rw [hy]; field_simp
    rw [hθ, two_cos_sub_two]
    have hs := sin_lower y hy0 hy1
    have hs' : 2 * ((k : ℝ) + 1) / (8 * K) ≤ sin y := by
      have : 2 / π * y = 2 * ((k : ℝ) + 1) / (8 * K) := by rw [hy]; field_simp
      linarith
    have hsy0 : 0 ≤ 2 * ((k : ℝ) + 1) / (8 * K) := by positivity
    have hsin2 : (2 * ((k : ℝ) + 1) / (8 * K)) ^ 2 ≤ sin y ^ 2 := pow_le_pow_left₀ hsy0 hs' 2
    have hdlo := hd_lo k hk1 hk2
    have hcup := hc_up k hk1 hk2
    have hm0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hd0 : 0 < d k := lt_of_lt_of_le (by positivity) hdlo
    -- 2 N² d² w² ≥ 8 a² / K²
    have hlow : 8 * a ^ 2 / (K : ℝ) ^ 2 ≤
        2 * (8 * (K : ℝ)) ^ 2 * d k ^ 2 * (-(4 * sin y ^ 2)) ^ 2 := by
      have hd2 : (a / ((k : ℝ) + 1) ^ 2) ^ 2 ≤ d k ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdlo 2
      have hs4 : (4 * (2 * ((k : ℝ) + 1) / (8 * K)) ^ 2) ^ 2 ≤ (4 * sin y ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have key : 8 * a ^ 2 / (K : ℝ) ^ 2 = 2 * (8 * (K : ℝ)) ^ 2 * (a / ((k : ℝ) + 1) ^ 2) ^ 2 *
          (4 * (2 * ((k : ℝ) + 1) / (8 * K)) ^ 2) ^ 2 := by
        field_simp; ring
      rw [key, neg_sq]
      apply mul_le_mul (mul_le_mul_of_nonneg_left hd2 (by positivity)) hs4 (by positivity)
        (by positivity)
    have hcK : 2 * c k ≤ 2 * b / (K : ℝ) ^ 2 := by
      have : b / ((k : ℝ) + 1) ^ 2 ≤ b / (K : ℝ) ^ 2 := by
        exact div_le_div_of_nonneg_left hb0 (by positivity) (pow_le_pow_left₀ hK0.le hm 2)
      calc 2 * c k ≤ 2 * (b / (K : ℝ) ^ 2) := by linarith [hcup.trans this]
        _ = 2 * b / (K : ℝ) ^ 2 := by ring
    have h2 : 2 * b / (K : ℝ) ^ 2 = b / (4 * a ^ 2) * (8 * a ^ 2 / (K : ℝ) ^ 2) := by
      field_simp; ring
    calc 2 * c k * (CS k xs ^ 2 + SN k xs ^ 2)
        ≤ b / (4 * a ^ 2) * (8 * a ^ 2 / (K : ℝ) ^ 2) * (CS k xs ^ 2 + SN k xs ^ 2) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_right hcK hS0
      _ ≤ _ := by
        have h3 := mul_le_mul_of_nonneg_right hlow hS0
        have h4 := mul_le_mul_of_nonneg_left h3
          (div_nonneg hb0 (by positivity) : (0 : ℝ) ≤ b / (4 * a ^ 2))
        calc b / (4 * a ^ 2) * (8 * a ^ 2 / (K : ℝ) ^ 2) * (CS k xs ^ 2 + SN k xs ^ 2)
            = b / (4 * a ^ 2) * (8 * a ^ 2 / (K : ℝ) ^ 2 * (CS k xs ^ 2 + SN k xs ^ 2)) := by ring
          _ ≤ _ := h4
          _ = _ := by ring
  calc _ ≤ ∑ k ∈ Finset.Ico (K - 1) (2 * K - 1), b / (4 * a ^ 2) *
        (2 * (8 * (K : ℝ)) ^ 2 * d k ^ 2 * (2 * cos (om k * (1 / (8 * K))) - 2) ^ 2 *
          (CS k xs ^ 2 + SN k xs ^ 2)) := Finset.sum_le_sum hterm
    _ = b / (4 * a ^ 2) * ∑ k ∈ Finset.Ico (K - 1) (2 * K - 1),
        (2 * (8 * (K : ℝ)) ^ 2 * d k ^ 2 * (2 * cos (om k * (1 / (8 * K))) - 2) ^ 2 *
          (CS k xs ^ 2 + SN k xs ^ 2)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (div_nonneg hb0 (by positivity))

end Fourier
end GreedyDiscrepancy
