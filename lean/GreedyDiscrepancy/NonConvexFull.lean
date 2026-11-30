import GreedyDiscrepancy.NonConvexCounter
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A power bound for the full two-sided class

For every kernel `f = ∑ 2 c_k cos(2π(k+1)t)` with `a/(k+1)² ≤ c_k ≤ b/(k+1)²` (no convexity), every
greedy sequence from any initial list has energy `O(n^{3/4} log n)`.

At a greedy point the potential lies below its Fejér average (`fejer_step`). So the energy that the
Fejér multiplier `v_k = (M-k)/(M+1)` removes grows by at most `R₀ = ∑ 2c_k (1 - v_k)` per step
(`resid_cons`), while the remaining low modes are controlled by the depth of the minimum at every
step where the energy grows.
-/

namespace GreedyDiscrepancy
namespace Fourier

open Real Circle

variable {c : ℕ → ℝ}

lemma int_pot_cos (hc : Summable fun k => |c k|) (ys : List ℝ) (ρ : ℝ) (k : ℕ) :
    ∫ t in (0 : ℝ)..1, (pot (kser c) ys t + ρ) * cos (om k * t) = c k * CS k ys := by
  have hA := summable_mul_bdd (summable_two_mul hc) (fun k => abs_CS_le k ys)
  have hB := summable_mul_bdd (summable_two_mul hc) (fun k => abs_SN_le k ys)
  have hPeq : ∀ t, pot (kser c) ys t =
      tser (fun k => 2 * c k * CS k ys) (fun k => 2 * c k * SN k ys) t := fun t => pot_kser hc ys t
  have hPc : Continuous (pot (kser c) ys) := by
    rw [funext hPeq]; exact tser_continuous hA hB
  have e : ∀ t, (pot (kser c) ys t + ρ) * cos (om k * t) =
      pot (kser c) ys t * cos (om k * t) + ρ * cos (om k * t) := fun t => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_cos_om]
  · simp_rw [hPeq]; rw [tser_coef_cos hA hB]; ring
  · exact (hPc.mul (continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  · exact (continuous_const.mul
      (continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

lemma int_pot_sin (hc : Summable fun k => |c k|) (ys : List ℝ) (ρ : ℝ) (k : ℕ) :
    ∫ t in (0 : ℝ)..1, (pot (kser c) ys t + ρ) * sin (om k * t) = c k * SN k ys := by
  have hA := summable_mul_bdd (summable_two_mul hc) (fun k => abs_CS_le k ys)
  have hB := summable_mul_bdd (summable_two_mul hc) (fun k => abs_SN_le k ys)
  have hPeq : ∀ t, pot (kser c) ys t =
      tser (fun k => 2 * c k * CS k ys) (fun k => 2 * c k * SN k ys) t := fun t => pot_kser hc ys t
  have hPc : Continuous (pot (kser c) ys) := by
    rw [funext hPeq]; exact tser_continuous hA hB
  have e : ∀ t, (pot (kser c) ys t + ρ) * sin (om k * t) =
      pot (kser c) ys t * sin (om k * t) + ρ * sin (om k * t) := fun t => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_sin_om]
  · simp_rw [hPeq]; rw [tser_coef_sin hA hB]; ring
  · exact (hPc.mul (continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  · exact (continuous_const.mul
      (continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

/-- The contribution of mode `k` to the potential at `x`. -/
noncomputable def modeT (c : ℕ → ℝ) (k : ℕ) (ys : List ℝ) (x : ℝ) : ℝ :=
  2 * c k * (CS k ys * cos (om k * x) + SN k ys * sin (om k * x))

/-- **Fejér comparison at a greedy point.** The potential at a greedy point lies below its average
against the Fejér kernel. -/
lemma fejer_step (hc : Summable fun k => |c k|) {ys : List ℝ} {x : ℝ}
    (hx : IsStep (kser c) ys x) (M : ℕ) :
    0 ≤ -pot (kser c) ys x * ((M : ℝ) + 1) +
      ∑ k ∈ Finset.range M, ((M : ℝ) - k) * modeT c k ys x := by
  set ρ := -pot (kser c) ys x with hρ
  set P := pot (kser c) ys with hP
  have hA := summable_mul_bdd (summable_two_mul hc) (fun k => abs_CS_le k ys)
  have hB := summable_mul_bdd (summable_two_mul hc) (fun k => abs_SN_le k ys)
  have hPeq : ∀ t, P t = tser (fun k => 2 * c k * CS k ys) (fun k => 2 * c k * SN k ys) t :=
    fun t => pot_kser hc ys t
  have hPc : Continuous P := by rw [funext hPeq]; exact tser_continuous hA hB
  have hg : ∀ t, 0 ≤ P t + ρ := fun t => by have := hx t; simp only [hρ, hP] at this ⊢; linarith
  have hmean : ∫ t in (0 : ℝ)..1, P t = 0 := by
    rw [show (fun t => P t) = tser (fun k => 2 * c k * CS k ys) (fun k => 2 * c k * SN k ys)
      from funext hPeq]
    exact integral_tser_zero hA hB
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (P t + ρ) * ((M : ℝ) + 1 + kser (fejC M) (t - x)) :=
    intervalIntegral.integral_nonneg zero_le_one
      (fun t _ => mul_nonneg (hg t) (fejer_kernel_nonneg M (t - x)))
  have hexp : ∀ t, (P t + ρ) * ((M : ℝ) + 1 + kser (fejC M) (t - x)) =
      ((M : ℝ) + 1) * (P t + ρ) + ∑ k ∈ Finset.range M,
        (2 * ((M : ℝ) - k) * cos (om k * x) * ((P t + ρ) * cos (om k * t)) +
          2 * ((M : ℝ) - k) * sin (om k * x) * ((P t + ρ) * sin (om k * t))) := by
    intro t
    rw [kser_fejC, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro k _
      rw [show om k * (t - x) = om k * t - om k * x by ring, cos_sub]; ring
  simp_rw [hexp] at hnonneg
  have hi1 : IntervalIntegrable (fun t => ((M : ℝ) + 1) * (P t + ρ)) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (hPc.add continuous_const)).intervalIntegrable _ _
  have hcc : ∀ k, Continuous fun t => (P t + ρ) * cos (om k * t) := fun k =>
    (hPc.add continuous_const).mul (continuous_cos.comp (continuous_const.mul continuous_id))
  have hss : ∀ k, Continuous fun t => (P t + ρ) * sin (om k * t) := fun k =>
    (hPc.add continuous_const).mul (continuous_sin.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_add hi1, intervalIntegral.integral_finsetSum] at hnonneg
  · have hfirst : ∫ t in (0 : ℝ)..1, ((M : ℝ) + 1) * (P t + ρ) = ((M : ℝ) + 1) * ρ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hPc.intervalIntegrable _ _) intervalIntegrable_const, hmean]
      simp
    have hterm : ∀ k ∈ Finset.range M, ∫ t in (0 : ℝ)..1,
        (2 * ((M : ℝ) - k) * cos (om k * x) * ((P t + ρ) * cos (om k * t)) +
          2 * ((M : ℝ) - k) * sin (om k * x) * ((P t + ρ) * sin (om k * t))) =
        ((M : ℝ) - k) * modeT c k ys x := by
      intro k _
      rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hP, int_pot_cos hc, int_pot_sin hc]
      · unfold modeT; ring
      · exact (continuous_const.mul (hcc k)).intervalIntegrable _ _
      · exact (continuous_const.mul (hss k)).intervalIntegrable _ _
    rw [hfirst, Finset.sum_congr rfl hterm] at hnonneg
    linarith
  · intro k _
    exact ((continuous_const.mul (hcc k)).add (continuous_const.mul (hss k))).intervalIntegrable _ _
  · exact (continuous_finsetSum _ fun k _ =>
      (continuous_const.mul (hcc k)).add (continuous_const.mul (hss k))).intervalIntegrable _ _

lemma term_cons (k : ℕ) (x : ℝ) (ys : List ℝ) :
    term c k (x :: ys) = term c k ys + 2 * c k + 2 * modeT c k ys x := by
  unfold term modeT
  rw [CS_cons, SN_cons]
  have := sin_sq_add_cos_sq (om k * x)
  linear_combination 2 * c k * this

/-- The Fejér multiplier. -/
noncomputable def fejV (M k : ℕ) : ℝ := ((M : ℝ) - k) / ((M : ℝ) + 1)

/-- The energy left after removing the Fejér-smoothed low modes. -/
noncomputable def resid (c : ℕ → ℝ) (M : ℕ) (ys : List ℝ) : ℝ :=
  energyF (kser c) ys - ∑ k ∈ Finset.range M, fejV M k * term c k ys

/-- The per-step increase of the residual energy. -/
noncomputable def resR (c : ℕ → ℝ) (M : ℕ) : ℝ :=
  (∑' k, 2 * c k) - ∑ k ∈ Finset.range M, fejV M k * (2 * c k)

/-- **The residual energy grows by at most `R₀` per greedy step.** -/
lemma resid_cons (hc : Summable fun k => |c k|) (hpos : ∀ k, 0 ≤ c k) {ys : List ℝ} {x : ℝ}
    (hx : IsStep (kser c) ys x) (M : ℕ) :
    resid c M (x :: ys) ≤ resid c M ys + resR c M := by
  have hf := fejer_step hc hx M
  have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hv : pot (kser c) ys x ≤ ∑ k ∈ Finset.range M, fejV M k * modeT c k ys x := by
    unfold fejV
    have : ∑ k ∈ Finset.range M, ((M : ℝ) - k) / ((M : ℝ) + 1) * modeT c k ys x =
        (∑ k ∈ Finset.range M, ((M : ℝ) - k) * modeT c k ys x) / ((M : ℝ) + 1) := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro k _; ring
    rw [this, le_div_iff₀ hM1]; linarith
  unfold resid resR
  rw [energy_cons hc hpos x ys]
  have e : ∑ k ∈ Finset.range M, fejV M k * term c k (x :: ys) =
      ∑ k ∈ Finset.range M, fejV M k * term c k ys +
        ∑ k ∈ Finset.range M, fejV M k * (2 * c k) +
          2 * ∑ k ∈ Finset.range M, fejV M k * modeT c k ys x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; rw [term_cons]; ring
  rw [e]; linarith

lemma fejV_nonneg {M k : ℕ} (hk : k < M) : 0 ≤ fejV M k := by
  unfold fejV
  have : (k : ℝ) < M := by exact_mod_cast hk
  apply div_nonneg <;> linarith

lemma fejV_le_one (M k : ℕ) : fejV M k ≤ 1 := by
  unfold fejV
  rw [div_le_one (by positivity)]
  have := Nat.cast_nonneg (α := ℝ) k; linarith

lemma resR_nonneg (hc : Summable fun k => |c k|) (hpos : ∀ k, 0 ≤ c k) (M : ℕ) :
    0 ≤ resR c M := by
  unfold resR
  have hs2 : Summable fun k => 2 * c k := (summable_two_mul hc).of_abs
  have h1 : ∑ k ∈ Finset.range M, fejV M k * (2 * c k) ≤ ∑ k ∈ Finset.range M, 2 * c k :=
    Finset.sum_le_sum fun k hk => by
      have := fejV_le_one M k; have := hpos k
      nlinarith [fejV_nonneg (Finset.mem_range.mp hk)]
  have h2 : ∑ k ∈ Finset.range M, 2 * c k ≤ ∑' k, 2 * c k :=
    hs2.sum_le_tsum _ (fun k _ => by have := hpos k; positivity)
  linarith

lemma resid_le_energy (hpos : ∀ k, 0 ≤ c k) (M : ℕ) (ys : List ℝ) :
    resid c M ys ≤ energyF (kser c) ys := by
  unfold resid
  have : 0 ≤ ∑ k ∈ Finset.range M, fejV M k * term c k ys :=
    Finset.sum_nonneg fun k hk => mul_nonneg (fejV_nonneg (Finset.mem_range.mp hk))
      (term_nonneg hpos k ys)
  linarith

/-- The residual energy along the history. -/
lemma resid_hist (hc : Summable fun k => |c k|) (hpos : ∀ k, 0 ≤ c k) (M : ℕ) {init xs : List ℝ}
    (hxs : GreedyFrom (kser c) init xs) :
    resid c M xs + init.length * resR c M ≤ resid c M init + xs.length * resR c M := by
  induction hxs with
  | base => exact le_refl _
  | @step ys x _ hx ih =>
    have := resid_cons hc hpos hx M
    simp only [List.length_cons]; push_cast
    linarith

/-- The full two-sided class. -/
structure FCKernel (a b : ℝ) (c : ℕ → ℝ) : Prop where
  ha : 0 < a
  hlo : ∀ k : ℕ, a / ((k : ℝ) + 1) ^ 2 ≤ c k
  hup : ∀ k : ℕ, c k ≤ b / ((k : ℝ) + 1) ^ 2

namespace FCKernel

variable {a b : ℝ} (h : FCKernel a b c)
include h

lemma cpos (k : ℕ) : 0 < c k := lt_of_lt_of_le (by have := h.ha; positivity) (h.hlo k)
lemma cnonneg (k : ℕ) : 0 ≤ c k := (h.cpos k).le
lemma summ : Summable fun k => |c k| := summable_c_of_le h.hup h.cnonneg

end FCKernel

/-- Low modes at a step where the energy grows. -/
lemma low_le (h : FCKernel a b c) {ys : List ℝ} {x : ℝ} (hx : IsStep (kser c) ys x) (M : ℕ)
    (hP : (pot (kser c) ys x) ^ 2 ≤ (∑' k, 2 * c k) ^ 2 / 4) :
    ∑ k ∈ Finset.range M, fejV M k * term c k ys ≤ (M : ℝ) ^ 3 * (∑' k, 2 * c k) ^ 2 / a := by
  set f0 := ∑' k, 2 * c k
  have ha := h.ha
  calc ∑ k ∈ Finset.range M, fejV M k * term c k ys
      ≤ ∑ k ∈ Finset.range M, ((M : ℝ) ^ 2 * f0 ^ 2 / a) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkM : k < M := Finset.mem_range.mp hk
        have hck := h.cpos k
        have ht := term_le_depth h.summ h.cpos hx k
        have hv1 := fejV_le_one M k
        have hv0 := fejV_nonneg hkM
        have htn := term_nonneg h.cnonneg k ys
        have hlo := h.hlo k
        have hk1 : ((k : ℝ) + 1) ^ 2 ≤ (M : ℝ) ^ 2 := by
          have : (k : ℝ) + 1 ≤ M := by exact_mod_cast hkM
          exact pow_le_pow_left₀ (by positivity) this 2
        have hinv : 1 / c k ≤ ((k : ℝ) + 1) ^ 2 / a := by
          rw [div_le_div_iff₀ hck ha]
          rw [div_le_iff₀ (by positivity)] at hlo; linarith
        calc fejV M k * term c k ys ≤ term c k ys := by nlinarith
          _ ≤ 4 / c k * (pot (kser c) ys x) ^ 2 := ht
          _ ≤ 4 / c k * (f0 ^ 2 / 4) := mul_le_mul_of_nonneg_left hP (by positivity)
          _ = f0 ^ 2 * (1 / c k) := by ring
          _ ≤ f0 ^ 2 * (((k : ℝ) + 1) ^ 2 / a) := mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
          _ ≤ f0 ^ 2 * ((M : ℝ) ^ 2 / a) := by gcongr
          _ = (M : ℝ) ^ 2 * f0 ^ 2 / a := by ring
    _ = (M : ℝ) ^ 3 * f0 ^ 2 / a := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **Energy bound for the full two-sided class**, for every Fejér order `M`. -/
theorem fc_energy_le (h : FCKernel a b c) (M : ℕ) {init xs : List ℝ}
    (hxs : GreedyFrom (kser c) init xs) :
    energyF (kser c) xs ≤ 2 * (init.length : ℝ) ^ 2 * (∑' k, 2 * c k) + (∑' k, 2 * c k) +
      xs.length * resR c M + (M : ℝ) ^ 3 * (∑' k, 2 * c k) ^ 2 / a := by
  set f0 := ∑' k, 2 * c k with hf0
  have hc := h.summ
  have hpos := h.cnonneg
  have hf0nn : 0 ≤ f0 := tsum_nonneg fun k => by have := hpos k; positivity
  have hR0 := resR_nonneg hc hpos M
  have ha := h.ha
  have hlow0 : 0 ≤ (M : ℝ) ^ 3 * f0 ^ 2 / a := by positivity
  have hinit := energy_le_init hc hpos init
  induction hxs with
  | base =>
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) init.length) hR0
    linarith
  | @step ys x hys hx ih =>
    simp only [List.length_cons]; push_cast
    have hP0 := pot_le_zero_of_step hc hx
    have hcons := energy_cons hc hpos x ys
    rw [← hf0] at hcons
    by_cases hgrow : energyF (kser c) (x :: ys) ≤ energyF (kser c) ys
    · linarith
    push Not at hgrow
    have hPsq : (pot (kser c) ys x) ^ 2 ≤ f0 ^ 2 / 4 := by nlinarith
    have hlow := low_le h hx M hPsq
    have hW := resid_hist hc hpos M hys
    have hWi := resid_le_energy hpos M init
    have hsplit : energyF (kser c) ys =
        resid c M ys + ∑ k ∈ Finset.range M, fejV M k * term c k ys := by unfold resid; ring
    have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) init.length) hR0
    rw [← hf0] at hlow
    linarith

lemma sum_Ico_inv_sq (M N : ℕ) :
    ∑ k ∈ Finset.Ico M N, 1 / ((k : ℝ) + 1) ^ 2 ≤ 2 / ((M : ℝ) + 1) := by
  have := sum_Ioo_inv_sq_le (α := ℝ) M (N + 1)
  refine le_trans (le_of_eq ?_) this
  apply Finset.sum_nbij (fun i => i + 1)
  · intro i hi; simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_Ioo]; omega
  · intro i _ j _ h; simp only at h; omega
  · intro j hj
    have hj' : M < j ∧ j < N + 1 := by simpa using hj
    exact ⟨j - 1, by simp; omega, by simp only; omega⟩
  · intro i _; push_cast; rw [one_div]

/-- **The per-step increase of the residual energy is `O(log M / M)`.** -/
lemma resR_le {b : ℝ} (hpos : ∀ k, 0 ≤ c k) (hup : ∀ k, c k ≤ b / ((k : ℝ) + 1) ^ 2) (M : ℕ) :
    resR c M ≤ 2 * b * (3 + Real.log M) / ((M : ℝ) + 1) := by
  have hb : 0 ≤ b := by
    have h0 := hup 0
    simp only [Nat.cast_zero, zero_add, one_pow, div_one] at h0
    linarith [hpos 0]
  have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hlow : ∑ k ∈ Finset.range M, 2 * c k * (1 - fejV M k) ≤
      2 * b * (1 + Real.log M) / ((M : ℝ) + 1) := by
    have hterm : ∀ k ∈ Finset.range M, 2 * c k * (1 - fejV M k) ≤
        2 * b / ((M : ℝ) + 1) * (1 / ((k : ℝ) + 1)) := by
      intro k _
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have e : 1 - fejV M k = ((k : ℝ) + 1) / ((M : ℝ) + 1) := by
        unfold fejV; field_simp; ring
      rw [e]
      have hu := hup k
      have hck := hpos k
      calc 2 * c k * (((k : ℝ) + 1) / ((M : ℝ) + 1))
          ≤ 2 * (b / ((k : ℝ) + 1) ^ 2) * (((k : ℝ) + 1) / ((M : ℝ) + 1)) := by gcongr
        _ = 2 * b / ((M : ℝ) + 1) * (1 / ((k : ℝ) + 1)) := by field_simp
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hH : ∑ k ∈ Finset.range M, 1 / ((k : ℝ) + 1) = (harmonic M : ℝ) := by
      rw [harmonic]; push_cast; apply Finset.sum_congr rfl; intro k _; rw [one_div]
    rw [hH]
    have := harmonic_le_one_add_log M
    have e : 2 * b / ((M : ℝ) + 1) * (harmonic M : ℝ) =
        2 * b * (harmonic M : ℝ) / ((M : ℝ) + 1) := by ring
    rw [e]
    gcongr
  have hs : Summable fun k => 2 * c k := by
    have := summable_c_of_le hup hpos
    exact (summable_two_mul this).of_abs
  unfold resR
  have htsum : ∑' k, 2 * c k ≤ 2 * b * (3 + Real.log M) / ((M : ℝ) + 1) +
      ∑ k ∈ Finset.range M, fejV M k * (2 * c k) := by
    apply Real.tsum_le_of_sum_range_le (fun k => by have := hpos k; positivity)
    intro N
    have hmono : ∑ k ∈ Finset.range N, 2 * c k ≤ ∑ k ∈ Finset.range (max N M), 2 * c k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (le_max_left N M))
        (fun k _ _ => by have := hpos k; positivity)
    refine hmono.trans ?_
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_right N M)]
    have htail : ∑ k ∈ Finset.Ico M (max N M), 2 * c k ≤ 4 * b / ((M : ℝ) + 1) := by
      calc ∑ k ∈ Finset.Ico M (max N M), 2 * c k
          ≤ ∑ k ∈ Finset.Ico M (max N M), 2 * b * (1 / ((k : ℝ) + 1) ^ 2) :=
            Finset.sum_le_sum fun k _ => by
              have := hup k
              have e : 2 * b * (1 / ((k : ℝ) + 1) ^ 2) = 2 * (b / ((k : ℝ) + 1) ^ 2) := by ring
              rw [e]; linarith
        _ = 2 * b * ∑ k ∈ Finset.Ico M (max N M), 1 / ((k : ℝ) + 1) ^ 2 := by rw [Finset.mul_sum]
        _ ≤ 2 * b * (2 / ((M : ℝ) + 1)) := by gcongr; exact sum_Ico_inv_sq M _
        _ = 4 * b / ((M : ℝ) + 1) := by ring
    have hsplit : ∑ k ∈ Finset.range M, 2 * c k =
        ∑ k ∈ Finset.range M, 2 * c k * (1 - fejV M k) +
          ∑ k ∈ Finset.range M, fejV M k * (2 * c k) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k _; ring
    have e : 2 * b * (3 + Real.log M) / ((M : ℝ) + 1) =
        2 * b * (1 + Real.log M) / ((M : ℝ) + 1) + 4 * b / ((M : ℝ) + 1) := by
      field_simp; ring
    rw [hsplit, e]; linarith
  linarith

/-- **Power bound for the full two-sided class.** For every kernel with
`a/(k+1)² ≤ c_k ≤ b/(k+1)²`, every greedy sequence from any initial list of `m` points satisfies
`E_n ≤ 2m²f(0) + f(0) + n·2b(3 + log M)/(M+1) + M³f(0)²/a` for every `M`. -/
theorem fc_energy_le_log (h : FCKernel a b c) (M : ℕ) {init xs : List ℝ}
    (hxs : GreedyFrom (kser c) init xs) :
    energyF (kser c) xs ≤ 2 * (init.length : ℝ) ^ 2 * (∑' k, 2 * c k) + (∑' k, 2 * c k) +
      xs.length * (2 * b * (3 + Real.log M) / ((M : ℝ) + 1)) +
        (M : ℝ) ^ 3 * (∑' k, 2 * c k) ^ 2 / a := by
  have h1 := fc_energy_le h M hxs
  have h2 := resR_le h.cnonneg h.hup M
  have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) xs.length)
  linarith

lemma fourth_root_choice (n : ℕ) :
    (Nat.sqrt (Nat.sqrt n)) ^ 4 ≤ n ∧ n < (Nat.sqrt (Nat.sqrt n) + 1) ^ 4 := by
  set s := Nat.sqrt n
  set M := Nat.sqrt s
  have h1 : M ^ 2 ≤ s := Nat.sqrt_le' s
  have h2 : s ^ 2 ≤ n := Nat.sqrt_le' n
  have h3 : s < (M + 1) ^ 2 := Nat.lt_succ_sqrt' s
  have h4 : n < (s + 1) ^ 2 := Nat.lt_succ_sqrt' n
  constructor
  · calc M ^ 4 = (M ^ 2) ^ 2 := by ring
      _ ≤ s ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ n := h2
  · calc n < (s + 1) ^ 2 := h4
      _ ≤ ((M + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = (M + 1) ^ 4 := by ring

/-- **The full two-sided class: `E_n = O(n^{3/4} log n)`.** -/
theorem fc_energy_three_quarters (h : FCKernel a b c) {init xs : List ℝ}
    (hxs : GreedyFrom (kser c) init xs) (hn : 1 ≤ xs.length) :
    energyF (kser c) xs ≤ 2 * (init.length : ℝ) ^ 2 * (∑' k, 2 * c k) + (∑' k, 2 * c k) +
      (2 * b * (3 + Real.log xs.length) + (∑' k, 2 * c k) ^ 2 / a) *
        (xs.length : ℝ) ^ ((3 : ℝ) / 4) := by
  set n := xs.length with hndef
  set M := Nat.sqrt (Nat.sqrt n) with hMdef
  obtain ⟨hM4, hM4'⟩ := fourth_root_choice n
  rw [← hMdef] at hM4 hM4'
  have hmain := fc_energy_le_log h M hxs
  set f0 := ∑' k, 2 * c k
  have ha := h.ha
  have hb : 0 ≤ b := by
    have h0 := h.hup 0
    simp only [Nat.cast_zero, zero_add, one_pow, div_one] at h0
    linarith [h.cpos 0]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set r := (n : ℝ) ^ ((1 : ℝ) / 4) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0 _
  have hr4 : r ^ 4 = n := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hr3 : (n : ℝ) ^ ((3 : ℝ) / 4) = r ^ 3 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hMr : (M : ℝ) ≤ r := by
    have : (M : ℝ) ^ 4 ≤ r ^ 4 := by rw [hr4]; exact_mod_cast hM4
    exact (pow_le_pow_iff_left₀ (by positivity) hr0.le (by norm_num)).mp this
  have hrM : r ≤ (M : ℝ) + 1 := by
    have : r ^ 4 ≤ ((M : ℝ) + 1) ^ 4 := by rw [hr4]; exact_mod_cast hM4'.le
    exact (pow_le_pow_iff_left₀ hr0.le (by positivity) (by norm_num)).mp this
  have hlog : Real.log M ≤ Real.log n := by
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · rw [h0]; simp; exact Real.log_nonneg (by exact_mod_cast hn)
    · apply Real.log_le_log (by exact_mod_cast hpos)
      have : M ≤ n := le_trans (Nat.le_self_pow (by norm_num) M) hM4
      exact_mod_cast this
  have hlog0 : 0 ≤ Real.log M := Real.log_natCast_nonneg M
  have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hfrac : (n : ℝ) / ((M : ℝ) + 1) ≤ r ^ 3 := by
    rw [div_le_iff₀ hM1, ← hr4]
    have : r ^ 4 = r ^ 3 * r := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hrM (by positivity)
  have hA : (n : ℝ) * (2 * b * (3 + Real.log M) / ((M : ℝ) + 1)) ≤
      2 * b * (3 + Real.log n) * r ^ 3 := by
    calc (n : ℝ) * (2 * b * (3 + Real.log M) / ((M : ℝ) + 1))
        = 2 * b * (3 + Real.log M) * ((n : ℝ) / ((M : ℝ) + 1)) := by ring
      _ ≤ 2 * b * (3 + Real.log n) * r ^ 3 := by
          apply mul_le_mul _ hfrac (by positivity) (by positivity)
          gcongr
  have hB : (M : ℝ) ^ 3 * f0 ^ 2 / a ≤ f0 ^ 2 / a * r ^ 3 := by
    have : (M : ℝ) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by positivity) hMr 3
    have hfa : 0 ≤ f0 ^ 2 / a := by positivity
    calc (M : ℝ) ^ 3 * f0 ^ 2 / a = (M : ℝ) ^ 3 * (f0 ^ 2 / a) := by ring
      _ ≤ r ^ 3 * (f0 ^ 2 / a) := by gcongr
      _ = f0 ^ 2 / a * r ^ 3 := by ring
  rw [hr3]
  linarith

/-- The potential in the full two-sided class is `O(n^{3/8} √log n)`. -/
theorem fc_pot_three_eighths (h : FCKernel a b c) {init xs : List ℝ}
    (hxs : GreedyFrom (kser c) init xs) (hn : 1 ≤ xs.length) (t : ℝ) :
    |pot (kser c) xs t| ≤ Real.sqrt ((∑' k, 2 * c k) *
      (2 * (init.length : ℝ) ^ 2 * (∑' k, 2 * c k) + (∑' k, 2 * c k) +
        (2 * b * (3 + Real.log xs.length) + (∑' k, 2 * c k) ^ 2 / a) *
          (xs.length : ℝ) ^ ((3 : ℝ) / 4))) := by
  refine (pot_le_sqrt_energy h.summ h.cnonneg xs t).trans (Real.sqrt_le_sqrt ?_)
  exact mul_le_mul_of_nonneg_left (fc_energy_three_quarters h hxs hn)
    (tsum_nonneg fun k => by have := h.cnonneg k; positivity)

end Fourier
end GreedyDiscrepancy
