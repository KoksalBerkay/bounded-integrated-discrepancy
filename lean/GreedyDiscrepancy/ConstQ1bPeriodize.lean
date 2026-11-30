import GreedyDiscrepancy.ScaleIdentity
import Mathlib.Analysis.SpecialFunctions.Complex.Log

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Fourier Finset

/-- The inverse images of the list under multiplication by `M` modulo one. -/
noncomputable def periodize (M : ℕ) (Y : List ℝ) : List ℝ :=
  (List.range M).flatMap fun (r : ℕ) => Y.map fun y => (y + (r : ℝ)) / M

private noncomputable def wave (t : ℝ) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I)

private lemma wave_add (s t : ℝ) : wave (s+t) = wave s * wave t := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private lemma wave_nat_mul (t : ℝ) (n : ℕ) : wave ((n : ℝ)*t) = wave t ^ n := by
  unfold wave
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private lemma wave_eq_one (t : ℝ) : wave t = 1 ↔ ∃ z : ℤ, t = z := by
  unfold wave
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨z, hz⟩
    have hi := congrArg Complex.im hz
    have h : 2 * Real.pi * t = (z : ℝ) * (2 * Real.pi) := by
      simpa [Complex.mul_im, Complex.mul_re] using hi
    exact ⟨z, by nlinarith [mul_pos Real.pi_pos (show (0 : ℝ) < 2 by norm_num)]⟩
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    push_cast
    ring

private lemma wave_sum {M : ℕ} (hM : 0 < M) (q : ℕ) :
    (∑ r ∈ range M, wave ((r : ℝ)*((q : ℝ)/M))) =
      if M ∣ q then (M : ℂ) else 0 := by
  have hM' : (M : ℝ) ≠ 0 := by positivity
  have hon : wave ((q : ℝ)/M) = 1 ↔ M ∣ q := by
    rw [wave_eq_one]
    constructor
    · rintro ⟨z, hz⟩
      have hr : (q : ℝ) = (M : ℝ) * (z : ℝ) := by
        rw [div_eq_iff hM'] at hz
        simpa [mul_comm] using hz
      apply Int.natCast_dvd_natCast.mp
      exact ⟨z, by exact_mod_cast hr⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by push_cast; field_simp⟩
  simp_rw [wave_nat_mul]
  split_ifs with hd
  · simp [hon.mpr hd]
  · have hp : wave ((q : ℝ)/M) ^ M = 1 := by
      rw [← wave_nat_mul, mul_div_cancel₀ _ hM']
      exact (wave_eq_one _).mpr ⟨q, by simp⟩
    have h := geom_sum_mul (wave ((q : ℝ)/M)) M
    rw [hp, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (mt hon.mp hd))

private noncomputable def expSum (q : ℕ) (Y : List ℝ) : ℂ :=
  (Y.map fun y => wave ((q : ℝ)*y)).sum

private lemma expSum_periodize (M q : ℕ) (Y : List ℝ) :
    expSum q (periodize M Y) =
      (∑ r ∈ range M, wave ((r : ℝ)*((q : ℝ)/M))) *
        (Y.map fun y => wave (((q : ℝ)/M)*y)).sum := by
  unfold expSum periodize
  rw [sum_mul]
  have hterm (r : ℕ) :
      ((Y.map fun y => (y + r) / (M : ℝ)).map fun y => wave ((q : ℝ)*y)).sum =
        wave ((r : ℝ)*((q : ℝ)/M)) *
          (Y.map fun y => wave (((q : ℝ)/M)*y)).sum := by
    induction Y with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, ih, mul_add]
      congr 1
      rw [← wave_add]
      congr 1
      ring
  have hlist (l : List ℕ) :
      ((l.flatMap fun (r : ℕ) => Y.map fun y => (y+(r : ℝ))/(M : ℝ)).map
        fun y => wave ((q : ℝ)*y)).sum =
      (l.map fun (r : ℕ) => wave ((r : ℝ)*((q : ℝ)/M)) *
        (Y.map fun y => wave (((q : ℝ)/M)*y)).sum).sum := by
    induction l with
    | nil => simp
    | cons r l ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      rw [hterm, ih]
  rw [hlist, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

private lemma power_eq_normSq (k : ℕ) (Y : List ℝ) :
    CS k Y ^ 2 + SN k Y ^ 2 = Complex.normSq (expSum (k+1) Y) := by
  have h (t : ℝ) : wave (((k+1 : ℕ) : ℝ)*t) =
      (Real.cos (om k*t) : ℂ) + (Real.sin (om k*t) : ℂ)*Complex.I := by
    have he : 2 * Real.pi * (((k+1 : ℕ) : ℝ)*t) = om k*t := by
      simp only [om, Nat.cast_add, Nat.cast_one]
      ring
    simp only [wave, he, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hparts (ys : List ℝ) : (expSum (k+1) ys).re = CS k ys ∧
      (expSum (k+1) ys).im = SN k ys := by
    induction ys with
    | nil => simp [expSum, CS, SN]
    | cons y ys ih =>
      have e : expSum (k+1) (y :: ys) = wave (((k+1 : ℕ) : ℝ)*y) + expSum (k+1) ys := rfl
      rw [e, h]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_add, add_zero, sub_zero,
        ih.1, ih.2, CS_cons, SN_cons, and_self]
  rw [Complex.normSq_apply, (hparts Y).1, (hparts Y).2]
  ring

private lemma mode_succ {M : ℕ} (hM : 0 < M) (k : ℕ) :
    M*(k+1)-1+1 = M*(k+1) :=
  Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hM.ne' (by omega)))

private lemma mode_cast {M : ℕ} (hM : 0 < M) (k : ℕ) :
    ((M*(k+1)-1 : ℕ) : ℝ) + 1 = (M : ℝ)*((k : ℝ)+1) := by
  exact_mod_cast mode_succ hM k

private lemma periodize_tsum {M : ℕ} (hM : 0 < M) (Y : List ℝ)
    (w v : ℕ → ℝ) (hw : ∀ k, w (M*(k+1)-1) * (M : ℝ)^2 = v k) :
    (∑' j, w j * (CS j (periodize M Y)^2 + SN j (periodize M Y)^2)) =
      ∑' k, v k * (CS k Y^2 + SN k Y^2) := by
  let f : ℕ → ℝ := fun j => w j * (CS j (periodize M Y)^2 + SN j (periodize M Y)^2)
  let g : ℕ → ℕ := fun k => M*(k+1)-1
  have hg (k : ℕ) : g k + 1 = M*(k+1) := mode_succ hM k
  have hinj : Function.Injective g := by
    intro i j hij
    have h : M*(i+1) = M*(j+1) := by rw [← hg i, ← hg j, hij]
    have := Nat.eq_of_mul_eq_mul_left hM h
    omega
  have hsup : Function.support f ⊆ Set.range g := by
    intro j hj
    by_cases hd : M ∣ j+1
    · obtain ⟨m, hm⟩ := hd
      have hm' : m-1+1 = m := by
        apply Nat.sub_add_cancel
        by_contra! h
        interval_cases m
        simp at hm
      exact ⟨m-1, by simp [g, hm', ← hm]⟩
    · have hz : expSum (j+1) (periodize M Y) = 0 := by
        rw [expSum_periodize, wave_sum hM, if_neg hd, zero_mul]
      exact False.elim (hj (by simp [f, power_eq_normSq, hz]))
  calc
    (∑' j, f j) = ∑' k, f (g k) := (hinj.tsum_eq hsup).symm
    _ = _ := by
      apply tsum_congr
      intro k
      have he : expSum (g k + 1) (periodize M Y) = (M : ℂ) * expSum (k+1) Y := by
        rw [expSum_periodize, wave_sum hM, hg, if_pos (dvd_mul_right M (k+1))]
        have hc : (((M*(k+1) : ℕ) : ℝ)/M) = ((k+1 : ℕ) : ℝ) := by
          push_cast
          field_simp
        rw [hc]
        rfl
      change w (g k) * (CS (g k) (periodize M Y)^2 + SN (g k) (periodize M Y)^2) = _
      rw [power_eq_normSq, he, Complex.normSq_mul, Complex.normSq_natCast, ← power_eq_normSq]
      rw [show (M : ℝ)*M = (M : ℝ)^2 by ring, ← mul_assoc, hw k]

/-- Periodizing the input multiplies the width of the corresponding scale energy by `M`. -/
theorem hScale_periodize {M : ℕ} (hM : 0 < M) (s : ℝ) (Y : List ℝ) :
    hScale s (periodize M Y) = hScale ((M : ℝ) * s) Y := by
  unfold hScale
  apply periodize_tsum hM
  intro k
  unfold tentW
  rw [mode_cast hM k, show Real.pi * ((M : ℝ) * ((k : ℝ)+1)) * s =
    Real.pi * ((k : ℝ)+1) * ((M : ℝ)*s) by ring]
  ring

/-- The full Bernoulli energy is invariant under periodization. -/
theorem energy_periodize {M : ℕ} (hM : 0 < M) (Y : List ℝ) :
    energy (periodize M Y) = energy Y := by
  have hB : (B2 : ℝ → ℝ) = kser cB2 := funext fun t => (kser_B2 t).symm
  simp only [← energyF_B2, hB, energy_kser summable_cB2]
  apply periodize_tsum hM
  intro k
  unfold cB2
  rw [mode_cast hM k]
  field_simp

end GreedyDiscrepancy.Circle
