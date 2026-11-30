import GreedyDiscrepancy.CircleRepair
import Mathlib.MeasureTheory.Function.Floor

/-!
# The energy of greedy `B₂` sequences: `O((log n + m)²)`

For points `x_1,…,x_n` let `E = Σ_{k,l} B₂(x_k − x_l)` (Brown–Steinerberger's energy) and
`K(t) = Σ_k (1/2 − {t − x_k})` (`Kp`). Then `E = 2 ∫_0^1 K(t)² dt` (`b2_energy_eq`), so the
slope bounds give `E ≤ 2 (J + 7/2)²` from one point and `E ≤ 2 (J + 3 + 19m/4)²` from an
arbitrary initial list (`b2_energy_le_empty`, `b2_energy_le_repair`): the energy is
`O((log n + m)²)`, compared with Brown–Steinerberger's question `≲ log n`.
-/

namespace GreedyDiscrepancy
namespace Circle

open MeasureTheory

/-- The sawtooth `1/2 − {u}`. -/
noncomputable def saw (u : ℝ) : ℝ := 1 / 2 - Int.fract u

lemma saw_meas : Measurable saw := measurable_const.sub measurable_fract

lemma abs_saw_le (u : ℝ) : |saw u| ≤ 1 / 2 := by
  have h0 := Int.fract_nonneg u; have h1 := Int.fract_lt_one u
  rw [abs_le]; simp only [saw]; constructor <;> linarith

lemma saw_add_int (u : ℝ) (k : ℤ) : saw (u + k) = saw u := by simp [saw]

/-- Bounded measurable functions are interval integrable. -/
lemma ii_of_bound {F : ℝ → ℝ} (hF : Measurable F) (C : ℝ) (hC : ∀ t, |F t| ≤ C) (α β : ℝ) :
    IntervalIntegrable F volume α β := by
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound (by simp) hF.aestronglyMeasurable C ?_
  exact Filter.Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hC t

lemma ii_saw_prod (a b α β : ℝ) :
    IntervalIntegrable (fun t => saw (t - a) * saw (t - b)) volume α β := by
  refine ii_of_bound ((saw_meas.comp (measurable_id.sub_const a)).mul
    (saw_meas.comp (measurable_id.sub_const b))) (1 / 4) (fun t => ?_) α β
  show |saw (t - a) * saw (t - b)| ≤ 1 / 4
  rw [abs_mul]
  have h1 := abs_saw_le (t - a); have h2 := abs_saw_le (t - b)
  have := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
  linarith

/-- Polynomial integral. -/
lemma integral_quad (p q α β : ℝ) :
    ∫ u in α..β, (u ^ 2 + p * u + q) = (β ^ 3 - α ^ 3) / 3 + p * (β ^ 2 - α ^ 2) / 2 + q * (β - α) := by
  have hd : ∀ x ∈ Set.uIcc α β,
      HasDerivAt (fun u : ℝ => u ^ 3 / 3 + p * u ^ 2 / 2 + q * u) (x ^ 2 + p * x + q) x := by
    intro x _
    have h1 := (hasDerivAt_pow 3 x).div_const 3
    have h2 := ((hasDerivAt_pow 2 x).const_mul p).div_const 2
    have h3 := (hasDerivAt_id x).const_mul q
    have h := (h1.add h2).add h3
    exact h.congr_deriv (by norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun u : ℝ => u ^ 2 + p * u + q).intervalIntegrable _ _)]
  ring

/-- `∫_0^1 (1/2 − u)(1/2 − {u + r}) du = B₂(r)/2` for `r ∈ [0,1)`. -/
lemma integral_saw_shift {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ u in (0 : ℝ)..1, saw u * saw (u + r) = (r ^ 2 - r + 1 / 6) / 2 := by
  have hii : ∀ α β, IntervalIntegrable (fun u => saw u * saw (u + r)) volume α β := by
    intro α β
    have := ii_saw_prod 0 (-r) α β
    simpa [sub_zero, sub_neg_eq_add] using this
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 (1 - r)) (hii (1 - r) 1)]
  -- first piece
  have e1 : ∫ u in (0 : ℝ)..(1 - r), saw u * saw (u + r)
      = ∫ u in (0 : ℝ)..(1 - r), (u ^ 2 + (-(1 - r)) * u + (1 / 2 - r) / 2) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_singleton (1 - r)).ae_notMem volume] with u hu hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have hne : u ≠ 1 - r := hu
    have hlt : u < 1 - r := lt_of_le_of_ne hmem.2 hne
    have f1 : Int.fract u = u := Int.fract_eq_self.mpr ⟨hmem.1.le, by linarith⟩
    have f2 : Int.fract (u + r) = u + r := Int.fract_eq_self.mpr ⟨by linarith [hmem.1], by linarith⟩
    simp only [saw, f1, f2]; ring
  -- second piece
  have e2 : ∫ u in (1 - r)..1, saw u * saw (u + r)
      = ∫ u in (1 - r)..1, (u ^ 2 + (-(2 - r)) * u + (3 / 2 - r) / 2) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_singleton (1 : ℝ)).ae_notMem volume] with u hu hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have hne : u ≠ 1 := hu
    have hlt : u < 1 := lt_of_le_of_ne hmem.2 hne
    have f1 : Int.fract u = u := Int.fract_eq_self.mpr ⟨by linarith [hmem.1], hlt⟩
    have f2 : Int.fract (u + r) = u + r - 1 := by
      rw [Int.fract_eq_iff]; refine ⟨by linarith [hmem.1], by linarith, 1, by push_cast; ring⟩
    simp only [saw, f1, f2]; ring
  rw [e1, e2, integral_quad, integral_quad]
  ring

/-- `∫_0^1 (1/2 − {t − a})(1/2 − {t − b}) dt = B₂(a − b)/2`. -/
lemma integral_saw_pair (a b : ℝ) :
    ∫ t in (0 : ℝ)..1, saw (t - a) * saw (t - b) = B2 (a - b) / 2 := by
  set F : ℝ → ℝ := fun t => saw (t - a) * saw (t - b) with hF
  have hp : Function.Periodic F 1 := by
    intro t
    simp only [hF]
    rw [show t + 1 - a = (t - a) + ((1 : ℤ) : ℝ) by push_cast; ring,
      show t + 1 - b = (t - b) + ((1 : ℤ) : ℝ) by push_cast; ring, saw_add_int, saw_add_int]
  have h1 : ∫ t in (0 : ℝ)..1, F t = ∫ t in a..a + 1, F t := by
    have := hp.intervalIntegral_add_eq 0 a
    simpa using this
  have h2 : ∫ u in (0 : ℝ)..1, F (u + a) = ∫ t in a..a + 1, F t := by
    rw [intervalIntegral.integral_comp_add_right]
    simp [add_comm]
  have hr0 := Int.fract_nonneg (a - b)
  have hr1 := Int.fract_lt_one (a - b)
  have hfl := Int.fract_add_floor (a - b)
  have hs : ∀ u, F (u + a) = saw u * saw (u + Int.fract (a - b)) := by
    intro u
    simp only [hF]
    rw [show u + a - a = u by ring,
      show u + a - b = (u + Int.fract (a - b)) + ((⌊a - b⌋ : ℤ) : ℝ) by linarith, saw_add_int]
  rw [h1, ← h2]
  simp only [hs]
  rw [integral_saw_shift hr0 hr1]
  simp [B2]

/-! ## The energy identity -/

/-- Brown–Steinerberger's energy `Σ_{k,l} B₂(x_k − x_l)`. -/
noncomputable def energy (xs : List ℝ) : ℝ := (xs.map fun a => (xs.map fun b => B2 (a - b)).sum).sum

lemma Kp_eq_saw (xs : List ℝ) (t : ℝ) : Kp xs t = (xs.map fun x => saw (t - x)).sum := rfl

lemma Kp_meas (xs : List ℝ) : Measurable (Kp xs) := by
  induction xs with
  | nil =>
    have : Kp [] = fun _ => 0 := by funext t; simp [Kp]
    rw [this]; exact measurable_const
  | cons x xs ih =>
    have : Kp (x :: xs) = fun t => saw (t - x) + Kp xs t := by
      funext t; rfl
    rw [this]
    exact (saw_meas.comp (measurable_id.sub_const x)).add ih

lemma abs_Kp_le (xs : List ℝ) (t : ℝ) : |Kp xs t| ≤ xs.length / 2 := by
  induction xs with
  | nil => simp [Kp]
  | cons x xs ih =>
    have : Kp (x :: xs) t = saw (t - x) + Kp xs t := rfl
    rw [this]
    have := abs_saw_le (t - x)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    calc |saw (t - x) + Kp xs t| ≤ |saw (t - x)| + |Kp xs t| := abs_add_le _ _
      _ ≤ _ := by linarith

lemma integral_saw_Kp (a : ℝ) (ys : List ℝ) :
    ∫ t in (0 : ℝ)..1, saw (t - a) * Kp ys t = (ys.map fun b => B2 (a - b) / 2).sum := by
  induction ys with
  | nil => simp [Kp]
  | cons b ys ih =>
    have hfun : (fun t => saw (t - a) * Kp (b :: ys) t)
        = fun t => saw (t - a) * saw (t - b) + saw (t - a) * Kp ys t := by
      funext t; simp only [Kp, saw, List.map_cons, List.sum_cons]; ring
    rw [hfun, intervalIntegral.integral_add (ii_saw_prod a b 0 1), ih, integral_saw_pair]
    · simp
    · refine ii_of_bound ((saw_meas.comp (measurable_id.sub_const a)).mul (Kp_meas ys))
        (ys.length / 2) (fun t => ?_) 0 1
      show |saw (t - a) * Kp ys t| ≤ ys.length / 2
      rw [abs_mul]
      have h1 := abs_saw_le (t - a); have h2 := abs_Kp_le ys t
      have := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      nlinarith [abs_nonneg (Kp ys t)]

lemma integral_Kp_mul (xs ys : List ℝ) :
    ∫ t in (0 : ℝ)..1, Kp xs t * Kp ys t = (xs.map fun a => (ys.map fun b => B2 (a - b) / 2).sum).sum := by
  induction xs with
  | nil => simp [Kp]
  | cons a xs ih =>
    have hfun : (fun t => Kp (a :: xs) t * Kp ys t)
        = fun t => saw (t - a) * Kp ys t + Kp xs t * Kp ys t := by
      funext t; simp only [Kp, saw, List.map_cons, List.sum_cons]; ring
    have hb : ∀ (L : List ℝ), Measurable (Kp L) := Kp_meas
    rw [hfun, intervalIntegral.integral_add, integral_saw_Kp, ih]
    · simp
    · refine ii_of_bound ((saw_meas.comp (measurable_id.sub_const a)).mul (Kp_meas ys))
        (ys.length / 2) (fun t => ?_) 0 1
      show |saw (t - a) * Kp ys t| ≤ ys.length / 2
      rw [abs_mul]
      have h1 := abs_saw_le (t - a); have h2 := abs_Kp_le ys t
      have := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      nlinarith [abs_nonneg (Kp ys t)]
    · refine ii_of_bound ((Kp_meas xs).mul (Kp_meas ys)) (xs.length / 2 * (ys.length / 2))
        (fun t => ?_) 0 1
      show |Kp xs t * Kp ys t| ≤ _
      rw [abs_mul]
      exact mul_le_mul (abs_Kp_le xs t) (abs_Kp_le ys t) (abs_nonneg _) (by positivity)

lemma sum_map_half (L : List ℝ) (g : ℝ → ℝ) : (L.map fun b => g b / 2).sum = (L.map g).sum / 2 := by
  induction L with
  | nil => simp
  | cons b L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- **Energy identity.** `Σ_{k,l} B₂(x_k − x_l) = 2 ∫_0^1 K(t)² dt`. -/
theorem b2_energy_eq (xs : List ℝ) : energy xs = 2 * ∫ t in (0 : ℝ)..1, Kp xs t ^ 2 := by
  have : (fun t => Kp xs t ^ 2) = fun t => Kp xs t * Kp xs t := by funext t; ring
  rw [this, integral_Kp_mul]
  simp only [energy, sum_map_half]
  ring

/-- Energy bound from a uniform bound on `K`. -/
lemma energy_le_of_Kp (xs : List ℝ) (B : ℝ) (hB : ∀ t, |Kp xs t| ≤ B) : energy xs ≤ 2 * B ^ 2 := by
  rw [b2_energy_eq]
  have hii := ii_of_bound ((Kp_meas xs).pow_const 2) (xs.length / 2 * (xs.length / 2))
    (fun t => by
      rw [abs_pow, sq]
      exact mul_le_mul (abs_Kp_le xs t) (abs_Kp_le xs t) (abs_nonneg _) (by positivity)) 0 1
  have hmono := intervalIntegral.integral_mono_on zero_le_one hii
    (intervalIntegrable_const (c := B ^ 2)) (fun t _ => by
      have := hB t
      have h0 : 0 ≤ B := (abs_nonneg _).trans this
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2)
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hmono
  linarith

/-- **Energy, one starting point:** `E ≤ 2 (J + 7/2)²` for `n ≤ 2^J`. -/
theorem b2_energy_le_empty {xs : List ℝ} (hxs : GreedyFrom B2 [] xs) (J : ℕ)
    (hn : (xs.length : ℝ) ≤ 2 ^ J) : energy xs ≤ 2 * ((J : ℝ) + 7 / 2) ^ 2 := by
  apply energy_le_of_Kp
  intro t
  have := b2_slope_bound hxs J hn t
  simp only [slopeBound, List.length_nil, Nat.cast_zero] at this
  linarith

/-- **Energy, arbitrary initial list:** `E ≤ 2 (J + 3 + 19m/4)²` when `m ≥ 1`, `n ≥ 2m` and
`n ≤ m 2^J ≤ 2n`. -/
theorem b2_energy_le_repair {init xs : List ℝ} (hxs : GreedyFrom B2 init xs)
    (hm : 1 ≤ init.length) (hn : 2 * (init.length : ℝ) ≤ xs.length) (J : ℕ)
    (hJ1 : (xs.length : ℝ) ≤ init.length * 2 ^ J) (hJ2 : (init.length : ℝ) * 2 ^ J ≤ 2 * xs.length) :
    energy xs ≤ 2 * ((J : ℝ) + 3 + 19 / 4 * init.length) ^ 2 := by
  apply energy_le_of_Kp
  intro t
  set m : ℝ := (init.length : ℝ)
  set n : ℝ := (xs.length : ℝ)
  have hm1 : (1 : ℝ) ≤ m := by simp only [m]; exact_mod_cast hm
  have hd : m < n := by linarith
  have hdpos : 0 < n - m := by linarith
  have hp : (0 : ℝ) < 2 ^ J := by positivity
  have hT1 : m ^ 2 * 2 ^ J / (n - m) ≤ 4 * m := by
    rw [div_le_iff₀ hdpos]; nlinarith
  have hT2 : n / 2 ^ (J + 2) ≤ m / 4 := by
    rw [pow_add, div_le_iff₀ (by positivity)]; nlinarith
  have := b2_slope_bound_repair hxs hd J t
  linarith

end Circle
end GreedyDiscrepancy
