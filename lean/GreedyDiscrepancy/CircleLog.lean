import GreedyDiscrepancy.Circle
import GreedyDiscrepancy.LogStarFrom
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The Bernoulli kernel: bounded potential and logarithmic discrepancy

`B₂(u) = {u}² − {u} + 1/6` is the kernel of Brown–Steinerberger's example
(arXiv:1908.11228, §1). It satisfies `Kernel B2 1`, is continuous and has mean zero, so
`circle_pot_bounded` applies: `|Σ_k B₂(t − x_k)| ≤ 1 + m/2`.

For greedy sequences from the empty start we also prove logarithmic discrepancy on the
circle (`b2_arc_discrepancy`): if `n ≤ 2^J`, every arc `(α, α+ℓ]` contains
`nℓ ± (2J + 7)` points. The proof is the second-difference argument of
"Greedy L² sequences have logarithmic star discrepancy", run on `Q = −pot/2`, with the
boundedness of the potential in place of the envelopes.
-/

namespace GreedyDiscrepancy
namespace Circle

/-- The periodic Bernoulli kernel `B₂(u) = {u}² − {u} + 1/6`. -/
noncomputable def B2 (u : ℝ) : ℝ := Int.fract u ^ 2 - Int.fract u + 1 / 6

lemma B2_eq_on {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : B2 u = u ^ 2 - u + 1 / 6 := by
  rcases h1.lt_or_eq with h1 | rfl
  · have : Int.fract u = u := Int.fract_eq_self.mpr ⟨h0, h1⟩
    simp [B2, this]
  · simp [B2]

lemma B2_add_one (u : ℝ) : B2 (u + 1) = B2 u := by simp [B2]

lemma B2_kernel : Kernel B2 1 where
  periodic := B2_add_one
  convex := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hxy : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc 0 1) hx hy ha hb hab
    rw [B2_eq_on hxy.1 hxy.2, B2_eq_on hx.1 hx.2, B2_eq_on hy.1 hy.2]
    simp only [smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  slope0 := by
    intro w h0 h1
    rw [B2_eq_on (u := w) h0 h1, B2_eq_on (u := 0) le_rfl zero_le_one]
    nlinarith [sq_nonneg w]
  slope1 := by
    intro w h0 h1
    rw [B2_eq_on (u := 1 - w) (by linarith) (by linarith), B2_eq_on (u := 0) le_rfl zero_le_one]
    nlinarith [sq_nonneg w]

lemma B2_continuous : Continuous B2 := by
  have h : ContinuousOn (fun u : ℝ => u ^ 2 - u + 1 / 6) (Set.Icc 0 1) :=
    (by fun_prop : Continuous fun u : ℝ => u ^ 2 - u + 1 / 6).continuousOn
  exact ContinuousOn.comp_fract'' h (by norm_num)

lemma B2_integral : ∫ u in (0 : ℝ)..1, B2 u = 0 := by
  have hcongr : Set.EqOn B2 (fun u : ℝ => u ^ 2 - u + 1 / 6) (Set.uIcc 0 1) := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact B2_eq_on hu.1 hu.2
  rw [intervalIntegral.integral_congr hcongr]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub]
  · simp [integral_pow]
    norm_num
  all_goals (apply Continuous.intervalIntegrable; fun_prop)

/-- **Brown–Steinerberger's example kernel.** Every greedy sequence for `B₂` started from an
arbitrary list of `m` points has `|Σ_k B₂(t − x_k)| ≤ 1 + m/2` for all `t` and all times. -/
theorem b2_pot_bounded {init xs : List ℝ} (hxs : GreedyFrom B2 init xs) (t : ℝ) :
    |pot B2 xs t| ≤ 1 + 1 / 2 * init.length :=
  circle_pot_bounded B2_kernel B2_continuous B2_integral hxs t

/-! ## Slopes of `Q = −pot/2` -/

lemma fract_add_cases (r ℓ : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    (r + ℓ < 1 ∧ Int.fract (r + ℓ) = r + ℓ) ∨ (1 ≤ r + ℓ ∧ Int.fract (r + ℓ) = r + ℓ - 1) := by
  rcases lt_or_ge (r + ℓ) 1 with h | h
  · left; exact ⟨h, Int.fract_eq_self.mpr ⟨by linarith, h⟩⟩
  · right
    refine ⟨h, ?_⟩
    rw [Int.fract_eq_iff]
    refine ⟨by linarith, by linarith, 1, by push_cast; ring⟩

/-- One term, to the right: `φ = −B₂/2` lies above its right tangent minus `h²/2`. -/
lemma term_right (u h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    h * (1 / 2 - Int.fract u) - h ^ 2 / 2 ≤ -B2 (u + h) / 2 - -B2 u / 2 := by
  have hr0 := Int.fract_nonneg u
  have hr1 := Int.fract_lt_one u
  set r := Int.fract u
  have hfu : Int.fract (u + h) = Int.fract (r + h) := by
    have hfl := Int.fract_add_floor u
    rw [show u + h = (r + h) + (⌊u⌋ : ℝ) by linarith]
    exact Int.fract_add_intCast _ _
  unfold B2
  rw [hfu]
  rcases fract_add_cases r h hr0 hr1 h0 h1 with ⟨_, he⟩ | ⟨hge, he⟩
  · rw [he]; nlinarith
  · rw [he]; nlinarith

lemma B2_neg (u : ℝ) : B2 (-u) = B2 u := by
  unfold B2
  by_cases hz : Int.fract u = 0
  · have : Int.fract (-u) = 0 := Int.fract_neg_eq_zero.mpr hz
    rw [this, hz]
  · rw [Int.fract_neg hz]; ring

/-- One term, to the left. -/
lemma term_left (u h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    -B2 u / 2 - -B2 (u - h) / 2 ≤ h * (Int.fract (-u) - 1 / 2) + h ^ 2 / 2 := by
  have := term_right (-u) h h0 h1
  rw [show -u + h = -(u - h) by ring, B2_neg, B2_neg] at this
  linarith

/-- `Q = −pot/2`. -/
noncomputable def Qp (xs : List ℝ) (t : ℝ) : ℝ := -pot B2 xs t / 2

/-- Right slope `Σ (1/2 − {t − x_k})`. -/
noncomputable def Kp (xs : List ℝ) (t : ℝ) : ℝ := (xs.map fun x => 1 / 2 - Int.fract (t - x)).sum

/-- Left slope `Σ ({x_k − t} − 1/2)`. -/
noncomputable def Km (xs : List ℝ) (t : ℝ) : ℝ := (xs.map fun x => Int.fract (x - t) - 1 / 2).sum

lemma Qp_right (xs : List ℝ) (t h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    h * Kp xs t - xs.length * h ^ 2 / 2 ≤ Qp xs (t + h) - Qp xs t := by
  induction xs with
  | nil => simp [Qp, Kp, pot_nil]
  | cons x xs ih =>
    have := term_right (t - x) h h0 h1
    simp only [Qp, Kp, pot_cons, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [show t + h - x = t - x + h by ring]
    nlinarith

lemma Qp_left (xs : List ℝ) (t h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    Qp xs t - Qp xs (t - h) ≤ h * Km xs t + xs.length * h ^ 2 / 2 := by
  induction xs with
  | nil => simp [Qp, Km, pot_nil]
  | cons x xs ih =>
    have := term_left (t - x) h h0 h1
    simp only [Qp, Km, pot_cons, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [show t - h - x = t - x - h by ring, show -(t - x) = x - t by ring] at *
    nlinarith

lemma fract_add_fract_neg_le (v : ℝ) : Int.fract v + Int.fract (-v) ≤ 1 := by
  by_cases hz : Int.fract v = 0
  · rw [hz]; have := Int.fract_lt_one (-v); linarith
  · rw [Int.fract_neg hz]; linarith

lemma Km_le_Kp (xs : List ℝ) (t : ℝ) : Km xs t ≤ Kp xs t := by
  induction xs with
  | nil => simp [Km, Kp]
  | cons x xs ih =>
    simp only [Km, Kp, List.map_cons, List.sum_cons] at ih ⊢
    have := fract_add_fract_neg_le (t - x)
    rw [show -(t - x) = x - t by ring] at this
    linarith

/-! ## Second differences and oscillation of `Q` -/

variable {init xs : List ℝ}

/-- `Q = −pot/2` has second differences `≤ (m+2) h`, where `m` is the size of the initial list. -/
lemma Qp_secondDiff (hxs : GreedyFrom B2 init xs) (c : ℝ) :
    SecondDiffBoundCE (fun u => Qp xs (u + c)) ((init.length : ℝ) + 2) 0 := by
  intro t h hh h0 h1
  have hm : (0 : ℝ) ≤ init.length := by positivity
  rcases hh.eq_or_lt with rfl | hpos
  · simp only [add_zero, sub_zero, mul_zero]; linarith
  have hc := circle_chord B2_kernel hxs (t - h + c) (t + c) (t + h + c)
    (by linarith) (by linarith) (by linarith) (by linarith)
  simp only [chordGap] at hc
  have e1 : t + h + c - (t + c) = h := by ring
  have e2 : t + c - (t - h + c) = h := by ring
  have e3 : t + h + c - (t - h + c) = 2 * h := by ring
  rw [e1, e2, e3, Real.sqrt_mul_self hpos.le] at hc
  have key : (h * -pot B2 xs (t - h + c) + h * -pot B2 xs (t + h + c)) / (2 * h)
      = (-pot B2 xs (t - h + c) + -pot B2 xs (t + h + c)) / 2 := by
    field_simp
  rw [key] at hc
  simp only [Qp]
  nlinarith

lemma Qp_osc (hxs : GreedyFrom B2 init xs) (s t : ℝ) :
    Qp xs t - Qp xs s ≤ (1 + init.length / 2) / 2 := by
  have := circle_osc B2_kernel hxs t s
  simp only [Qp]
  linarith

/-! ## Logarithmic discrepancy -/

lemma two_pow_bound (J : ℕ) {n : ℝ} (hn : n ≤ 2 ^ J) :
    n * (1 / 2 ^ (J + 1)) ≤ 1 / 2 := by
  have hp : (0 : ℝ) < 2 ^ J := by positivity
  rw [pow_succ, mul_one_div, div_le_iff₀ (by positivity)]
  nlinarith

lemma half_scale (J : ℕ) : (1 : ℝ) / 2 ^ (J + 1) ≤ 1 / 2 := by
  have : (2 : ℝ) ≤ 2 ^ (J + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (J + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- The bound on the centred discrepancy: `(m+2)(J/2+1) + m/2 + 3/2`. -/
noncomputable def slopeBound (m J : ℕ) : ℝ := ((m : ℝ) + 2) * ((J : ℝ) / 2 + 1) + (m : ℝ) / 2 + 3 / 2

/-- Upper bound on the right slope. -/
lemma Kp_le (hxs : GreedyFrom B2 init xs) (J : ℕ) (hn : (xs.length : ℝ) ≤ 2 ^ J) (t₀ : ℝ) :
    Kp xs t₀ ≤ slopeBound init.length J := by
  set h : ℝ := 1 / 2 ^ (J + 1) with hh
  have hpos : 0 < h := by positivity
  have hJ : (1 / 2 : ℝ) = 2 ^ J * h := by
    rw [hh, pow_succ]; field_simp
  have hnh := two_pow_bound J hn
  rw [← hh] at hnh
  have hhalf : h ≤ 1 / 2 := half_scale J
  set G : ℝ → ℝ := fun u => Qp xs (u + (t₀ - 1 / 2))
  have hS := Qp_secondDiff hxs (t₀ - 1 / 2)
  have hslope := Qp_right xs t₀ h hpos.le (by linarith)
  have hbase : h * (Kp xs t₀ - 1 / 2) ≤ G (1 / 2 + h) - G (1 / 2) := by
    simp only [G]
    rw [show 1 / 2 + h + (t₀ - 1 / 2) = t₀ + h by ring, show (1 / 2 : ℝ) + (t₀ - 1 / 2) = t₀ by ring]
    nlinarith
  have hd := dyadic_left_E G _ 0 hS (1 / 2) h (Kp xs t₀) J hpos hJ (by linarith) hbase
  have hosc := Qp_osc hxs (t₀ - 1 / 2) t₀
  simp only [G] at hd
  rw [show (1 / 2 : ℝ) + (t₀ - 1 / 2) = t₀ by ring, show (0 : ℝ) + (t₀ - 1 / 2) = t₀ - 1 / 2 by ring,
    zero_mul, sub_zero] at hd
  unfold slopeBound
  nlinarith

/-- Lower bound on the left slope. -/
lemma Km_ge (hxs : GreedyFrom B2 init xs) (J : ℕ) (hn : (xs.length : ℝ) ≤ 2 ^ J) (t₀ : ℝ) :
    -slopeBound init.length J ≤ Km xs t₀ := by
  set h : ℝ := 1 / 2 ^ (J + 1) with hh
  have hpos : 0 < h := by positivity
  have hJ : 1 - (1 / 2 : ℝ) = 2 ^ J * h := by
    rw [hh, pow_succ]; field_simp; norm_num
  have hnh := two_pow_bound J hn
  rw [← hh] at hnh
  have hhalf : h ≤ 1 / 2 := half_scale J
  set G : ℝ → ℝ := fun u => Qp xs (u + (t₀ - 1 / 2))
  have hS := Qp_secondDiff hxs (t₀ - 1 / 2)
  have hslope := Qp_left xs t₀ h hpos.le (by linarith)
  have hbase : G (1 / 2) - G (1 / 2 - h) ≤ h * (-(-Km xs t₀) + 1 / 2) := by
    simp only [G]
    rw [show (1 / 2 : ℝ) + (t₀ - 1 / 2) = t₀ by ring,
      show 1 / 2 - h + (t₀ - 1 / 2) = t₀ - h by ring]
    nlinarith
  have hd := dyadic_right_E G _ 0 hS (1 / 2) h (-Km xs t₀) J hpos hJ (by linarith) hbase
  have hosc := Qp_osc hxs (t₀ + 1 / 2) t₀
  simp only [G] at hd
  rw [show (1 : ℝ) + (t₀ - 1 / 2) = t₀ + 1 / 2 by ring,
    show (1 / 2 : ℝ) + (t₀ - 1 / 2) = t₀ by ring, zero_mul, add_zero] at hd
  unfold slopeBound
  nlinarith

/-- The centred discrepancy `Kp` is bounded by `slopeBound m J` in absolute value. -/
theorem b2_slope_bound (hxs : GreedyFrom B2 init xs) (J : ℕ) (hn : (xs.length : ℝ) ≤ 2 ^ J)
    (t : ℝ) : |Kp xs t| ≤ slopeBound init.length J := by
  rw [abs_le]
  exact ⟨(Km_ge hxs J hn t).trans (Km_le_Kp xs t), Kp_le hxs J hn t⟩

/-- Number of points in the arc `(α, α + ℓ]` of the circle. -/
noncomputable def arcCount (xs : List ℝ) (α ℓ : ℝ) : ℕ :=
  xs.countP fun x => decide (1 - ℓ ≤ Int.fract (α - x))

lemma Kp_arc (xs : List ℝ) (α ℓ : ℝ) (h0 : 0 ≤ ℓ) (h1 : ℓ < 1) :
    Kp xs (α + ℓ) - Kp xs α = (arcCount xs α ℓ : ℝ) - xs.length * ℓ := by
  induction xs with
  | nil => simp [Kp, arcCount]
  | cons x xs ih =>
    simp only [Kp, arcCount, List.map_cons, List.sum_cons, List.countP_cons,
      List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    have hr0 := Int.fract_nonneg (α - x)
    have hr1 := Int.fract_lt_one (α - x)
    have hshift : Int.fract (α + ℓ - x) = Int.fract (Int.fract (α - x) + ℓ) := by
      have hfl := Int.fract_add_floor (α - x)
      rw [show α + ℓ - x = (Int.fract (α - x) + ℓ) + (⌊α - x⌋ : ℝ) by linarith]
      exact Int.fract_add_intCast _ _
    rw [hshift]
    rcases fract_add_cases (Int.fract (α - x)) ℓ hr0 hr1 h0 h1.le with ⟨hlt, he⟩ | ⟨hge, he⟩
    · rw [he]
      have : ¬ (1 - ℓ ≤ Int.fract (α - x)) := by linarith
      simp only [this, decide_false, Bool.false_eq_true, if_false, Nat.cast_zero, add_zero]
      linarith
    · rw [he]
      have : 1 - ℓ ≤ Int.fract (α - x) := by linarith
      simp only [this, decide_true, if_true, Nat.cast_one]
      linarith

/-- **Logarithmic discrepancy for the Bernoulli kernel, arbitrary initial lists.** Let the
list `xs` (of length `n ≤ 2^J`) be obtained from an arbitrary initial list of `m` points by
greedy steps for `B₂`, with any tie-breaking. Then every arc `(α, α+ℓ]` of the circle contains
`nℓ ± ((m+2)(J+2) + m + 3)` of the points. -/
theorem b2_arc_discrepancy (hxs : GreedyFrom B2 init xs) (J : ℕ)
    (hn : (xs.length : ℝ) ≤ 2 ^ J) (α ℓ : ℝ) (h0 : 0 ≤ ℓ) (h1 : ℓ < 1) :
    |(arcCount xs α ℓ : ℝ) - xs.length * ℓ| ≤
      ((init.length : ℝ) + 2) * (J + 2) + init.length + 3 := by
  rw [← Kp_arc xs α ℓ h0 h1]
  have a := b2_slope_bound hxs J hn (α + ℓ)
  have b := b2_slope_bound hxs J hn α
  unfold slopeBound at a b
  rw [abs_le] at a b ⊢
  constructor <;> nlinarith

/-- From the empty start (equivalently, any first point): `nℓ ± (2J + 7)`. -/
theorem b2_arc_discrepancy_empty {xs : List ℝ} (hxs : GreedyFrom B2 [] xs) (J : ℕ)
    (hn : (xs.length : ℝ) ≤ 2 ^ J) (α ℓ : ℝ) (h0 : 0 ≤ ℓ) (h1 : ℓ < 1) :
    |(arcCount xs α ℓ : ℝ) - xs.length * ℓ| ≤ 2 * J + 7 := by
  have := b2_arc_discrepancy hxs J hn α ℓ h0 h1
  simp only [List.length_nil, Nat.cast_zero, zero_add] at this
  linarith

end Circle
end GreedyDiscrepancy
