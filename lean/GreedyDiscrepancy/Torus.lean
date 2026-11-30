import GreedyDiscrepancy.CircleLog

/-! The shifted Bernoulli kernel on the two-torus, represented by real lifts. -/

namespace GreedyDiscrepancy.Torus

open Circle MeasureTheory

abbrev Point := ℝ × ℝ

noncomputable def f (t : ℝ) : ℝ := 1 / 3 + B2 t

noncomputable def K (u : Point) : ℝ := f u.1 * f u.2 - 1 / 9

noncomputable def K0 (u : Point) : ℝ := B2 u.1 * B2 u.2

noncomputable def pot (k : Point → ℝ) (xs : List Point) (z : Point) : ℝ :=
  (xs.map fun x => k (z - x)).sum

def IsStep (k : Point → ℝ) (xs : List Point) (z : Point) : Prop :=
  ∀ u, pot k xs z ≤ pot k xs u

/-- A continuation stores its newest point first, as in `Circle.GreedyFrom`. -/
inductive GreedyFrom (k : Point → ℝ) (init : List Point) : List Point → Prop
  | base : GreedyFrom k init init
  | step {xs : List Point} {z : Point} :
      GreedyFrom k init xs → IsStep k xs z → GreedyFrom k init (z :: xs)

noncomputable def energy (k : Point → ℝ) (xs : List Point) : ℝ :=
  (xs.map (pot k xs)).sum

@[simp] lemma pot_nil (k : Point → ℝ) (z : Point) : pot k [] z = 0 := rfl

lemma pot_cons (k : Point → ℝ) (x : Point) (xs : List Point) (z : Point) :
    pot k (x :: xs) z = k (z - x) + pot k xs z := rfl

lemma sum_map_add {α : Type*} (xs : List α) (g h : α → ℝ) :
    (xs.map fun x => g x + h x).sum = (xs.map g).sum + (xs.map h).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma sum_map_sub {α : Type*} (xs : List α) (g h : α → ℝ) :
    (xs.map fun x => g x - h x).sum = (xs.map g).sum - (xs.map h).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma sum_map_mul_left {α : Type*} (xs : List α) (g : α → ℝ) (c : ℝ) :
    (xs.map fun x => c * g x).sum = c * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma sum_map_const {α : Type*} (xs : List α) (c : ℝ) :
    (xs.map fun _ => c).sum = xs.length * c := by simp [nsmul_eq_mul]

lemma sum_map_le {α : Type*} (xs : List α) {g h : α → ℝ}
    (hle : ∀ x ∈ xs, g x ≤ h x) : (xs.map g).sum ≤ (xs.map h).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hle x (by simp)) (ih fun y hy => hle y (by simp [hy]))

lemma energy_cons {k : Point → ℝ} (hk : ∀ u, k (-u) = k u)
    (xs : List Point) (z : Point) :
    energy k (z :: xs) = energy k xs + k 0 + 2 * pot k xs z := by
  simp only [energy, List.map_cons, List.sum_cons, pot_cons, sub_self]
  have hfun : pot k (z :: xs) = fun x => k (x - z) + pot k xs x := by
    funext x
    exact pot_cons k z xs x
  rw [hfun, sum_map_add]
  have he : (fun x => k (x - z)) = fun x => k (z - x) := by
    funext x
    rw [← neg_sub z x, hk]
  rw [he]
  change k 0 + pot k xs z + (pot k xs z + (xs.map (pot k xs)).sum) = _
  ring

lemma greedy_length_le {k : Point → ℝ} {init xs : List Point} (h : GreedyFrom k init xs) :
    init.length ≤ xs.length := by
  induction h with
  | base => rfl
  | step _ _ ih => exact ih.trans (Nat.le_succ _)

lemma B2_bounds (u : ℝ) : -(1 / 12) ≤ B2 u ∧ B2 u ≤ 1 / 6 := by
  have h0 := Int.fract_nonneg u
  have h1 := (Int.fract_lt_one u).le
  unfold B2
  constructor
  · nlinarith [sq_nonneg (Int.fract u - 1 / 2)]
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

lemma f_bounds (u : ℝ) : 1 / 4 ≤ f u ∧ f u ≤ 1 / 2 := by
  have := B2_bounds u
  unfold f
  constructor <;> linarith

lemma f_continuous : Continuous f := continuous_const.add B2_continuous

lemma f_periodic : Function.Periodic f 1 := fun u => by simp [f, B2_add_one]

lemma f_even (u : ℝ) : f (-u) = f u := by simp [f, B2_neg]

lemma f_zero : f 0 = 1 / 2 := by norm_num [f, B2]

lemma K_zero : K 0 = 5 / 36 := by change f 0 * f 0 - 1 / 9 = _; norm_num [f_zero]

lemma K_even (u : Point) : K (-u) = K u := by
  change f (-u.1) * f (-u.2) - 1 / 9 = _
  rw [f_even, f_even]
  rfl

lemma K_continuous : Continuous K :=
  ((f_continuous.comp continuous_fst).mul (f_continuous.comp continuous_snd)).sub continuous_const

lemma K_int_shift (u : Point) (a b : ℤ) : K (u + ((a : ℝ), (b : ℝ))) = K u := by
  change f (u.1 + a) * f (u.2 + b) - 1 / 9 = f u.1 * f u.2 - 1 / 9
  simpa only [mul_one] using congrArg₂ (fun x y => x * y - 1 / 9)
    (f_periodic.int_mul a u.1) (f_periodic.int_mul b u.2)

lemma K_le_diag (u : Point) : K u ≤ 5 / 36 := by
  have h₁ := f_bounds u.1
  have h₂ := f_bounds u.2
  have hp := mul_le_mul h₁.2 h₂.2 (show 0 ≤ f u.2 by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  unfold K
  linarith

lemma pot_continuous {k : Point → ℝ} (hc : Continuous k) (xs : List Point) :
    Continuous (pot k xs) := by
  induction xs with
  | nil => exact continuous_const
  | cons x xs ih => exact (hc.comp (continuous_id.sub continuous_const)).add ih

theorem exists_step (xs : List Point) : ∃ z, IsStep K xs z := by
  let cell : Set Point := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hc : IsCompact cell := isCompact_Icc.prod isCompact_Icc
  have hn : cell.Nonempty := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨z, _, hz⟩ := hc.exists_isMinOn hn (pot_continuous K_continuous xs).continuousOn
  refine ⟨z, fun u => ?_⟩
  let v : Point := (Int.fract u.1, Int.fract u.2)
  have hv : v ∈ cell :=
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
  have he (x : Point) : K (u - x) = K (v - x) := by
    have hu : u - x = (v - x) + ((⌊u.1⌋ : ℝ), (⌊u.2⌋ : ℝ)) := by
      apply Prod.ext
      · change u.1 - x.1 = Int.fract u.1 - x.1 + (⌊u.1⌋ : ℝ)
        rw [Int.fract]; ring
      · change u.2 - x.2 = Int.fract u.2 - x.2 + (⌊u.2⌋ : ℝ)
        rw [Int.fract]; ring
    rw [hu, K_int_shift]
  have hp : pot K xs u = pot K xs v := by
    unfold pot
    simp only [he]
  rw [hp]
  exact isMinOn_iff.mp hz v hv

theorem exists_greedyFrom (init : List Point) (n : ℕ) :
    ∃ xs, GreedyFrom K init xs ∧ xs.length = init.length + n := by
  induction n with
  | zero => exact ⟨init, GreedyFrom.base, by simp⟩
  | succ n ih =>
    obtain ⟨xs, hxs, hl⟩ := ih
    obtain ⟨z, hz⟩ := exists_step xs
    exact ⟨z :: xs, hxs.step hz, by simp [hl, Nat.add_assoc]⟩

lemma integral_f : ∫ u in (0 : ℝ)..1, f u = 1 / 3 := by
  unfold f
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (B2_continuous.intervalIntegrable _ _), B2_integral]
  norm_num

lemma integral_one_period {g : ℝ → ℝ} (hp : Function.Periodic g 1) (a : ℝ) :
    (∫ t in a..a+1, g t) = ∫ t in (0 : ℝ)..1, g t := by
  simpa using hp.intervalIntegral_add_eq a 0

lemma integral_shift {g : ℝ → ℝ} (hp : Function.Periodic g 1) (a : ℝ) :
    (∫ t in (0 : ℝ)..1, g (t - a)) = ∫ t in (0 : ℝ)..1, g t := by
  rw [intervalIntegral.integral_comp_sub_right, zero_sub, show 1 - a = -a + 1 by ring]
  exact integral_one_period hp _

lemma integral_f_shift (a : ℝ) : ∫ u in (0 : ℝ)..1, f (u - a) = 1 / 3 :=
  (integral_shift f_periodic a).trans integral_f

lemma integral_sum_map {α : Type*} (xs : List α) (g : α → ℝ → ℝ)
    (hg : ∀ x ∈ xs, IntervalIntegrable (g x) volume a b) :
    (∫ t in a..b, (xs.map fun x => g x t).sum) = (xs.map fun x => ∫ t in a..b, g x t).sum := by
  have hi : ∀ ys : List α, (∀ x ∈ ys, IntervalIntegrable (g x) volume a b) →
      IntervalIntegrable (fun t => (ys.map fun x => g x t).sum) volume a b := by
    intro ys hy
    induction ys with
    | nil => exact intervalIntegrable_const
    | cons y ys ih => exact (hy y (by simp)).add (ih fun x hx => hy x (by simp [hx]))
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [intervalIntegral.integral_add (hg x (by simp)) (hi xs fun y hy => hg y (by simp [hy])),
      ih fun y hy => hg y (by simp [hy])]

lemma integral_pot_snd (xs : List Point) (s : ℝ) :
    (∫ t in (0 : ℝ)..1, pot K xs (s, t)) =
      (xs.map fun x => f (s - x.1) / 3 - 1 / 9).sum := by
  unfold pot
  rw [integral_sum_map]
  · congr 1
    apply List.map_congr_left
    intro x _
    change (∫ t in (0 : ℝ)..1, (f (s - x.1) * f (t - x.2) - 1 / 9)) = _
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, integral_f_shift]
    · simp [div_eq_mul_inv]
    · exact (continuous_const.mul (f_continuous.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _
    · exact intervalIntegrable_const
  · intro x _
    exact (K_continuous.comp ((continuous_const.prodMk continuous_id).sub continuous_const)).intervalIntegrable _ _

lemma integral_pot (xs : List Point) :
    (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, pot K xs (s, t)) = 0 := by
  simp only [integral_pot_snd]
  rw [integral_sum_map]
  · have h (x : Point) : (∫ t in (0 : ℝ)..1, (f (t - x.1) / 3 - 1 / 9)) = 0 := by
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_div, integral_f_shift]
      · norm_num
      · exact ((f_continuous.comp (continuous_id.sub continuous_const)).div_const _).intervalIntegrable _ _
      · exact intervalIntegrable_const
    have he : (fun x : Point => ∫ t in (0 : ℝ)..1, (f (t - x.1) / 3 - 1 / 9)) = fun _ => 0 := funext h
    rw [he, sum_map_const, mul_zero]
  · intro x _
    exact (((f_continuous.comp (continuous_id.sub continuous_const)).div_const _).sub
      continuous_const).intervalIntegrable _ _

lemma step_pot_le_zero {xs : List Point} {z : Point} (hz : IsStep K xs z) :
    pot K xs z ≤ 0 := by
  have hc : Continuous fun s : ℝ => ∫ t in (0 : ℝ)..1, pot K xs (s,t) := by
    simp only [integral_pot_snd]
    clear hz
    induction xs with
    | nil => exact continuous_const
    | cons x xs ih =>
      exact (((f_continuous.comp (continuous_id.sub continuous_const)).div_const _).sub
        continuous_const).add ih
  have h (s : ℝ) : pot K xs z ≤ ∫ t in (0 : ℝ)..1, pot K xs (s,t) := by
    simpa using intervalIntegral.integral_mono_on (μ := volume) zero_le_one (intervalIntegrable_const (c := pot K xs z))
      (((pot_continuous K_continuous xs).comp ((continuous_const (y := s)).prodMk continuous_id)).intervalIntegrable _ _)
      (fun t _ => hz (s, t))
  have hi := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (intervalIntegrable_const (c := pot K xs z)) (hc.intervalIntegrable _ _) (fun s _ => h s)
  simpa [integral_pot] using hi

lemma energy_le_seed (xs : List Point) : energy K xs ≤ 5 / 36 * (xs.length : ℝ)^2 := by
  unfold energy
  calc
    _ ≤ (xs.map fun _ => (xs.length : ℝ) * (5 / 36)).sum := by
      apply sum_map_le
      intro x _
      unfold pot
      rw [← sum_map_const]
      exact sum_map_le xs fun _ _ => K_le_diag _
    _ = _ := by rw [sum_map_const]; ring

end GreedyDiscrepancy.Torus
