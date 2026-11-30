import GreedyDiscrepancy.CircleEnergy
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Exact greedy Bernoulli energy from the empty list

Antipodal pairs reduce both the greedy rule and the energy to a sequence at half
the length. The resulting scalar recurrence gives the sharp logarithmic bounds
by following the changes in adjacent values under dyadic refinement.
-/

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

/-- The common energy of greedy Bernoulli configurations of size `n`. -/
noncomputable def e : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 6
  | n + 2 =>
    if (n + 2) % 2 = 0 then e ((n + 2) / 2)
    else (e ((n + 2) / 2) + e ((n + 3) / 2)) / 2 + 1 / 12
termination_by n => n
decreasing_by all_goals omega

@[simp] theorem e_zero : e 0 = 0 := by rw [e]

@[simp] theorem e_one : e 1 = 1 / 6 := by rw [e]

theorem e_even (r : ℕ) : e (2 * r) = e r := by
  cases r with
  | zero => rfl
  | succ r =>
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, e, if_pos (by omega),
      show (2 * r + 2) / 2 = r + 1 by omega]

theorem e_odd (r : ℕ) : e (2 * r + 1) = (e r + e (r + 1)) / 2 + 1 / 12 := by
  cases r with
  | zero => norm_num
  | succ r =>
    rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, e, if_neg (by omega),
      show (2 * r + 1 + 2) / 2 = r + 1 by omega,
      show (2 * r + 1 + 3) / 2 = r + 1 + 1 by omega]

private theorem B2_zero_value : B2 0 = 1 / 6 := by simp [B2]

private theorem B2_half_value : B2 (1 / 2) = -1 / 12 := by
  rw [B2_eq_on (by norm_num) (by norm_num)]
  norm_num

/-- The Bernoulli duplication identity for an antipodal pair. -/
theorem B2_duplication (t : ℝ) : B2 t + B2 (t + 1 / 2) = B2 (2 * t) / 2 := by
  set r := Int.fract t
  have h0 : 0 ≤ r := Int.fract_nonneg t
  have h1 : r < 1 := Int.fract_lt_one t
  have ht : t = r + (⌊t⌋ : ℤ) := (Int.fract_add_floor t).symm
  have hu : B2 t = B2 r := by
    conv_lhs => rw [ht]
    exact B2_kernel.int_shift r _
  have hv : B2 (t + 1 / 2) = B2 (r + 1 / 2) := by
    rw [show t + 1 / 2 = (r + 1 / 2) + (⌊t⌋ : ℤ) by linarith, B2_kernel.int_shift]
  have hw : B2 (2 * t) = B2 (2 * r) := by
    rw [show 2 * t = 2 * r + ((2 * ⌊t⌋ : ℤ) : ℝ) by push_cast; linarith,
      B2_kernel.int_shift]
  rw [hu, hv, hw, B2_eq_on h0 h1.le]
  by_cases hr : r ≤ 1 / 2
  · rw [B2_eq_on (by linarith : 0 ≤ r + 1 / 2) (by linarith),
      B2_eq_on (by linarith : 0 ≤ 2 * r) (by linarith)]
    ring
  · rw [show r + 1 / 2 = (r - 1 / 2) + 1 by ring, B2_add_one,
      show 2 * r = (2 * r - 1) + 1 by ring, B2_add_one,
      B2_eq_on (by linarith : 0 ≤ r - 1 / 2) (by linarith),
      B2_eq_on (by linarith : 0 ≤ 2 * r - 1) (by linarith)]
    ring

private theorem B2_eq_min_iff (t : ℝ) :
    B2 t = -1 / 12 ↔ Int.fract t = 1 / 2 := by
  have hs : B2 t = (Int.fract t - 1 / 2) ^ 2 - 1 / 12 := by unfold B2; ring
  rw [hs]
  constructor
  · intro h
    have hz : (Int.fract t - 1 / 2) * (Int.fract t - 1 / 2) = 0 := by linarith
    exact sub_eq_zero.mp (mul_self_eq_zero.mp hz)
  · intro h
    rw [h]
    norm_num

private theorem B2_min_le (t : ℝ) : -1 / 12 ≤ B2 t := by
  unfold B2
  nlinarith [sq_nonneg (Int.fract t - 1 / 2)]

private theorem energy_insert (a : ℝ) (xs : List ℝ) :
    energy (a :: xs) = energy xs + 1 / 6 + 2 * pot B2 xs a := by
  have heven (b : ℝ) : B2 (b - a) = B2 (a - b) := by
    rw [show b - a = -(a - b) by ring, B2_neg]
  unfold energy pot
  simp only [List.map_cons, List.sum_cons, sub_self, B2_zero_value, heven]
  rw [List.sum_map_add]
  ring

/-- Consecutive antipodal pairs and their doubled representatives, newest first. -/
private inductive AntipodalPairs : List ℝ → List ℝ → Prop
  | nil : AntipodalPairs [] []
  | cons {a b : ℝ} {xs ys : List ℝ} (pairs : AntipodalPairs xs ys)
      (antipode : Int.fract (b - a) = 1 / 2) : AntipodalPairs (b :: a :: xs) (2 * a :: ys)

private theorem AntipodalPairs.length_eq {xs ys : List ℝ} (h : AntipodalPairs xs ys) :
    xs.length = 2 * ys.length := by
  induction h
  case nil => rfl
  case cons ih =>
    simp only [List.length_cons] at *
    omega

private theorem antipode_shift {a b : ℝ} (h : Int.fract (b - a) = 1 / 2) (t : ℝ) :
    B2 (t - b) = B2 (t - a + 1 / 2) := by
  have hba := Int.fract_add_floor (b - a)
  rw [h] at hba
  rw [show t - b = (t - a + 1 / 2) + ((-⌊b - a⌋ - 1 : ℤ) : ℝ) by push_cast; linarith,
    B2_kernel.int_shift]

private theorem AntipodalPairs.potential {xs ys : List ℝ} (h : AntipodalPairs xs ys) (t : ℝ) :
    pot B2 xs t = pot B2 ys (2 * t) / 2 := by
  induction h with
  | nil => simp [pot_nil]
  | @cons a b xs ys _ hab ih =>
    simp only [pot_cons, ih, antipode_shift hab t]
    rw [show 2 * t - 2 * a = 2 * (t - a) by ring]
    linarith [B2_duplication (t - a)]

private theorem AntipodalPairs.half_turn {xs ys : List ℝ} (h : AntipodalPairs xs ys) (t : ℝ) :
    pot B2 xs (t + 1 / 2) = pot B2 xs t := by
  simp only [h.potential]
  rw [show 2 * (t + 1 / 2) = 2 * t + ((1 : ℤ) : ℝ) by norm_num; ring,
    pot_int_shift B2_kernel]

private theorem AntipodalPairs.pot_antipode {a b : ℝ} {xs ys : List ℝ}
    (h : AntipodalPairs xs ys) (hab : Int.fract (b - a) = 1 / 2) :
    pot B2 xs b = pot B2 xs a := by
  have hba := Int.fract_add_floor (b - a)
  rw [hab] at hba
  rw [show b = (a + 1 / 2) + (⌊b - a⌋ : ℤ) by linarith,
    pot_int_shift B2_kernel, h.half_turn]

private theorem AntipodalPairs.energy_eq {xs ys : List ℝ} (h : AntipodalPairs xs ys) :
    energy xs = energy ys := by
  induction h with
  | nil => rfl
  | @cons a b xs ys pairs hab ih =>
    rw [energy_insert b, energy_insert a, energy_insert (2 * a), pot_cons,
      (B2_eq_min_iff _).2 hab, pairs.pot_antipode hab, pairs.potential, ih]
    ring

private theorem AntipodalPairs.step_iff {xs ys : List ℝ} (h : AntipodalPairs xs ys) (a : ℝ) :
    IsStep B2 xs a ↔ IsStep B2 ys (2 * a) := by
  constructor
  · intro ha u
    have hle := ha (u / 2)
    rw [h.potential, h.potential, show 2 * (u / 2) = u by ring] at hle
    linarith
  · intro ha u
    rw [h.potential, h.potential]
    exact div_le_div_of_nonneg_right (ha (2 * u)) (by norm_num)

private theorem AntipodalPairs.next_antipode {a b : ℝ} {xs ys : List ℝ}
    (h : AntipodalPairs xs ys) (ha : IsStep B2 xs a) (hb : IsStep B2 (a :: xs) b) :
    Int.fract (b - a) = 1 / 2 := by
  have hb' := hb (a + 1 / 2)
  rw [pot_cons, pot_cons, h.half_turn, show a + 1 / 2 - a = 1 / 2 by ring,
    B2_half_value] at hb'
  exact (B2_eq_min_iff _).1 (by linarith [B2_min_le (b - a), ha b])

private theorem greedy_pair_structure {xs : List ℝ} (h : GreedyFrom B2 [] xs) :
    (∃ ys, GreedyFrom B2 [] ys ∧ AntipodalPairs xs ys) ∨
    (∃ a zs ys, xs = a :: zs ∧ GreedyFrom B2 [] ys ∧ AntipodalPairs zs ys ∧
      IsStep B2 ys (2 * a)) := by
  induction h with
  | base => exact Or.inl ⟨[], .base, .nil⟩
  | @step xs b _ hb ih =>
    rcases ih with ⟨ys, hy, hp⟩ | ⟨a, zs, ys, rfl, hy, hp, ha⟩
    · exact Or.inr ⟨b, xs, ys, rfl, hy, hp, (hp.step_iff b).1 hb⟩
    · exact Or.inl ⟨_, hy.step ha, hp.cons (hp.next_antipode ((hp.step_iff a).2 ha) hb)⟩

/-- The energy is independent of all greedy choices, including the first point. -/
theorem oneSeed_energy {xs : List ℝ} (h : GreedyFrom B2 [] xs) : energy xs = e xs.length := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    rcases greedy_pair_structure h with ⟨ys, hy, hp⟩ | ⟨a, zs, ys, rfl, hy, hp, ha⟩
    · have hl := hp.length_eq
      rw [← hn, hp.energy_eq, hl, e_even]
      cases ys with
      | nil =>
        change (0 : ℝ) = e 0
        rw [e_zero]
      | cons y ys =>
        exact ih _ (by simp only [List.length_cons] at hl ⊢; omega) hy rfl
    · have hl := hp.length_eq
      rw [← hn, List.length_cons, hl, e_odd, energy_insert, hp.energy_eq, hp.potential]
      cases ys with
      | nil =>
        change (0 : ℝ) + 1 / 6 + 2 * (pot B2 [] (2 * a) / 2) = (e 0 + e 1) / 2 + 1 / 12
        norm_num [pot_nil]
      | cons y ys =>
        have hsmall : (y :: ys).length < n := by simp only [List.length_cons] at hl hn ⊢; omega
        have hnext : (2 * a :: y :: ys).length < n := by
          simp only [List.length_cons] at hl hn ⊢
          omega
        have h₀ := ih _ hsmall hy rfl
        have h₁ := ih _ hnext (hy.step ha) rfl
        rw [energy_insert, h₀] at h₁
        change _ = e ((y :: ys).length + 1) at h₁
        rw [h₀]
        linarith only [h₁]

theorem e_pow (j : ℕ) : e (2 ^ j) = 1 / 6 := by
  induction j with
  | zero => exact e_one
  | succ j ih => rw [pow_succ', e_even, ih]

theorem e_nonneg (n : ℕ) : 0 ≤ e n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 1
    · interval_cases n <;> norm_num
    · rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · have hn : n = 2 * (n / 2) := by omega
        rw [hn, e_even]
        exact ih _ (by omega)
      · have hn : n = 2 * (n / 2) + 1 := by omega
        rw [hn, e_odd]
        linarith [ih (n / 2) (by omega), ih (n / 2 + 1) (by omega)]

private noncomputable def energyDifference (n : ℕ) : ℝ := e (n + 1) - e n

private theorem difference_even (n : ℕ) :
    energyDifference (2 * n) = energyDifference n / 2 + 1 / 12 := by
  unfold energyDifference
  rw [e_odd, e_even]
  ring

private theorem difference_odd (n : ℕ) :
    energyDifference (2 * n + 1) = energyDifference n / 2 - 1 / 12 := by
  unfold energyDifference
  rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, e_even, e_odd]
  ring

private theorem difference_bound (n : ℕ) : |energyDifference n| ≤ 1 / 6 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      norm_num [energyDifference, abs_of_nonneg]
    · have h := abs_le.mp (ih (n / 2) (by omega))
      rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · rw [show n = 2 * (n / 2) by omega, difference_even, abs_le]
        constructor <;> linarith
      · rw [show n = 2 * (n / 2) + 1 by omega, difference_odd, abs_le]
        constructor <;> linarith

private theorem difference_even_nonneg (n : ℕ) : 0 ≤ energyDifference (2 * n) := by
  rw [difference_even]
  linarith [(abs_le.mp (difference_bound n)).1]

private theorem difference_odd_nonpos (n : ℕ) : energyDifference (2 * n + 1) ≤ 0 := by
  rw [difference_odd]
  linarith [(abs_le.mp (difference_bound n)).2]

/-- The mean of the two endpoints of an interval, corrected by one sixth of their gap. -/
private noncomputable def intervalScore (n : ℕ) : ℝ :=
  (e n + e (n + 1)) / 2 + |energyDifference n| / 6

private theorem score_even (n : ℕ) :
    intervalScore (2 * n) = intervalScore n + 1 / 12 -
      (2 * |energyDifference (2 * n)| + |energyDifference n|) / 6 := by
  rw [intervalScore, intervalScore, e_even, e_odd, abs_of_nonneg (difference_even_nonneg n),
    difference_even]
  unfold energyDifference
  ring

private theorem score_odd (n : ℕ) :
    intervalScore (2 * n + 1) = intervalScore n + 1 / 12 -
      (2 * |energyDifference (2 * n + 1)| + |energyDifference n|) / 6 := by
  rw [intervalScore, intervalScore, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, e_even, e_odd,
    abs_of_nonpos (difference_odd_nonpos n), difference_odd]
  unfold energyDifference
  ring

private theorem score_even_le (n : ℕ) : intervalScore (2 * n) ≤ intervalScore n + 1 / 18 := by
  rw [score_even, abs_of_nonneg (difference_even_nonneg n), difference_even]
  linarith [neg_le_abs (energyDifference n)]

private theorem score_odd_le (n : ℕ) : intervalScore (2 * n + 1) ≤ intervalScore n + 1 / 18 := by
  rw [score_odd, abs_of_nonpos (difference_odd_nonpos n), difference_odd]
  linarith [le_abs_self (energyDifference n)]

private theorem score_even_eq (n : ℕ) (hn : energyDifference n ≤ 0) :
    intervalScore (2 * n) = intervalScore n + 1 / 18 := by
  rw [score_even, abs_of_nonneg (difference_even_nonneg n), abs_of_nonpos hn, difference_even]
  ring

private theorem score_odd_eq (n : ℕ) (hn : 0 ≤ energyDifference n) :
    intervalScore (2 * n + 1) = intervalScore n + 1 / 18 := by
  rw [score_odd, abs_of_nonpos (difference_odd_nonpos n), abs_of_nonneg hn, difference_odd]
  ring

private theorem score_bounds (n : ℕ) :
    intervalScore n - 1 / 9 ≤ e n ∧ e n ≤ intervalScore n + 1 / 18 := by
  have hd := difference_bound n
  have hlo := neg_le_abs (energyDifference n)
  have hhi := le_abs_self (energyDifference n)
  unfold intervalScore
  unfold energyDifference at hlo hhi hd ⊢
  constructor <;> linarith

private theorem score_zero : intervalScore 0 = 1 / 9 := by
  norm_num [intervalScore, energyDifference, abs_of_nonneg]

private theorem score_le_dyadic (J n : ℕ) (hn : n < 2 ^ J) :
    intervalScore n ≤ (J : ℝ) / 18 + 1 / 9 := by
  induction J generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    norm_num [score_zero]
  | succ J ih =>
    rw [pow_succ] at hn
    have hparent := ih (n / 2) (by omega)
    have hrefine : intervalScore n ≤ intervalScore (n / 2) + 1 / 18 := by
      rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · have h := score_even_le (n / 2)
        rwa [show 2 * (n / 2) = n by omega] at h
      · have h := score_odd_le (n / 2)
        rwa [show 2 * (n / 2) + 1 = n by omega] at h
    push_cast
    linarith

/-- Uniform logarithmic upper bound with the sharp leading coefficient. -/
theorem e_upper (n : ℕ) (hn : 1 ≤ n) : e n ≤ Real.logb 2 (n : ℝ) / 18 + 2 / 9 := by
  have hlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    simpa [Real.logb_pow] using hmono
  have hscore := score_le_dyadic (Nat.log 2 n + 1) n
    (Nat.lt_pow_succ_log_self (by norm_num) n)
  push_cast at hscore
  linarith [(score_bounds n).2]

/-- The alternating binary digits of one third select the child with the maximal score gain. -/
private theorem score_one_third (J : ℕ) :
    intervalScore (2 ^ (J + 1) / 3) = ((J : ℝ) + 2) / 18 ∧
      ((2 ^ (J + 1) % 3 = 1 ∧ energyDifference (2 ^ (J + 1) / 3) ≤ 0) ∨
        (2 ^ (J + 1) % 3 = 2 ∧ 0 ≤ energyDifference (2 ^ (J + 1) / 3))) := by
  induction J with
  | zero => norm_num [score_zero, energyDifference]
  | succ J ih =>
    have hpow : 2 ^ (J + 1 + 1) = 2 ^ (J + 1) * 2 := pow_succ _ _
    obtain ⟨hs, ⟨hm, hd⟩ | ⟨hm, hd⟩⟩ := ih
    · have hn : 2 ^ (J + 1 + 1) / 3 = 2 * (2 ^ (J + 1) / 3) := by omega
      rw [hn, score_even_eq _ hd, hs]
      refine ⟨by push_cast; ring, Or.inr ⟨by omega, difference_even_nonneg _⟩⟩
    · have hn : 2 ^ (J + 1 + 1) / 3 = 2 * (2 ^ (J + 1) / 3) + 1 := by omega
      rw [hn, score_odd_eq _ hd, hs]
      refine ⟨by push_cast; ring, Or.inl ⟨by omega, difference_odd_nonpos _⟩⟩

/-- The lengths `⌊2^J/3⌋` attain the logarithmic upper coefficient up to a constant. -/
theorem e_lower (J : ℕ) (hJ : 2 ≤ J) : (J : ℝ) / 18 - 1 / 18 ≤ e (2 ^ J / 3) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, J = j + 1 := ⟨J - 1, by omega⟩
  push_cast
  linarith [(score_one_third j).1, (score_bounds (2 ^ (j + 1) / 3)).1]

open Filter

private theorem log_nat_tendsto : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem pow_two_tendsto : Tendsto (fun J : ℕ => 2 ^ J : ℕ → ℕ) atTop atTop := by
  refine tendsto_atTop.2 fun N => eventually_atTop.2 ⟨N, fun J hJ => ?_⟩
  exact hJ.trans Nat.lt_two_pow_self.le

private theorem one_third_tendsto : Tendsto (fun J : ℕ => 2 ^ J / 3 : ℕ → ℕ) atTop atTop := by
  refine tendsto_atTop.2 fun N => eventually_atTop.2 ⟨3 * N, fun J hJ => ?_⟩
  have hpow : J < 2 ^ J := Nat.lt_two_pow_self
  omega

private theorem ratio_nonneg (n : ℕ) : 0 ≤ e n / Real.log (n : ℝ) :=
  div_nonneg (e_nonneg n) (Real.log_natCast_nonneg n)

private theorem ratio_eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, e n / Real.log (n : ℝ) ≤ 1 / (18 * Real.log 2) + ε := by
  filter_upwards [tendsto_atTop.1 log_nat_tendsto (max 1 ((2 / 9) / ε)),
    (eventually_ge_atTop 1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n)] with n hlog hn
  have hpos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hlog)
  have herror := (div_le_iff₀ hε).1 ((le_max_right _ _).trans hlog)
  have h := e_upper n hn
  rw [div_le_iff₀ hpos]
  change e n ≤ Real.log (n : ℝ) / Real.log 2 / 18 + 2 / 9 at h
  calc
    e n ≤ Real.log (n : ℝ) / Real.log 2 / 18 + 2 / 9 := h
    _ ≤ (1 / (18 * Real.log 2) + ε) * Real.log (n : ℝ) := by
      rw [show Real.log (n : ℝ) / Real.log 2 / 18 =
        1 / (18 * Real.log 2) * Real.log (n : ℝ) by ring]
      linarith

private theorem ratio_frequently_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, 1 / (18 * Real.log 2) - ε ≤ e n / Real.log (n : ℝ) := by
  apply one_third_tendsto.frequently
  apply Eventually.frequently
  filter_upwards [tendsto_atTop.1 (log_nat_tendsto.comp one_third_tendsto) (max 1 ((1 / 18) / ε)),
    (eventually_ge_atTop 2 : ∀ᶠ J : ℕ in atTop, 2 ≤ J),
    tendsto_atTop.1 one_third_tendsto 1] with J hlog hJ hn
  let n : ℕ := 2 ^ J / 3
  change _ ≤ Real.log (n : ℝ) at hlog
  change 1 ≤ n at hn
  change 1 / (18 * Real.log 2) - ε ≤ e n / Real.log (n : ℝ)
  have hpos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hlog)
  have herror := (div_le_iff₀ hε).1 ((le_max_right _ _).trans hlog)
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ J := by
    exact_mod_cast Nat.div_le_self (2 ^ J) 3
  have hlog_le : Real.log (n : ℝ) ≤ (J : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast hn.trans_lt' Nat.zero_lt_one) hpow
  have hscale : 1 / (18 * Real.log 2) * Real.log (n : ℝ) ≤ (J : ℝ) / 18 := by
    calc
      _ ≤ 1 / (18 * Real.log 2) * ((J : ℝ) * Real.log 2) := by
        exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = _ := by field_simp
  rw [le_div_iff₀ hpos]
  have h := e_lower J hJ
  change (J : ℝ) / 18 - 1 / 18 ≤ e n at h
  linarith

private theorem ratio_frequently_le {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, e n / Real.log (n : ℝ) ≤ ε := by
  apply pow_two_tendsto.frequently
  apply Eventually.frequently
  filter_upwards [tendsto_atTop.1 (log_nat_tendsto.comp pow_two_tendsto) (max 1 ((1 / 6) / ε))]
    with J hlog
  change max 1 ((1 / 6) / ε) ≤ Real.log ((2 ^ J : ℕ) : ℝ) at hlog
  have hpos := zero_lt_one.trans_le ((le_max_left _ _).trans hlog)
  have herror := (div_le_iff₀ hε).1 ((le_max_right _ _).trans hlog)
  change e (2 ^ J) / Real.log ((2 ^ J : ℕ) : ℝ) ≤ ε
  rw [e_pow, div_le_iff₀ hpos]
  linarith

/-- The sharp upper accumulation value on the natural logarithmic scale. -/
theorem e_limsup :
    Filter.limsup (fun n : ℕ => e n / Real.log (n : ℝ)) atTop = 1 / (18 * Real.log 2) := by
  rw [Filter.limsup_eq]
  have hbounded : BddBelow {a : ℝ | ∀ᶠ n : ℕ in atTop, e n / Real.log (n : ℝ) ≤ a} := by
    refine ⟨0, ?_⟩
    intro a ha
    obtain ⟨n, hn⟩ := (show ∀ᶠ n : ℕ in atTop, e n / Real.log (n : ℝ) ≤ a from ha).exists
    exact (ratio_nonneg n).trans hn
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    exact csInf_le hbounded (ratio_eventually_le hε)
  · have hnonempty : {a : ℝ | ∀ᶠ n : ℕ in atTop, e n / Real.log (n : ℝ) ≤ a}.Nonempty :=
      ⟨_, ratio_eventually_le zero_lt_one⟩
    apply le_csInf hnonempty
    intro a ha
    change ∀ᶠ n : ℕ in atTop, e n / Real.log (n : ℝ) ≤ a at ha
    by_contra h
    have hlt := lt_of_not_ge h
    obtain ⟨n, hl, hu⟩ := ((ratio_frequently_ge (half_pos (sub_pos.mpr hlt))).and_eventually ha).exists
    linarith

/-- The lower accumulation value is attained along the powers of two in the limit. -/
theorem e_liminf :
    Filter.liminf (fun n : ℕ => e n / Real.log (n : ℝ)) atTop = 0 := by
  rw [Filter.liminf_eq]
  have hzero : (0 : ℝ) ∈ {a : ℝ | ∀ᶠ n : ℕ in atTop, a ≤ e n / Real.log (n : ℝ)} :=
    Eventually.of_forall ratio_nonneg
  have hbound : ∀ a ∈ {a : ℝ | ∀ᶠ n : ℕ in atTop, a ≤ e n / Real.log (n : ℝ)}, a ≤ 0 := by
    intro a ha
    change ∀ᶠ n : ℕ in atTop, a ≤ e n / Real.log (n : ℝ) at ha
    by_contra h
    have hpos := lt_of_not_ge h
    obtain ⟨n, hu, hl⟩ := ((ratio_frequently_le (half_pos hpos)).and_eventually ha).exists
    linarith
  exact le_antisymm (csSup_le ⟨0, hzero⟩ hbound) (le_csSup ⟨0, hbound⟩ hzero)

/-- The normalized energies of any choice of greedy configurations have sharp limits
superior and inferior. -/
theorem oneSeed_energy_limits (xs : ℕ → List ℝ) (hgreedy : ∀ n, GreedyFrom B2 [] (xs n))
    (hlength : ∀ n, (xs n).length = n) :
    Filter.limsup (fun n : ℕ => energy (xs n) / Real.log (n : ℝ)) atTop = 1 / (18 * Real.log 2) ∧
    Filter.liminf (fun n : ℕ => energy (xs n) / Real.log (n : ℝ)) atTop = 0 := by
  have h : (fun n : ℕ => energy (xs n) / Real.log (n : ℝ)) = fun n => e n / Real.log (n : ℝ) := by
    funext n
    rw [oneSeed_energy (hgreedy n), hlength n]
  rw [h]
  exact ⟨e_limsup, e_liminf⟩

end GreedyDiscrepancy.Circle
