import GreedyDiscrepancy.EnergyLog
import GreedyDiscrepancy.CircleEnergy

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open MeasureTheory

/-! Pinned-grid energy bound (phase-long-certified-upper, part (i)):
if the slope function `Kp A` vanishes on a translated `H`-grid, then
`|Kp A| ≤ |A|/H` everywhere and `energy A ≤ 2 (|A|/H)²`. -/

theorem q1b_Kp_add_int (xs : List ℝ) (t : ℝ) (k : ℤ) : Kp xs (t + (k : ℝ)) = Kp xs t := by
  simp only [Kp, show ∀ x : ℝ, t + (k : ℝ) - x = t - x + (k : ℝ) by intro x; ring,
    Int.fract_add_intCast]

theorem q1b_arcCount_mono (xs : List ℝ) (α : ℝ) {ℓ ℓ' : ℝ} (h : ℓ ≤ ℓ') :
    arcCount xs α ℓ ≤ arcCount xs α ℓ' := by
  unfold arcCount
  apply List.countP_mono_left
  intro x _ hx
  simp only [decide_eq_true_eq] at hx ⊢
  linarith

theorem q1b_arcCount_le_length (xs : List ℝ) (α ℓ : ℝ) : arcCount xs α ℓ ≤ xs.length := by
  unfold arcCount; exact List.countP_le_length

/-- Pinning on a translated `H`-grid bounds the slope function by `|A|/H`. -/
theorem q1b_pinned_grid_Kp_bound (A : List ℝ) {H : ℕ} (hH : 0 < H) (s : ℝ)
    (hpin : ∀ k : ℕ, k < H → Kp A (s + k / H) = 0) (t : ℝ) :
    |Kp A t| ≤ A.length / H := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  set u := Int.fract (t - s) * H with hu
  have hu0 : 0 ≤ u := mul_nonneg (Int.fract_nonneg _) hHr.le
  have hu1 : u < H := by
    rw [hu]; nlinarith [Int.fract_lt_one (t - s)]
  set k : ℕ := ⌊u⌋₊ with hk
  have hkH : k < H := by
    have := Nat.floor_lt hu0 |>.mpr (by exact_mod_cast hu1 : u < (H : ℝ)); exact this
  have hk0 : (k : ℝ) ≤ u := Nat.floor_le hu0
  have hk1 : u < k + 1 := Nat.lt_floor_add_one u
  set α : ℝ := s + k / H with hα
  set ℓ : ℝ := (u - k) / H with hℓ
  have hℓ0 : 0 ≤ ℓ := div_nonneg (by linarith) hHr.le
  have hℓ1 : ℓ < 1 / H := by rw [hℓ]; exact div_lt_div_of_pos_right (by linarith) hHr
  have hH1 : (1 : ℝ) / H ≤ 1 := by rw [div_le_one hHr]; exact_mod_cast hH
  have hℓ1' : ℓ < 1 := lt_of_lt_of_le hℓ1 hH1
  -- t equals α + ℓ up to an integer
  have hαℓ : α + ℓ = s + Int.fract (t - s) := by
    rw [hα, hℓ, hu]; field_simp; ring
  have ht : t = α + ℓ + (⌊t - s⌋ : ℝ) := by
    have := Int.fract_add_floor (t - s)
    rw [hαℓ]; linarith
  have hKt : Kp A t = Kp A (α + ℓ) := by rw [ht, q1b_Kp_add_int]
  have harc := Kp_arc A α ℓ hℓ0 hℓ1'
  rw [hpin k hkH] at harc
  have hcount0 : (0 : ℝ) ≤ arcCount A α ℓ := Nat.cast_nonneg _
  have hla : (A.length : ℝ) * ℓ ≤ A.length / H := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hℓ1.le (Nat.cast_nonneg _)
  have hla0 : 0 ≤ (A.length : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg _) hℓ0
  -- the count in the arc of length ℓ is at most the count in the full cell, which is |A|/H
  have hcell : (arcCount A α ℓ : ℝ) ≤ A.length / H := by
    rcases Nat.lt_or_ge 1 H with h2 | h2
    · have hcl : 1 / (H : ℝ) < 1 := by
        rw [div_lt_one hHr]; exact_mod_cast h2
      have hnext : Kp A (α + 1 / H) = 0 := by
        rcases Nat.lt_or_ge (k + 1) H with hk2 | hk2
        · have := hpin (k + 1) hk2
          rw [hα, show s + k / H + 1 / H = s + ((k + 1 : ℕ) : ℝ) / H by push_cast; ring]
          exact this
        · have hk' : k + 1 = H := by omega
          have := hpin 0 hH
          rw [hα, show s + k / H + 1 / H = s + ((0 : ℕ) : ℝ) / H + ((1 : ℤ) : ℝ) by
            have : (k : ℝ) + 1 = H := by exact_mod_cast hk'
            push_cast; field_simp; linarith]
          rw [q1b_Kp_add_int]; exact this
      have hfull := Kp_arc A α (1 / H) (by positivity) hcl
      rw [hnext, hpin k hkH] at hfull
      have hmono : (arcCount A α ℓ : ℝ) ≤ arcCount A α (1 / H) := by
        exact_mod_cast q1b_arcCount_mono A α hℓ1.le
      have h3 : (arcCount A α (1 / H) : ℝ) = A.length * (1 / H) := by linarith
      rw [mul_one_div] at h3
      linarith
    · have hH1' : H = 1 := by omega
      subst hH1'
      simp only [Nat.cast_one, div_one]
      exact_mod_cast q1b_arcCount_le_length A α ℓ
  rw [hKt, abs_le]
  constructor <;> linarith

/-- Energy of a list pinned on a translated `H`-grid: `energy A ≤ 2 (|A|/H)²`. -/
theorem q1b_pinned_grid_energy (A : List ℝ) {H : ℕ} (hH : 0 < H) (s : ℝ)
    (hpin : ∀ k : ℕ, k < H → Kp A (s + k / H) = 0) :
    energy A ≤ 2 * ((A.length : ℝ) / H) ^ 2 := by
  rw [b2_energy_eq]
  have hb : ∀ t, Kp A t ^ 2 ≤ ((A.length : ℝ) / H) ^ 2 := fun t => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (q1b_pinned_grid_Kp_bound A hH s hpin t) 2
  have hi : ∫ t in (0 : ℝ)..1, Kp A t ^ 2 ≤ ∫ _t in (0 : ℝ)..1, ((A.length : ℝ) / H) ^ 2 :=
    intervalIntegral.integral_mono_on zero_le_one (Kp_sq_ii A 0 1) intervalIntegrable_const
      (fun t _ => hb t)
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hi
  linarith

end GreedyDiscrepancy.Circle

#print axioms GreedyDiscrepancy.Circle.q1b_Kp_add_int
#print axioms GreedyDiscrepancy.Circle.q1b_arcCount_mono
#print axioms GreedyDiscrepancy.Circle.q1b_arcCount_le_length
#print axioms GreedyDiscrepancy.Circle.q1b_pinned_grid_Kp_bound
#print axioms GreedyDiscrepancy.Circle.q1b_pinned_grid_energy
