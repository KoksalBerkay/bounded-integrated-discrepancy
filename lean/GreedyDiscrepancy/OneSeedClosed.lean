import GreedyDiscrepancy.OneSeed

/-!
# A closed formula for the one-seed greedy energy

With `t_j(n) = (n mod 2^{j+1}) / 2^{j+1}`, `‖·‖` the distance to the nearest integer and
`g(t) = t/3 - t²/2`,
`e(n) = ∑_{j ≥ 0} g(min(t_j(n), 1 - t_j(n)))` (`e_closed`).
Each term is at most `g(1/3) = 1/18`, which explains the sharp coefficient `1/18` scale by scale.
-/

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

/-- The scale profile `g(t) = t/3 - t²/2`. -/
noncomputable def gS (t : ℝ) : ℝ := t / 3 - t ^ 2 / 2

/-- The phase of `n` at scale `2^{-(j+1)}`, folded to `[0, 1/2]`. -/
noncomputable def phase (n j : ℕ) : ℝ :=
  min (((n % 2 ^ (j + 1) : ℕ) : ℝ) / 2 ^ (j + 1)) (1 - ((n % 2 ^ (j + 1) : ℕ) : ℝ) / 2 ^ (j + 1))

lemma gS_le (t : ℝ) : gS t ≤ 1 / 18 := by
  unfold gS; nlinarith [sq_nonneg (t - 1 / 3)]

lemma phase_mem (n j : ℕ) : 0 ≤ phase n j ∧ phase n j ≤ 1 / 2 := by
  have hN : (0 : ℝ) < 2 ^ (j + 1) := by positivity
  have hlt : ((n % 2 ^ (j + 1) : ℕ) : ℝ) < 2 ^ (j + 1) := by
    have := Nat.mod_lt n (show 0 < 2 ^ (j + 1) by positivity); exact_mod_cast this
  set t := ((n % 2 ^ (j + 1) : ℕ) : ℝ) / 2 ^ (j + 1)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by rw [div_lt_one hN]; exact hlt
  unfold phase
  constructor
  · exact le_min ht0 (by linarith)
  · rcases le_total t (1 - t) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith

lemma gS_phase_nonneg (n j : ℕ) : 0 ≤ gS (phase n j) := by
  obtain ⟨h0, h1⟩ := phase_mem n j; unfold gS; nlinarith

lemma phase_le (n j : ℕ) : phase n j ≤ (n : ℝ) / 2 ^ (j + 1) := by
  have hN : (0 : ℝ) < 2 ^ (j + 1) := by positivity
  unfold phase
  refine (min_le_left _ _).trans ?_
  apply div_le_div_of_nonneg_right _ hN.le
  exact_mod_cast Nat.mod_le n _

lemma summable_gS_phase (n : ℕ) : Summable fun j => gS (phase n j) := by
  refine Summable.of_nonneg_of_le (fun j => gS_phase_nonneg n j) (fun j => ?_)
    ((summable_geometric_two.mul_left ((n : ℝ) / 6)))
  obtain ⟨h0, h1⟩ := phase_mem n j
  have hp := phase_le n j
  have : gS (phase n j) ≤ phase n j / 3 := by unfold gS; nlinarith
  calc gS (phase n j) ≤ phase n j / 3 := this
    _ ≤ (n : ℝ) / 2 ^ (j + 1) / 3 := by linarith
    _ = (n : ℝ) / 6 * (1 / 2) ^ j := by rw [one_div_pow, pow_succ]; field_simp; ring

/-- The closed form. -/
noncomputable def eClosed (n : ℕ) : ℝ := ∑' j, gS (phase n j)

lemma phase_zero_even (r : ℕ) : phase (2 * r) 0 = 0 := by
  unfold phase; simp [Nat.mul_mod_right]

lemma phase_succ_even (r j : ℕ) : phase (2 * r) (j + 1) = phase r j := by
  unfold phase
  have h : (2 * r) % 2 ^ (j + 1 + 1) = 2 * (r % 2 ^ (j + 1)) := by
    rw [pow_succ, mul_comm (2 ^ (j + 1)) 2, Nat.mul_mod_mul_left]
  rw [h]; push_cast
  rw [pow_succ]
  congr 1 <;> field_simp <;> ring

lemma phase_zero_odd (r : ℕ) : phase (2 * r + 1) 0 = 1 / 2 := by
  unfold phase
  have : (2 * r + 1) % 2 ^ (0 + 1) = 1 := by simp [Nat.add_mod]
  rw [this]; norm_num

/-- Midpoint identity for the folded phase at one scale. -/
lemma gS_phase_odd (r j : ℕ) :
    gS (phase (2 * r + 1) (j + 1)) =
      (gS (phase r j) + gS (phase (r + 1) j)) / 2 + 1 / (8 * (4 : ℝ) ^ (j + 1)) := by
  set N := 2 ^ (j + 1) with hNdef
  have hNpos : 0 < N := by positivity
  set ρ := r % N with hρ
  have hρlt : ρ < N := Nat.mod_lt r hNpos
  obtain ⟨K, hK⟩ : 2 ∣ N := by rw [hNdef, pow_succ]; exact dvd_mul_left 2 _
  have hdiv := Nat.div_add_mod r N
  have hmid : (2 * r + 1) % 2 ^ (j + 1 + 1) = 2 * ρ + 1 := by
    have e1 : 2 ^ (j + 1 + 1) = N * 2 := by rw [hNdef, pow_succ]
    have e2 : 2 * r + 1 = N * 2 * (r / N) + (2 * ρ + 1) := by
      have h' := hdiv; rw [← hρ] at h'
      have : N * 2 * (r / N) = 2 * (N * (r / N)) := by ring
      rw [this]; generalize N * (r / N) = q at h' ⊢; omega
    rw [e1, e2, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hNcast : (N : ℝ) = (2 : ℝ) ^ (j + 1) := by rw [hNdef]; push_cast; rfl
  have hN2 : ((2 : ℝ) ^ (j + 1 + 1)) = 2 * N := by rw [hNdef, pow_succ]; push_cast; ring
  have h4 : (4 : ℝ) ^ (j + 1) = (N : ℝ) ^ 2 := by
    rw [hNdef]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hcur : phase r j = min ((ρ : ℝ) / N) (1 - (ρ : ℝ) / N) := by
    unfold phase; rw [← hNdef, ← hρ, hNcast]
  have hnext : phase (r + 1) j = min (((ρ : ℝ) + 1) / N) (1 - ((ρ : ℝ) + 1) / N) := by
    unfold phase; rw [← hNdef]
    rcases Nat.lt_or_ge (ρ + 1) N with hlt | hge
    · have : (r + 1) % N = ρ + 1 := by
        have e : r + 1 = N * (r / N) + (ρ + 1) := by
          have h' := hdiv; rw [← hρ] at h'; generalize N * (r / N) = q at h' ⊢; omega
        rw [e, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hlt
      rw [this, hNcast]; push_cast; rfl
    · have hρN : ρ + 1 = N := by omega
      have : (r + 1) % N = 0 := by
        have e : r + 1 = N * (r / N + 1) := by
          rw [mul_add, mul_one]
          have h' := hdiv; rw [← hρ] at h'; generalize N * (r / N) = q at h' ⊢; omega
        rw [e, Nat.mul_mod_right]
      rw [this, hNcast]
      have hv : ((ρ : ℝ) + 1) / N = 1 := by
        rw [div_eq_one_iff_eq hNr.ne']; exact_mod_cast hρN
      rw [← hNcast, hv]; simp
  have hmidph : phase (2 * r + 1) (j + 1) =
      min ((2 * (ρ : ℝ) + 1) / (2 * N)) (1 - (2 * (ρ : ℝ) + 1) / (2 * N)) := by
    unfold phase; rw [hmid, hN2]; push_cast; ring_nf
  rw [hmidph, hcur, hnext, h4]
  have hρr : (ρ : ℝ) + 1 ≤ N := by exact_mod_cast hρlt
  have h2N : (0 : ℝ) < 2 * N := by positivity
  by_cases hA : 2 * ρ + 2 ≤ N
  · have hAr : 2 * (ρ : ℝ) + 2 ≤ N := by exact_mod_cast hA
    have hu : (ρ : ℝ) / N ≤ 1 / 2 := by rw [div_le_iff₀ hNr]; linarith
    have hv : ((ρ : ℝ) + 1) / N ≤ 1 / 2 := by rw [div_le_iff₀ hNr]; linarith
    have hm : (2 * (ρ : ℝ) + 1) / (2 * N) ≤ 1 / 2 := by rw [div_le_iff₀ h2N]; linarith
    rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith)]
    unfold gS; field_simp; ring
  · have hB : N ≤ 2 * ρ := by omega
    have hBr : (N : ℝ) ≤ 2 * ρ := by exact_mod_cast hB
    have hu : 1 / 2 ≤ (ρ : ℝ) / N := by rw [le_div_iff₀ hNr]; linarith
    have hv : 1 / 2 ≤ ((ρ : ℝ) + 1) / N := by rw [le_div_iff₀ hNr]; linarith
    have hm : 1 / 2 ≤ (2 * (ρ : ℝ) + 1) / (2 * N) := by rw [le_div_iff₀ h2N]; linarith
    rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right (by linarith)]
    unfold gS; field_simp; ring

lemma eClosed_even (r : ℕ) : eClosed (2 * r) = eClosed r := by
  unfold eClosed
  rw [(summable_gS_phase (2 * r)).tsum_eq_zero_add, phase_zero_even]
  simp_rw [phase_succ_even]
  simp [gS]

lemma hasSum_quarter : HasSum (fun j : ℕ => 1 / (8 * (4 : ℝ) ^ (j + 1))) (1 / 24) := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 32)
  have e1 : (fun j : ℕ => 1 / (8 * (4 : ℝ) ^ (j + 1))) = fun i : ℕ => 1 / 32 * (1 / 4 : ℝ) ^ i := by
    funext j; rw [one_div_pow, pow_succ]; field_simp; ring
  have e2 : (1 : ℝ) / 24 = 1 / 32 * (1 - 1 / 4)⁻¹ := by norm_num
  rw [e1, e2]; exact h

lemma eClosed_odd (r : ℕ) : eClosed (2 * r + 1) = (eClosed r + eClosed (r + 1)) / 2 + 1 / 12 := by
  unfold eClosed
  rw [(summable_gS_phase (2 * r + 1)).tsum_eq_zero_add, phase_zero_odd]
  simp_rw [gS_phase_odd]
  have hs1 := summable_gS_phase r; have hs2 := summable_gS_phase (r + 1)
  rw [Summable.tsum_add ((hs1.add hs2).div_const 2) hasSum_quarter.summable, tsum_div_const,
    Summable.tsum_add hs1 hs2, hasSum_quarter.tsum_eq]
  unfold gS; ring

lemma eClosed_zero : eClosed 0 = 0 := by
  unfold eClosed; simp [phase, gS]

lemma eClosed_one : eClosed 1 = 1 / 6 := by
  unfold eClosed
  have hph : ∀ j : ℕ, phase 1 j = 1 / 2 ^ (j + 1) := by
    intro j; unfold phase
    have h1 : 1 % 2 ^ (j + 1) = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero j))
    rw [h1]; push_cast
    apply min_eq_left
    have : (2 : ℝ) ≤ 2 ^ (j + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [le_sub_iff_add_le, ← two_mul, mul_one_div, div_le_one (by positivity)]; linarith
  simp_rw [hph]
  have h1 := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 6)
  have h2 := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 8)
  have h := h1.sub h2
  have e : (fun j : ℕ => gS (1 / 2 ^ (j + 1))) =
      fun j : ℕ => 1 / 6 * (1 / 2 : ℝ) ^ j - 1 / 8 * (1 / 4 : ℝ) ^ j := by
    funext j
    have h4 : (1 / 4 : ℝ) ^ j = ((1 / 2 : ℝ) ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hy : (1 : ℝ) / 2 ^ (j + 1) = (1 / 2 : ℝ) ^ j / 2 := by
      rw [one_div_pow, pow_succ]; field_simp
    rw [h4, hy]; unfold gS; ring
  rw [e, h.tsum_eq]; norm_num

/-- **Closed formula for the one-seed energy.** -/
theorem e_closed (n : ℕ) : e n = ∑' j, gS (phase n j) := by
  show e n = eClosed n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp [eClosed_zero]
      · rw [e_even, eClosed_even]; exact ih r (by omega)
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp [eClosed_one]
      · rw [e_odd, eClosed_odd, ih r (by omega), ih (r + 1) (by omega)]

/-- Each scale contributes at most `1/18`. -/
theorem e_scale_term_le (n j : ℕ) : gS (phase n j) ≤ 1 / 18 := gS_le _

end GreedyDiscrepancy.Circle
