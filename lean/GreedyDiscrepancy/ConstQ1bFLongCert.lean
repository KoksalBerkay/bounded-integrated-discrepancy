import GreedyDiscrepancy.ConstQ1bFPinnedGrid
import GreedyDiscrepancy.OneSeedClosed

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open MeasureTheory

/-! phase-long-certified-upper, part (ii): summing the three energies.
`√energy` is subadditive under concatenation, and a one-seed binary history of
length `r ≤ 2^j` has energy at most `j/18 + 1/3`. -/

theorem q1b_Kp_append (A B : List ℝ) (t : ℝ) : Kp (A ++ B) t = Kp A t + Kp B t := by
  simp only [Kp, List.map_append, List.sum_append]

/-- An abstract square-root triangle inequality from the family of pointwise
weighted bounds. -/
theorem q1b_sqrt_le_of_weighted {X F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (h : ∀ c : ℝ, 0 < c → X ≤ (1 + c) * F + (1 + 1 / c) * G) :
    Real.sqrt X ≤ Real.sqrt F + Real.sqrt G := by
  have hsF := Real.sq_sqrt hF
  have hsG := Real.sq_sqrt hG
  have h0F := Real.sqrt_nonneg F
  have h0G := Real.sqrt_nonneg G
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rcases eq_or_lt_of_le hF with hF0 | hFp
  · -- F = 0: X ≤ (1 + 1/c) G for all c, hence X ≤ G
    rw [← hF0, Real.sqrt_zero, zero_add, Real.sq_sqrt hG]
    by_contra hX
    rw [not_le] at hX
    have hc : 0 < 2 * G / (X - G) + 1 := by
      have : 0 ≤ 2 * G / (X - G) := div_nonneg (by linarith) (by linarith)
      linarith
    have := h _ hc
    rw [← hF0, mul_zero, zero_add] at this
    have hXG : 0 < X - G := by linarith
    have key : (1 + 1 / (2 * G / (X - G) + 1)) * G < X := by
      have e : 1 / (2 * G / (X - G) + 1) = (X - G) / (2 * G + (X - G)) := by
        field_simp
      rw [e]
      rcases eq_or_lt_of_le hG with hG0 | hGp
      · rw [← hG0]; simp; linarith
      · have hd : 0 < 2 * G + (X - G) := by linarith
        have h5 : (X - G) * G / (2 * G + (X - G)) < X - G := by
          rw [div_lt_iff₀ hd]; nlinarith
        calc (1 + (X - G) / (2 * G + (X - G))) * G = G + (X - G) * G / (2 * G + (X - G)) := by ring
          _ < X := by linarith
    linarith
  · rcases eq_or_lt_of_le hG with hG0 | hGp
    · -- G = 0: X ≤ (1 + c) F for all c, hence X ≤ F
      rw [← hG0, Real.sqrt_zero, add_zero, Real.sq_sqrt hF]
      by_contra hX
      rw [not_le] at hX
      have hc : 0 < (X - F) / (2 * F) := div_pos (by linarith) (by linarith)
      have := h _ hc
      rw [← hG0, mul_zero, add_zero] at this
      have : (1 + (X - F) / (2 * F)) * F = F + (X - F) / 2 := by field_simp
      linarith
    · have hc : 0 < Real.sqrt G / Real.sqrt F := div_pos (Real.sqrt_pos.mpr hGp) (Real.sqrt_pos.mpr hFp)
      have := h _ hc
      have hsF' : Real.sqrt F ≠ 0 := (Real.sqrt_pos.mpr hFp).ne'
      have hsG' : Real.sqrt G ≠ 0 := (Real.sqrt_pos.mpr hGp).ne'
      have gen : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 →
          (1 + b / a) * a ^ 2 + (1 + 1 / (b / a)) * b ^ 2 = (a + b) ^ 2 := by
        intro a b ha hb; field_simp; ring
      have e := gen (Real.sqrt F) (Real.sqrt G) hsF' hsG'
      rw [hsF, hsG] at e
      linarith

/-- `√energy (A ++ B) ≤ √energy A + √energy B`. -/
theorem q1b_sqrt_energy_append (A B : List ℝ) :
    Real.sqrt (energy (A ++ B)) ≤ Real.sqrt (energy A) + Real.sqrt (energy B) := by
  rw [b2_energy_eq, b2_energy_eq A, b2_energy_eq B]
  apply q1b_sqrt_le_of_weighted
  · have : (0 : ℝ) ≤ ∫ t in (0 : ℝ)..1, Kp A t ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _)
    linarith
  · have : (0 : ℝ) ≤ ∫ t in (0 : ℝ)..1, Kp B t ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _)
    linarith
  intro c hc
  have hpt : ∀ t, Kp (A ++ B) t ^ 2 ≤ (1 + c) * Kp A t ^ 2 + (1 + 1 / c) * Kp B t ^ 2 := by
    intro t
    rw [q1b_Kp_append]
    have hsq : 0 ≤ (c * Kp A t - Kp B t) ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
    have e : (1 + c) * Kp A t ^ 2 + (1 + 1 / c) * Kp B t ^ 2 - (Kp A t + Kp B t) ^ 2 =
        (c * Kp A t - Kp B t) ^ 2 / c := by field_simp; ring
    linarith
  have hi := intervalIntegral.integral_mono_on (zero_le_one (α := ℝ)) (Kp_sq_ii (A ++ B) 0 1)
    (((Kp_sq_ii A 0 1).const_mul (1 + c)).add ((Kp_sq_ii B 0 1).const_mul (1 + 1 / c)))
    (fun t _ => hpt t)
  rw [intervalIntegral.integral_add ((Kp_sq_ii A 0 1).const_mul _) ((Kp_sq_ii B 0 1).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  linarith

/-- Three blocks. -/
theorem q1b_sqrt_energy_append3 (A B C : List ℝ) :
    Real.sqrt (energy (A ++ B ++ C)) ≤
      Real.sqrt (energy A) + Real.sqrt (energy B) + Real.sqrt (energy C) :=
  (q1b_sqrt_energy_append (A ++ B) C).trans (by linarith [q1b_sqrt_energy_append A B])

/-- The one-seed energy of a length `r ≤ 2^j` is at most `j/18 + 1/3`. -/
theorem q1b_e_le_depth (r j : ℕ) (hr : r ≤ 2 ^ j) : e r ≤ j / 18 + 1 / 3 := by
  rw [e_closed, ← (summable_gS_phase r).sum_add_tsum_nat_add j]
  have h1 : ∑ q ∈ Finset.range j, gS (phase r q) ≤ j / 18 := by
    calc ∑ q ∈ Finset.range j, gS (phase r q) ≤ ∑ _q ∈ Finset.range j, (1 / 18 : ℝ) :=
          Finset.sum_le_sum fun q _ => gS_le _
      _ = j / 18 := by simp; ring
  have hb : ∀ q : ℕ, gS (phase r (q + j)) ≤ 1 / 6 * (1 / 2) ^ q := by
    intro q
    obtain ⟨h0, h1⟩ := phase_mem r (q + j)
    have hp := phase_le r (q + j)
    have hrr : (r : ℝ) ≤ 2 ^ j := by exact_mod_cast hr
    have : gS (phase r (q + j)) ≤ phase r (q + j) / 3 := by unfold gS; nlinarith
    calc gS (phase r (q + j)) ≤ phase r (q + j) / 3 := this
      _ ≤ (r : ℝ) / 2 ^ (q + j + 1) / 3 := by linarith
      _ ≤ (2 : ℝ) ^ j / 2 ^ (q + j + 1) / 3 := by gcongr
      _ = 1 / 6 * (1 / 2) ^ q := by rw [one_div_pow, pow_succ, pow_add]; field_simp; ring
  have hs : Summable fun q : ℕ => gS (phase r (q + j)) :=
    (summable_nat_add_iff j).mpr (summable_gS_phase r)
  have h2 : ∑' q : ℕ, gS (phase r (q + j)) ≤ 1 / 3 := by
    calc ∑' q : ℕ, gS (phase r (q + j)) ≤ ∑' q : ℕ, 1 / 6 * (1 / 2 : ℝ) ^ q :=
          hs.tsum_le_tsum hb (summable_geometric_two.mul_left _)
      _ = 1 / 3 := by rw [tsum_mul_left, tsum_geometric_two]; norm_num
  linarith

/-- The displayed combination: with a pinned block, a complete grid block of energy
`1/6` and a binary fragment of energy at most `j/18 + 1/3`,
`√E ≤ √2·a/H + 1/√6 + √(j/18 + 1/3)`. -/
theorem q1b_long_cert_combine (A G F : List ℝ) {H : ℕ} (hH : 0 < H) (s : ℝ)
    (hpin : ∀ k : ℕ, k < H → Kp A (s + k / H) = 0) (hG : energy G = 1 / 6)
    {j : ℕ} (hF : energy F ≤ j / 18 + 1 / 3) :
    Real.sqrt (energy (A ++ G ++ F)) ≤
      Real.sqrt 2 * (A.length / H) + 1 / Real.sqrt 6 + Real.sqrt (j / 18 + 1 / 3) := by
  refine (q1b_sqrt_energy_append3 A G F).trans ?_
  have hA := q1b_pinned_grid_energy A hH s hpin
  have hA' : Real.sqrt (energy A) ≤ Real.sqrt 2 * (A.length / H) := by
    calc Real.sqrt (energy A) ≤ Real.sqrt (2 * ((A.length : ℝ) / H) ^ 2) := Real.sqrt_le_sqrt hA
      _ = Real.sqrt 2 * (A.length / H) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  have hG' : Real.sqrt (energy G) = 1 / Real.sqrt 6 := by
    rw [hG, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_one]
  have hF' := Real.sqrt_le_sqrt hF
  linarith

end GreedyDiscrepancy.Circle

#print axioms GreedyDiscrepancy.Circle.q1b_Kp_append
#print axioms GreedyDiscrepancy.Circle.q1b_sqrt_le_of_weighted
#print axioms GreedyDiscrepancy.Circle.q1b_sqrt_energy_append
#print axioms GreedyDiscrepancy.Circle.q1b_sqrt_energy_append3
#print axioms GreedyDiscrepancy.Circle.q1b_e_le_depth
#print axioms GreedyDiscrepancy.Circle.q1b_long_cert_combine
