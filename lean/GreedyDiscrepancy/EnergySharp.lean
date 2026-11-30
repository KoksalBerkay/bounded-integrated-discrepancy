import GreedyDiscrepancy.EnergySharpCells
import GreedyDiscrepancy.EnergySharpCover
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Finset

private def shiftPotential (Q : ℝ → ℝ) (a : ℝ) : ℝ → ℝ := fun t => Q (a + t)

private lemma sum_range_translate (f : ℕ → ℝ) (D s : ℕ) (hf : ∀ r, f (r + D) = f r) :
    (∑ r ∈ range D, f (r + s)) = ∑ r ∈ range D, f r := by
  have hl := sum_range_add f D s
  have hr := sum_range_add f s D
  rw [add_comm s D] at hr
  have he (r : ℕ) : f (D + r) = f r := by rw [add_comm D r, hf]
  simp only [he] at hl
  have hs := hl.symm.trans hr
  have hshift : (∑ r ∈ range D, f (r + s)) = ∑ r ∈ range D, f (s + r) :=
    sum_congr rfl fun r _ => by rw [add_comm r s]
  rw [hshift]
  linarith only [hs]

private lemma d2_shift_cell (Q : ℝ → ℝ) (a x : ℝ) (N : ℕ) :
    Haar.d2 (shiftPotential Q (a + 1 / (N : ℝ))) N x =
      Haar.d2 (shiftPotential Q a) N (x + 1) := by
  unfold Haar.d2 shiftPotential
  have he (y : ℝ) : a + 1 / (N : ℝ) + y / N = a + (y + 1) / N := by
    rw [add_div]
    ring
  simp only [he]
  rw [show x - 1 + 1 = x + 1 - 1 by ring]

private lemma d2_add_period (Q : ℝ → ℝ) (hQ : ∀ u, Q (u + 1) = Q u)
    (N : ℕ) (hN : (N : ℝ) ≠ 0) (x : ℝ) :
    Haar.d2 Q N (x + N) = Haar.d2 Q N x := by
  unfold Haar.d2
  rw [show x + N + 1 = x + 1 + N by ring, show x + N - 1 = x - 1 + N by ring]
  simp only [add_div (c := (N : ℝ)), div_self hN, hQ]

/-- Shifting by one fine cell exchanges the odd and even slope jumps. -/
private lemma level_pair (Q : ℝ → ℝ) (hQ : ∀ u, Q (u + 1) = Q u) (a : ℝ) (j : ℕ) :
    Haar.level (shiftPotential Q a) j +
      Haar.level (shiftPotential Q (a + 1 / ((2 : ℝ) ^ (j + 1)))) j =
      1 / (2 * (2 : ℝ) ^ (j + 1)) *
        ∑ i ∈ range (2 ^ (j + 1)), (Haar.d2 (shiftPotential Q a) (2 ^ (j + 1)) i) ^ 2 := by
  let M : ℕ := 2 ^ j
  let N : ℕ := 2 ^ (j + 1)
  have hNM : N = 2 * M := by dsimp [N, M]; ring
  have hNc : (N : ℝ) = (2 : ℝ) ^ (j + 1) := by simp [N]
  have hNp : (N : ℝ) ≠ 0 := by rw [hNc]; positivity
  let f (i : ℕ) := (Haar.d2 (shiftPotential Q a) N (i : ℝ)) ^ 2
  have hper (u : ℝ) : shiftPotential Q a (u + 1) = shiftPotential Q a u := by
    simp only [shiftPotential, ← add_assoc, hQ]
  have heven := sum_range_translate (fun c => f (2 * c)) M 1 (fun r => by
    have he : 2 * (r + M) = 2 * r + N := by rw [hNM]; omega
    simp only [he, f, Nat.cast_add, d2_add_period _ hper N hNp])
  have hs := Haar.sum_range_two_mul f M
  rw [← hNM, sum_add_distrib] at hs
  unfold Haar.level
  rw [← mul_add]
  change _ * ((∑ c ∈ range M, _) + ∑ c ∈ range M, _) = _ * ∑ i ∈ range N, f i
  rw [hs]
  congr 1
  have ho : (∑ c ∈ range M, (Haar.d2 (shiftPotential Q a) N (2 * (c : ℝ) + 1)) ^ 2) =
      ∑ c ∈ range M, f (2 * c + 1) := by simp only [f, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one]
  rw [ho, add_comm]
  congr 1
  rw [← heven]
  apply sum_congr rfl
  intro c _
  rw [← hNc, d2_shift_cell]
  simp only [f, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  rw [show 2 * (c : ℝ) + 1 + 1 = 2 * ((c : ℝ) + 1) by ring]

private lemma sum_origin_level_le (Q : ℝ → ℝ) (hper : ∀ u, Q (u + 1) = Q u)
    {J j : ℕ} (hj : j < J) {B : ℝ} (hB : 0 < B)
    (hQ : Cover.LogChordBound Q (1 / ((2 : ℝ) ^ (j + 1))) B) :
    2 * (∑ r ∈ range (2 ^ J), Haar.level (shiftPotential Q ((r : ℝ) / 2 ^ J)) j) ≤
      (2 : ℝ) ^ J * (3 / 4 * B ^ 2) := by
  let D : ℕ := 2 ^ J
  let N : ℕ := 2 ^ (j + 1)
  let s : ℕ := 2 ^ (J - (j + 1))
  let a (r : ℕ) : ℝ := (r : ℝ) / (2 : ℝ) ^ J
  let L (r : ℕ) : ℝ := Haar.level (shiftPotential Q (a r)) j
  have hNc : (N : ℝ) = (2 : ℝ) ^ (j + 1) := by simp [N]
  have hDc : (D : ℝ) = (2 : ℝ) ^ J := by simp [D]
  have hN : 2 ≤ N := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hDs : (D : ℝ) = (N : ℝ) * (s : ℝ) := by
    simp only [D, N, s, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    rw [Nat.add_sub_of_le (by omega : j + 1 ≤ J)]
  have hshift (r : ℕ) : a (r + s) = a r + 1 / (N : ℝ) := by
    simp only [a, Nat.cast_add, ← hDc, add_div]
    rw [hDs]
    have hsp : (s : ℝ) ≠ 0 := by dsimp [s]; positivity
    congr 1
    field_simp [hNpos.ne', hsp]
  have hL (r : ℕ) : L (r + D) = L r := by
    have hr : a (r + D) = a r + 1 := by
      simp only [a, Nat.cast_add, ← hDc, add_div, div_self (by rw [hDc]; positivity : (D : ℝ) ≠ 0)]
    have hfun : shiftPotential Q (a (r + D)) = shiftPotential Q (a r) := by
      funext u
      rw [hr]
      simp only [shiftPotential, show a r + 1 + u = a r + u + 1 by ring, hper]
    simp only [L, hfun]
  have hbound (r : ℕ) : L r + L (r + s) ≤ 3 / 4 * B ^ 2 := by
    have hqp : Cover.LogChordBound (shiftPotential Q (a r)) (1 / (N : ℝ)) B := by
      intro u v w hu hv hw
      rw [hNc] at hu hv
      have hc := hQ (a r + u) (a r + v) (a r + w) (by linarith) (by linarith) (by linarith)
      simpa only [chordGap, shiftPotential, add_sub_add_left_eq_sub] using hc
    have hpr (u : ℝ) : shiftPotential Q (a r) (u + 1) = shiftPotential Q (a r) u := by
      simp only [shiftPotential, ← add_assoc, hper]
    have hsq := Cover.sum_sq_le_log hpr hqp hB hN
    dsimp only [L]
    rw [hshift, hNc, level_pair Q hper]
    rw [← hNc]
    change 1 / (2 * (N : ℝ)) *
      (∑ i ∈ range N, (Haar.d2 (shiftPotential Q (a r)) N (i : ℝ)) ^ 2) ≤ _
    simp_rw [d2_eq_tx (shiftPotential Q (a r)) N (by omega : 1 ≤ N)]
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  have hsum := sum_le_sum (s := range D) (fun r _ => hbound r)
  rw [sum_add_distrib, sum_range_translate L D s hL] at hsum
  simp only [sum_const, card_range, nsmul_eq_mul, hDc] at hsum
  change 2 * (∑ r ∈ range D, L r) ≤ _
  linarith

private lemma geom_sum_le_inv {r : ℝ} (hr : 0 ≤ r) (h₁ : r < 1) (J : ℕ) :
    ∑ i ∈ range J, r ^ i ≤ 1 / (1 - r) := by
  apply (le_div_iff₀ (sub_pos.mpr h₁)).mpr
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg hr J]

private noncomputable def clippedMass (m : ℝ) (s : ℕ) : ℝ := min m (m ^ 2 * (1 / 2) ^ s)

private lemma clippedMass_nonneg {m : ℝ} (hm : 0 ≤ m) (s : ℕ) : 0 ≤ clippedMass m s :=
  le_min hm (by positivity)

private lemma sum_clippedMass_pow {m : ℝ} (hm : 0 ≤ m) {k : ℕ} (hk : m ≤ (2 : ℝ) ^ k)
    {p : ℕ} (hp : 0 < p) (J : ℕ) :
    ∑ i ∈ range J, clippedMass m i ^ p ≤ m ^ p * (k + 1 / (1 - (1 / 2 : ℝ) ^ p)) := by
  have hdec (i : ℕ) : clippedMass m (k + i) ≤ m * (1 / 2 : ℝ) ^ i := by
    have hm' : m * (1 / 2 : ℝ) ^ k ≤ 1 := by
      calc
        _ ≤ (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hk (by positivity)
        _ = 1 := by rw [← mul_pow]; norm_num
    calc
      _ ≤ m ^ 2 * (1 / 2 : ℝ) ^ (k + i) := min_le_right _ _
      _ = (m * (1 / 2 : ℝ) ^ k) * (m * (1 / 2 : ℝ) ^ i) := by rw [pow_add]; ring
      _ ≤ _ := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ m * (1 / 2 : ℝ) ^ i)
  have hr : (1 / 2 : ℝ) ^ p < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hp.ne'
  calc
    _ ≤ ∑ i ∈ range (k + J), clippedMass m i ^ p := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact range_mono (by omega)
      · exact fun i _ _ => pow_nonneg (clippedMass_nonneg hm i) p
    _ ≤ (∑ _i ∈ range k, m ^ p) + ∑ i ∈ range J, m ^ p * ((1 / 2 : ℝ) ^ p) ^ i := by
      rw [sum_range_add]
      apply add_le_add
      · exact sum_le_sum fun i _ =>
          pow_le_pow_left₀ (clippedMass_nonneg hm i) (min_le_left _ _) p
      · apply sum_le_sum
        intro i _
        calc
          _ ≤ (m * (1 / 2 : ℝ) ^ i) ^ p :=
            pow_le_pow_left₀ (clippedMass_nonneg hm _) (hdec i) p
          _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm i p]
    _ ≤ _ := by
      simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum, mul_add]
      have hsum := geom_sum_le_inv (by positivity : 0 ≤ (1 / 2 : ℝ) ^ p) hr J
      linarith [mul_le_mul_of_nonneg_left hsum (pow_nonneg hm p)]

private lemma sum_clipped_levels {m : ℝ} (hm : 0 ≤ m) {k : ℕ} (hk : m ≤ (2 : ℝ) ^ k)
    (J : ℕ) :
    ∑ i ∈ range J, (2 + clippedMass m i) ^ 2 ≤
      4 * J + 4 * m * (k + 2) + m ^ 2 * (k + 4 / 3) := by
  have h₁ := sum_clippedMass_pow hm hk Nat.one_pos J
  have h₂ := sum_clippedMass_pow hm hk (by decide : 0 < 2) J
  norm_num at h₁ h₂
  simp_rw [show ∀ x : ℝ, (2 + x) ^ 2 = 4 + 4 * x + x ^ 2 by intro x; ring]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  linarith

private lemma energy_le_length_squared (xs : List ℝ) : energy xs ≤ (xs.length : ℝ) ^ 2 / 6 := by
  have hB (u : ℝ) : B2 u ≤ 1 / 6 := by
    unfold B2
    nlinarith [mul_nonneg (Int.fract_nonneg u) (sub_nonneg.mpr (Int.fract_lt_one u).le)]
  have hs (H : List ℝ) (f : ℝ → ℝ) (c : ℝ) (hf : ∀ t ∈ H, f t ≤ c) :
      (H.map f).sum ≤ (H.length : ℝ) * c := by
    have hb := List.sum_le_card_nsmul (H.map f) c (by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact hf u hu)
    simpa only [List.length_map, nsmul_eq_mul] using hb
  unfold energy
  calc
    _ ≤ (xs.length : ℝ) * ((xs.length : ℝ) * (1 / 6)) :=
      hs xs _ _ fun a _ => hs xs _ _ fun b _ => hB (a - b)
    _ = _ := by ring

/-- Seed-dependent additive term with the signed moment constant `3 / 2`. -/
noncomputable def energySharpAdd (m : ℕ) : ℝ :=
  let k : ℝ := Nat.clog 2 (max 1 m)
  3 + (m : ℝ) / 4 + 3 / 4 * (4 + 4 * (m : ℝ) * (k + 2) + (m : ℝ) ^ 2 * (k + 4 / 3))

/-- Logarithmic upper bound uniform over initial lists and choices of greedy minimizers. -/
theorem b2_energy_log_sharp {init xs : List ℝ} (hxs : GreedyFrom B2 init xs)
    (hn : 2 ≤ xs.length) :
    energy xs ≤ (3 / Real.log 2) * Real.log (xs.length : ℝ) + energySharpAdd init.length := by
  let n : ℝ := xs.length
  let m : ℝ := init.length
  let k : ℕ := Nat.clog 2 (max 1 init.length)
  have hk : m ≤ (2 : ℝ) ^ k := by
    change (init.length : ℝ) ≤ (2 : ℝ) ^ k
    exact_mod_cast (le_max_right 1 init.length).trans (Nat.le_pow_clog (by decide : 1 < 2) _)
  have hm : 0 ≤ m := by positivity
  have hnn : 2 ≤ n := by
    change (2 : ℝ) ≤ xs.length
    exact_mod_cast hn
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  change _ ≤ (3 / Real.log 2) * Real.log n +
    (3 + m / 4 + 3 / 4 * (4 + 4 * m * (k + 2) + m ^ 2 * (k + 4 / 3)))
  by_cases hnm : 2 * m ≤ n
  · let J := Nat.clog 2 xs.length
    have hJ : 1 ≤ J := Nat.clog_pos (by decide) (by omega)
    have hJ₁ : n ≤ (2 : ℝ) ^ J := by
      change (xs.length : ℝ) ≤ (2 : ℝ) ^ J
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) xs.length
    have hJ₂ : (2 : ℝ) ^ (J - 1) ≤ n := by
      change (2 : ℝ) ^ (J - 1) ≤ (xs.length : ℝ)
      have h : 2 ^ (J - 1) ≤ xs.length :=
        (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < xs.length)).le
      exact_mod_cast h
    have hJlog : (J : ℝ) ≤ 1 + Real.log n / Real.log 2 := by
      have hl := Real.log_le_log (by positivity) hJ₂
      rw [Real.log_pow, Nat.cast_sub hJ, Nat.cast_one] at hl
      linarith [(le_div_iff₀ hlog).mpr hl]
    have hJ₃ : (2 : ℝ) ^ J ≤ 2 * n := by
      rw [show J = (J - 1) + 1 by omega, pow_succ, mul_comm]
      gcongr
    have hd : m < n := by linarith
    have hdpos : 0 < n - m := sub_pos.mpr hd
    let B (j : ℕ) : ℝ := 2 + min m (m ^ 2 / (4 * (n - m) * (1 / (2 : ℝ) ^ (j + 1))))
    have hB (j : ℕ) : 0 < B j := by
      dsimp only [B]
      linarith [le_min hm (by positivity : 0 ≤ m ^ 2 / (4 * (n - m) * (1 / (2 : ℝ) ^ (j + 1))))]
    have hq (j : ℕ) : Cover.LogChordBound (Qp xs) (1 / ((2 : ℝ) ^ (j + 1))) (B j) := by
      intro a t b hu hv hb
      exact Qp_chordGap_log_ge hxs hd (by positivity) hu hv hb
    have hBcl (j : ℕ) (hj : j ∈ range J) :
        B j ≤ 2 + clippedMass m (J - 1 - j) := by
      have hje : j + 1 + (J - 1 - j) = J := by have := mem_range.mp hj; omega
      have hpow : (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (J - 1 - j) = (2 : ℝ) ^ J := by
        rw [← pow_add, hje]
      have hden : (2 : ℝ) ^ J ≤ 4 * (n - m) := by linarith
      have hden' : (2 : ℝ) ^ (J - 1 - j) ≤ 4 * (n - m) * (1 / (2 : ℝ) ^ (j + 1)) := by
        rw [mul_one_div, le_div_iff₀ (by positivity), mul_comm _ ((2 : ℝ) ^ (j + 1)), hpow]
        exact hden
      dsimp only [B, clippedMass]
      gcongr
      rw [div_pow, one_pow, mul_one_div (m ^ 2)]
      exact div_le_div_of_nonneg_left (sq_nonneg m) (by positivity) hden'
    have hsumB : ∑ j ∈ range J, B j ^ 2 ≤
        4 * J + 4 * m * (k + 2) + m ^ 2 * (k + 4 / 3) := by
      calc
        _ ≤ ∑ j ∈ range J, (2 + clippedMass m (J - 1 - j)) ^ 2 :=
          sum_le_sum fun j hj => pow_le_pow_left₀ (hB j).le (hBcl j hj) 2
        _ = ∑ j ∈ range J, (2 + clippedMass m j) ^ 2 :=
          sum_range_reflect (fun j => (2 + clippedMass m j) ^ 2) J
        _ ≤ _ := sum_clipped_levels hm hk J
    let Q := Qp xs
    let R : ℝ := 2 + (4 * m + m ^ 2) / (2 * (2 : ℝ) ^ J)
    have hR : R ≤ 3 + m / 4 := by
      have hden : (0 : ℝ) < 2 * (2 : ℝ) ^ J := by positivity
      have hb := mul_le_mul_of_nonneg_right (hnm.trans hJ₁) (by linarith : 0 ≤ 1 + m / 4)
      dsimp only [R]
      have he : (4 * m + m ^ 2) / (2 * (2 : ℝ) ^ J) ≤ 1 + m / 4 := by
        apply (div_le_iff₀ hden).mpr
        nlinarith
      linarith
    have hgrid (r : ℕ) :
        energy xs ≤ 2 * Haar.F (shiftPotential Q ((r : ℝ) / 2 ^ J)) J + R :=
      energy_le_shifted_grid hxs hn J hJ hJ₁ _
    have hper (a u : ℝ) :
        shiftPotential Q a (u + 1) = shiftPotential Q a u := by
      simp only [shiftPotential, Q, ← add_assoc, Qp_per]
    have hc := sum_le_sum (s := range (2 ^ J)) (fun r _ => hgrid r)
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, Haar.F_eq_sum _ (hper _)] at hc
    rw [sum_comm] at hc
    have hl := sum_le_sum (s := range J) (fun j hj =>
      sum_origin_level_le Q (Qp_per xs) (mem_range.mp hj) (hB j) (hq j))
    rw [← mul_sum] at hl
    simp only [← mul_sum] at hl
    have hE : energy xs ≤ 3 / 4 * (∑ j ∈ range J, B j ^ 2) + R := by
      apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < (2 : ℝ) ^ J by positivity)).mp
      nlinarith only [hc, hl]
    nlinarith only [hE, hR, hsumB, hJlog, show (3 / Real.log 2) * Real.log n =
      3 * (Real.log n / Real.log 2) by ring]
  · have hE := energy_le_length_squared xs
    change energy xs ≤ n ^ 2 / 6 at hE
    have hl : n ^ 2 ≤ (2 * m) ^ 2 := pow_le_pow_left₀ (by linarith) (le_of_not_ge hnm) 2
    have hk0 : (0 : ℝ) ≤ k := by positivity
    nlinarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hlog.le) hlogn,
      mul_nonneg hm (show 0 ≤ (k : ℝ) + 2 by positivity), mul_nonneg (sq_nonneg m) hk0]

/-- The same bound with a rational logarithmic coefficient. -/
theorem b2_energy_log_sharp_rational {init xs : List ℝ} (hxs : GreedyFrom B2 init xs)
    (hn : 2 ≤ xs.length) :
    energy xs ≤ (43281 / 10000 : ℝ) * Real.log (xs.length : ℝ) + energySharpAdd init.length := by
  have hC : (3 : ℝ) / Real.log 2 ≤ 43281 / 10000 := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
    linarith [Real.log_two_gt_d9]
  have hlogn : 0 ≤ Real.log (xs.length : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ xs.length by omega))
  exact (b2_energy_log_sharp hxs hn).trans (add_le_add_left (mul_le_mul_of_nonneg_right hC hlogn) _)

end GreedyDiscrepancy.Circle
