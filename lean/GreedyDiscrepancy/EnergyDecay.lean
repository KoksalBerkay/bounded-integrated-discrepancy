import GreedyDiscrepancy.EnergyDecayLevel
import GreedyDiscrepancy.EnergySharp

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
    {J j : ℕ} (hj : j < J) (c : ℝ)
    (hQ : ∀ a : ℝ,
      (∑ i ∈ range (2 ^ (j + 1)), Cover.tx (shiftPotential Q a) (2 ^ (j + 1)) i ^ 2) /
        (2 * (2 : ℝ) ^ (j + 1)) ≤ c) :
    2 * (∑ r ∈ range (2 ^ J), Haar.level (shiftPotential Q ((r : ℝ) / 2 ^ J)) j) ≤
      (2 : ℝ) ^ J * c := by
  let D : ℕ := 2 ^ J
  let N : ℕ := 2 ^ (j + 1)
  let s : ℕ := 2 ^ (J - (j + 1))
  let a (r : ℕ) : ℝ := (r : ℝ) / (2 : ℝ) ^ J
  let L (r : ℕ) : ℝ := Haar.level (shiftPotential Q (a r)) j
  have hNc : (N : ℝ) = (2 : ℝ) ^ (j + 1) := by simp [N]
  have hDc : (D : ℝ) = (2 : ℝ) ^ J := by simp [D]
  have hNpos : (0 : ℝ) < N := by rw [hNc]; positivity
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
  have hbound (r : ℕ) : L r + L (r + s) ≤ c := by
    dsimp only [L]
    rw [hshift, hNc, level_pair Q hper]
    simp_rw [d2_eq_tx (shiftPotential Q (a r)) (2 ^ (j + 1)) (by
      have : 0 < 2 ^ (j + 1) := by positivity
      omega)]
    simpa only [one_div, div_eq_inv_mul, mul_one] using hQ (a r)
  have hsum := sum_le_sum (s := range D) (fun r _ => hbound r)
  rw [sum_add_distrib, sum_range_translate L D s hL] at hsum
  simp only [sum_const, card_range, nsmul_eq_mul, hDc] at hsum
  change 2 * (∑ r ∈ range D, L r) ≤ _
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

private lemma shifted_mesh_bound_uniform {init xs : List ℝ} (hxs : GreedyFrom B2 init xs)
    (α : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    (∑ i ∈ range N, Cover.tx (shiftPotential (Qp xs) α) N i ^ 2) / (2 * N) ≤
      3 / 4 * (2 + (init.length : ℝ)) ^ 2 := by
  let B : ℝ := 2 + (init.length : ℝ)
  have hper (u : ℝ) : shiftPotential (Qp xs) α (u + 1) =
      shiftPotential (Qp xs) α u := by simp only [shiftPotential, ← add_assoc, Qp_per]
  have hQ : Cover.LogChordBound (shiftPotential (Qp xs) α) (1 / (N : ℝ)) B := by
    intro u v w hu hv hw
    have hpos : 0 < (1 : ℝ) / N := by positivity
    have hc := Qp_chordGap_log_uniform hxs (a := α + u) (t := α + v) (b := α + w)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have he : B / 2 = 1 + (init.length : ℝ) / 2 := by dsimp [B]; ring
    simpa only [he, shiftPotential, chordGap, add_sub_add_left_eq_sub] using hc
  have h := Cover.sum_sq_le_log hper hQ (by dsimp [B]; positivity) hN
  apply (div_le_iff₀ (show 0 < (2 : ℝ) * N by positivity)).mpr
  nlinarith only [h]

private def skippedScales (m : ℕ) : ℕ := 2 + 2 * m

private noncomputable def halfPow (s : ℕ) : ℝ := (1 / 2 : ℝ) ^ s

private lemma halfPow_nonneg (s : ℕ) : 0 ≤ halfPow s := pow_nonneg (by norm_num) _

private lemma halfPow_mul_pow (s : ℕ) : halfPow s * (2 : ℝ) ^ s = 1 := by
  rw [halfPow, ← mul_pow]
  norm_num

private lemma halfPow_antitone : Antitone halfPow :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

private lemma small_mesh_data {m n J j : ℕ} (hn : 2 ≤ n)
    (hnm : 4 * m ≤ n) (hD : (2 : ℝ) ^ J ≤ 2 * n)
    (hj : j < J) (hskip : skippedScales m ≤ J - 1 - j) :
    let N : ℕ := 2 ^ (j + 1)
    let d := J - 1 - j
    m + N < n ∧ gapExcess m n N ≤ 1 ∧
      gapExcess m n N + 1 / N ≤ (2 * (m : ℝ) ^ 2 + 1) * halfPow (min j d) := by
  dsimp only
  let N : ℕ := 2 ^ (j + 1)
  let d := J - 1 - j
  let s := min j d
  have hNr : (0 : ℝ) < N := by dsimp [N]; positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have hnc : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hmr : 4 * (m : ℝ) ≤ n := by exact_mod_cast hnm
  have hNd : (N : ℝ) * (2 : ℝ) ^ d = (2 : ℝ) ^ J := by
    simp only [N, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    congr
    dsimp [d]
    omega
  have hNdn : (N : ℝ) ≤ 2 * n * halfPow d := by
    have hs := mul_le_mul_of_nonneg_right (hNd.trans_le hD) (halfPow_nonneg d)
    rw [mul_assoc, mul_comm ((2 : ℝ) ^ d), halfPow_mul_pow d, mul_one] at hs
    exact hs
  have hd2 : 2 ≤ d := by unfold skippedScales at hskip; omega
  have hhalf : halfPow d ≤ 1 / 4 := (halfPow_antitone hd2).trans_eq (by norm_num [halfPow])
  have hNhalf : (N : ℝ) ≤ n / 2 := by
    linarith only [hNdn, mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 * (n : ℝ) by positivity)]
  have hk : m + N < n := by
    exact_mod_cast (show (m : ℝ) + N < n by linarith only [hmr, hNhalf, hnc])
  have hdn : (n : ℝ) ≤ 4 * ((n : ℝ) - m - N) := by linarith only [hmr, hNhalf]
  have hε : gapExcess m n N ≤ (m : ℝ) ^ 2 * (2 * halfPow d) := by
    unfold gapExcess
    rw [mul_one_div, div_div_eq_mul_div]
    have hp : (0 : ℝ) < 4 * ((n : ℝ) - m - N) := hn0.trans_le hdn
    calc
      _ ≤ (m : ℝ) ^ 2 * N / n := div_le_div_of_nonneg_left (by positivity) hn0 hdn
      _ = (m : ℝ) ^ 2 * ((N : ℝ) / n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ hn0).mpr (by linarith only [hNdn, show 2 * halfPow d * n = 2 * n * halfPow d by ring]))
        (sq_nonneg _)
  have hε₁ : gapExcess m n N ≤ 1 := by
    have hm2 : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * m) := by
      rw [Nat.mul_comm, pow_mul]
      have hd : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
      exact pow_le_pow_left₀ (by positivity) hd 2
    have hd' : 2 * m + 1 ≤ d := by unfold skippedScales at hskip; omega
    have hpow : 2 * (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ d := calc
      _ ≤ (2 : ℝ) ^ (2 * m + 1) := by
        conv_rhs => rw [pow_succ, mul_comm ((2 : ℝ) ^ (2 * m))]
        exact mul_le_mul_of_nonneg_left hm2 (by norm_num)
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hd'
    have hh := mul_le_mul_of_nonneg_right hpow (halfPow_nonneg d)
    rw [mul_comm ((2 : ℝ) ^ d), halfPow_mul_pow] at hh
    nlinarith only [hε, hh]
  have hmesh : (1 : ℝ) / N ≤ halfPow s := by
    have he : (1 : ℝ) / N = halfPow (j + 1) := by simp [N, halfPow]
    exact he.trans_le (halfPow_antitone (show s ≤ j + 1 by dsimp [s]; omega))
  have hcomp := halfPow_antitone (min_le_right j d)
  refine ⟨hk, hε₁, ?_⟩
  change gapExcess m n N + 1 / N ≤ (2 * (m : ℝ) ^ 2 + 1) * halfPow s
  nlinarith only [hε, hmesh, mul_le_mul_of_nonneg_left hcomp (sq_nonneg (m : ℝ))]

private noncomputable def levelError (s : ℕ) : ℝ := ((s : ℝ) + 2) * halfPow s

private lemma levelError_nonneg (s : ℕ) : 0 ≤ levelError s :=
  mul_nonneg (by positivity) (halfPow_nonneg s)

private lemma sum_levelError (J : ℕ) : ∑ s ∈ range J, levelError s ≤ 6 := by
  let T (s : ℕ) : ℝ := (2 * (s : ℝ) + 6) * halfPow s
  have htel (s : ℕ) : levelError s = T s - T (s + 1) := by
    simp only [T, levelError, halfPow, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  simp_rw [htel]
  simp_rw [show ∀ s : ℕ, T s - T (s + 1) = -(T (s + 1) - T s) by intro s; ring]
  rw [sum_neg_distrib, sum_range_sub]
  have h0 : T 0 = 6 := by norm_num [T, halfPow]
  have hj : 0 ≤ T J := mul_nonneg (by positivity) (halfPow_nonneg J)
  linarith only [h0, hj]

private lemma sum_levelError_reflect (J : ℕ) :
    ∑ j ∈ range J, levelError (min j (J - 1 - j)) ≤ 12 := by
  calc
    _ ≤ ∑ j ∈ range J, (levelError j + levelError (J - 1 - j)) := by
      apply sum_le_sum
      intro j _
      rcases le_total j (J - 1 - j) with h | h
      · rw [min_eq_left h]
        linarith only [levelError_nonneg (J - 1 - j)]
      · rw [min_eq_right h]
        linarith only [levelError_nonneg j]
    _ ≤ 12 := by
      rw [sum_add_distrib, sum_range_reflect]
      linarith only [sum_levelError J]

private lemma exp_decay_le_halfPow (s : ℕ) : Real.exp (-(s : ℝ) - 1) ≤ halfPow s / 2 := by
  have hp : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
    exact Real.exp_one_gt_two.le
  rw [show -(s : ℝ) - 1 = (s : ℝ) * (-1) + (-1) by ring, Real.exp_add, Real.exp_nat_mul]
  exact (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hp s) hp (Real.exp_pos _).le
    (halfPow_nonneg s)).trans_eq (by unfold halfPow; ring)

private lemma sum_excluded (J k : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∑ j ∈ range J, (if J - 1 - j < k then B else 0) ≤ (k : ℝ) * B := by
  rw [sum_range_reflect (f := fun j => if j < k then B else 0)]
  rw [← sum_filter]
  calc
    _ ≤ ∑ _j ∈ range k, B := sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_range.mpr (mem_filter.mp hi).2) (fun _ _ _ => hB)
    _ = _ := by simp

/-- Explicit additive constant for the (2.438log_2 n) bound. -/
noncomputable def energyDecayAdd (m : ℕ) : ℝ :=
  1219 / 500 + 72 * ((m : ℝ) ^ 2 + 1) +
    (skippedScales m : ℝ) * (3 / 4 * (2 + (m : ℝ)) ^ 2) +
    (2 + (4 * (m : ℝ) + (m : ℝ) ^ 2) / 4) + 8 * (m : ℝ) ^ 2 / 3

/-- A logarithmic energy bound uniform over all initial lists and choices of greedy minimizer. -/
theorem b2_energy_log_decay {init xs : List ℝ} (hxs : GreedyFrom B2 init xs) :
    energy xs ≤ (1219 / 500 : ℝ) * Real.logb 2 (xs.length : ℝ) + energyDecayAdd init.length := by
  let n := xs.length
  let m := init.length
  let C : ℝ := 1219 / 500
  let A : ℝ := 6 * ((m : ℝ) ^ 2 + 1)
  let U : ℝ := 3 / 4 * (2 + (m : ℝ)) ^ 2
  let K := skippedScales m
  let R : ℝ := 2 + (4 * (m : ℝ) + (m : ℝ) ^ 2) / 4
  have hC : 0 ≤ C := by norm_num [C]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hR : 2 ≤ R := le_add_of_nonneg_right (by positivity)
  have hlog : 0 ≤ Real.logb 2 (n : ℝ) := by
    by_cases h : n = 0
    · simp [h]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
  have hrest : 0 ≤ C * Real.logb 2 (n : ℝ) + C + 72 * ((m : ℝ) ^ 2 + 1) + (K : ℝ) * U := by positivity
  change energy xs ≤ C * Real.logb 2 (n : ℝ) +
    (C + 72 * ((m : ℝ) ^ 2 + 1) + (K : ℝ) * U + R + 8 * (m : ℝ) ^ 2 / 3)
  have hbudget : 2 + 8 * (m : ℝ) ^ 2 / 3 ≤ C * Real.logb 2 (n : ℝ) +
      (C + 72 * ((m : ℝ) ^ 2 + 1) + (K : ℝ) * U + R + 8 * (m : ℝ) ^ 2 / 3) := by
    calc
      _ ≤ (C * Real.logb 2 (n : ℝ) + C + 72 * ((m : ℝ) ^ 2 + 1) + (K : ℝ) * U) +
          R + 8 * (m : ℝ) ^ 2 / 3 := by
        simpa only [zero_add] using add_le_add_left (add_le_add hrest hR) (8 * (m : ℝ) ^ 2 / 3)
      _ = _ := by ring
  by_cases hn : 2 ≤ n
  · by_cases hnm : 4 * m ≤ n
    · let J := Nat.clog 2 n
      have hJ : 1 ≤ J := Nat.clog_pos (by decide) (by omega)
      have hmesh : (n : ℝ) ≤ (2 : ℝ) ^ J := by
        exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
      have hpred : (2 : ℝ) ^ (J - 1) ≤ n := by
        exact_mod_cast (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < n)).le
      have hD : (2 : ℝ) ^ J ≤ 2 * n := calc
        _ = 2 ^ (J - 1) * 2 := by
          conv_lhs => rw [show J = (J - 1) + 1 by omega, pow_succ]
        _ ≤ (n : ℝ) * 2 := mul_le_mul_of_nonneg_right hpred (by norm_num)
        _ = _ := mul_comm _ _
      have hJlog : (J : ℝ) ≤ 1 + Real.logb 2 (n : ℝ) := by
        have hl := Real.log_le_log (by positivity) hpred
        rw [Real.log_pow, Nat.cast_sub hJ, Nat.cast_one] at hl
        unfold Real.logb
        have hh := (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hl
        linarith only [hh]
      let V (j : ℕ) : ℝ :=
        C + A * levelError (min j (J - 1 - j)) +
          (if J - 1 - j < K then U else 0)
      have hlevel (j : ℕ) (hj : j ∈ range J) (α : ℝ) :
          (∑ i ∈ range (2 ^ (j + 1)),
            Cover.tx (shiftPotential (Qp xs) α) (2 ^ (j + 1)) i ^ 2) /
              (2 * (2 : ℝ) ^ (j + 1)) ≤ V j := by
        let N : ℕ := 2 ^ (j + 1)
        have hN : 2 ≤ N := by
          change 2 ^ 1 ≤ 2 ^ (j + 1)
          exact Nat.pow_le_pow_right (by decide) (by omega)
        have hNc : (N : ℝ) = (2 : ℝ) ^ (j + 1) := by simp [N]
        rw [← hNc]
        by_cases hskip : J - 1 - j < K
        · have hu := shifted_mesh_bound_uniform hxs α hN
          change _ ≤ U at hu
          apply hu.trans
          simp only [V, if_pos hskip]
          linarith only [hC, mul_nonneg hA (levelError_nonneg (min j (J - 1 - j)))]
        let s := min j (J - 1 - j)
        have ⟨hw, hε, hη⟩ := small_mesh_data hn hnm hD (mem_range.mp hj) (by omega : K ≤ J - 1 - j)
        have hm := mesh_moment_le_decay hxs hN hw α hε
          (R := 3 * ((s : ℝ) + 1)) (by positivity)
        have he : Real.exp (-(3 * ((s : ℝ) + 1)) / 3) ≤ halfPow s / 2 := by
          rw [show -(3 * ((s : ℝ) + 1)) / 3 = -(s : ℝ) - 1 by ring]
          exact exp_decay_le_halfPow s
        change gapExcess init.length xs.length N + 1 / N ≤ (2 * (m : ℝ) ^ 2 + 1) * halfPow s at hη
        change (∑ i ∈ range N, Cover.tx (shiftPotential (Qp xs) α) N i ^ 2) / (2 * N) ≤
          C + (3 * ((s : ℝ) + 1) + 3) * (gapExcess init.length xs.length N + 1 / N) +
            9 / 2 * Real.exp (-(3 * ((s : ℝ) + 1)) / 3) at hm
        have hη' := mul_le_mul_of_nonneg_left hη (show 0 ≤ 3 * ((s : ℝ) + 1) + 3 by positivity)
        have herr : (3 * ((s : ℝ) + 1) + 3) * ((2 * (m : ℝ) ^ 2 + 1) * halfPow s) +
            9 / 2 * (halfPow s / 2) ≤ A * levelError s := by
          dsimp only [A, levelError]
          nlinarith only [halfPow_nonneg s, mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (halfPow_nonneg s)]
        simp only [V, if_neg hskip, add_zero]
        change (∑ i ∈ range N, Cover.tx (shiftPotential (Qp xs) α) N i ^ 2) / (2 * N) ≤
          C + A * levelError s
        linarith only [hm, hη', herr, mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 9 / 2)]
      have hgrid (r : ℕ) : energy xs ≤
          2 * Haar.F (shiftPotential (Qp xs) ((r : ℝ) / 2 ^ J)) J + R := by
        have h := energy_le_shifted_grid hxs hn J hJ hmesh ((r : ℝ) / 2 ^ J)
        have hh := div_le_div_of_nonneg_left
          (show 0 ≤ 4 * (init.length : ℝ) + (init.length : ℝ) ^ 2 by positivity) (by norm_num : (0 : ℝ) < 4)
          (show (4 : ℝ) ≤ 2 * (2 : ℝ) ^ J from by
            have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
            linarith only [hn', hmesh])
        exact h.trans (add_le_add_right (add_le_add_right hh 2) _)
      have hper (a u : ℝ) : shiftPotential (Qp xs) a (u + 1) =
          shiftPotential (Qp xs) a u := by simp only [shiftPotential, ← add_assoc, Qp_per]
      have hc := sum_le_sum (s := range (2 ^ J)) (fun r _ => hgrid r)
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, Haar.F_eq_sum _ (hper _)] at hc
      rw [sum_comm] at hc
      have hl := sum_le_sum (s := range J) (fun j hj =>
        sum_origin_level_le (Qp xs) (Qp_per xs) (mem_range.mp hj) (V j) (hlevel j hj))
      simp only [← mul_sum] at hl
      have hE : energy xs ≤ (∑ j ∈ range J, V j) + R := by
        apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < (2 : ℝ) ^ J by positivity)).mp
        nlinarith only [hc, hl]
      have hV : ∑ j ∈ range J, V j ≤ (J : ℝ) * C + 12 * A + (K : ℝ) * U := by
        unfold V
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
        linarith only [sum_excluded J K hU,
          mul_le_mul_of_nonneg_left (sum_levelError_reflect J) hA]
      have hCj : (J : ℝ) * C ≤ C + C * Real.logb 2 (n : ℝ) := by
        calc
          _ ≤ (1 + Real.logb 2 (n : ℝ)) * C := mul_le_mul_of_nonneg_right hJlog hC
          _ = _ := by ring
      have hA' : 12 * A = 72 * ((m : ℝ) ^ 2 + 1) := by dsimp only [A]; ring
      rw [hA'] at hV
      have hm : 0 ≤ 8 * (m : ℝ) ^ 2 / 3 := by positivity
      calc
        energy xs ≤ (J : ℝ) * C + 72 * ((m : ℝ) ^ 2 + 1) + (K : ℝ) * U + R :=
          hE.trans (add_le_add_left hV R)
        _ ≤ (C + C * Real.logb 2 (n : ℝ)) + 72 * ((m : ℝ) ^ 2 + 1) + (K : ℝ) * U + R :=
          add_le_add_left (add_le_add_left (add_le_add_left hCj _) _) _
        _ = C * Real.logb 2 (n : ℝ) + (C + 72 * ((m : ℝ) ^ 2 + 1) + (K : ℝ) * U + R) := by ring
        _ ≤ _ := add_le_add_right (le_add_of_nonneg_right hm) _
    · have hE := energy_le_length_squared xs
      change energy xs ≤ (n : ℝ) ^ 2 / 6 at hE
      have hn' : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (show n ≤ 4 * m by omega)
      have hs := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) hn' 2
      exact le_trans (by nlinarith only [hE, hs] : energy xs ≤ 2 + 8 * (m : ℝ) ^ 2 / 3) hbudget
  · have hE := energy_le_length_squared xs
    change energy xs ≤ (n : ℝ) ^ 2 / 6 at hE
    have hn' : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) hn' 2
    exact le_trans (by nlinarith only [hE, hs, sq_nonneg (m : ℝ)] :
      energy xs ≤ 2 + 8 * (m : ℝ) ^ 2 / 3) hbudget

end GreedyDiscrepancy.Circle
