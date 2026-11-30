import GreedyDiscrepancy.CircleCells
import GreedyDiscrepancy.DiscreteCover
import GreedyDiscrepancy.HaarGrid

/-!
# Logarithmic energy for greedy `B₂` sequences from arbitrary initial sets

For a list `xs` of `n` points obtained by greedy `B₂` steps from an initial list of `m` points and
any `J ≥ 1` with `n ≤ 2^J`,

  `E(xs) ≤ 110 J (3 + 9m/8)² + 4 (2m + 7)²`  (`b2_energy_log`).

With `J = ⌈log₂ n⌉` this is `E_n = O(log n)` with constants depending only on `m`, answering Open
Problem 1 of Brown–Steinerberger for the kernel `B₂`.

Proof: the chord invariant gives a one-sided bound `B' = 3 + 9m/8` on slope increments of
`Q = −pot/2` (`Qp_HT`); the covering argument (`Cover.sum_sq_le`) bounds the squared second
differences on each dyadic grid by `55 N B'²`; the discrete Haar identity sums the levels; and the
cell bound compares `K` with grid slopes.
-/

namespace GreedyDiscrepancy
namespace Circle

open MeasureTheory

/-- One-sided slope-increment bound for `Q = Qp` from the chord invariant. -/
lemma Qp_HT {init xs : List ℝ} (hxs : GreedyFrom B2 init xs) :
    Cover.HTBound (Qp xs) (3 + 9 * init.length / 8) := by
  intro a t b hat htb hba h1 h2
  have hc := circle_chord B2_kernel hxs a t b hat.le htb.le (by linarith) (by linarith)
  simp only [chordGap] at hc
  set u := t - a with hu
  set v := b - t with hv
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  rw [show b - a = u + v by ring] at hc
  set s := Real.sqrt (u * v) with hs
  have hs2 : s ^ 2 = u * v := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hm : (0 : ℝ) ≤ init.length := by positivity
  set m : ℝ := (init.length : ℝ) with hmdef
  -- chord form: v Q a + u Q b − (u+v) Q t ≤ (u+v) ((m/4)(u+v) + s)
  have hch : v * Qp xs a + u * Qp xs b - (u + v) * Qp xs t ≤ (u + v) * (m / 4 * (u + v) + s) := by
    have huv : 0 < u + v := by linarith
    have := (div_le_iff₀ huv).mp (by linarith [hc] :
      (v * -pot B2 xs a + u * -pot B2 xs b) / (u + v) ≤ 1 / 2 * m * (u + v) + 2 * 1 * s + -pot B2 xs t)
    simp only [Qp]; nlinarith
  have hr : 2 * (u + v) ^ 2 ≤ 9 * (u * v) := by nlinarith
  have hsr : u + v ≤ 3 * s := by nlinarith [sq_nonneg (u + v - 3 * s), sq_nonneg (u + v + 3 * s)]
  unfold Cover.sl
  rw [show b - t = v by rfl, show t - a = u by rfl, div_sub_div _ _ hv0.ne' hu0.ne',
    div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hsr (by positivity : (0 : ℝ) ≤ u + v),
    mul_le_mul_of_nonneg_left hr hm]

lemma Qp_per (xs : List ℝ) (u : ℝ) : Qp xs (u + 1) = Qp xs u := by
  simpa using Qp_int_shift xs u 1

lemma d2_eq_tx (Q : ℝ → ℝ) (N : ℕ) (hN : 1 ≤ N) (x : ℕ) :
    Haar.d2 Q N (x : ℝ) = Cover.tx Q N (x : ℤ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  unfold Haar.d2 Cover.tx Cover.sl
  push_cast
  rw [show ((x : ℝ) + 1) / N - x / N = 1 / N by field_simp; ring,
    show (x : ℝ) / N - (x - 1) / N = 1 / N by field_simp; ring]
  field_simp
  ring

/-- Each Haar level is at most `27.5 B'²`. -/
lemma level_le (Q : ℝ → ℝ) (B' : ℝ) (hper : ∀ u, Q (u + 1) = Q u) (hQ : Cover.HTBound Q B')
    (hB : 0 < B') (j : ℕ) : Haar.level Q j ≤ 55 / 2 * B' ^ 2 := by
  have hN : 2 ≤ 2 ^ (j + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsq := Cover.sum_sq_le (N := 2 ^ (j + 1)) hper hQ hB hN
  have hsplit := Haar.sum_range_two_mul (fun x => Cover.tx Q (2 ^ (j + 1)) (x : ℤ) ^ 2) (2 ^ j)
  rw [show 2 * 2 ^ j = 2 ^ (j + 1) by ring] at hsplit
  have hodd : ∑ c ∈ Finset.range (2 ^ j), (Haar.d2 Q (2 ^ (j + 1)) (2 * (c : ℝ) + 1)) ^ 2
      ≤ ∑ x ∈ Finset.range (2 ^ (j + 1)), Cover.tx Q (2 ^ (j + 1)) (x : ℤ) ^ 2 := by
    rw [hsplit]
    apply Finset.sum_le_sum
    intro c _
    have e := d2_eq_tx Q (2 ^ (j + 1)) (by omega) (2 * c + 1)
    push_cast at e
    rw [e]
    have := sq_nonneg (Cover.tx Q (2 ^ (j + 1)) ((2 * c : ℕ) : ℤ))
    push_cast at this ⊢
    linarith
  unfold Haar.level
  have hNpos : (0 : ℝ) < 2 * (2 : ℝ) ^ (j + 1) := by positivity
  rw [one_div, inv_mul_le_iff₀ hNpos]
  push_cast at hsq
  nlinarith

/-- Haar sum: `F_J ≤ 27.5 J B'²`. -/
lemma F_le (Q : ℝ → ℝ) (B' : ℝ) (hper : ∀ u, Q (u + 1) = Q u) (hQ : Cover.HTBound Q B')
    (hB : 0 < B') (J : ℕ) : Haar.F Q J ≤ J * (55 / 2 * B' ^ 2) := by
  rw [Haar.F_eq_sum Q hper]
  calc ∑ j ∈ Finset.range J, Haar.level Q j ≤ ∑ _j ∈ Finset.range J, 55 / 2 * B' ^ 2 :=
        Finset.sum_le_sum fun j _ => level_le Q B' hper hQ hB j
    _ = J * (55 / 2 * B' ^ 2) := by simp

lemma Kp_sq_ii (xs : List ℝ) (α β : ℝ) :
    IntervalIntegrable (fun t => Kp xs t ^ 2) volume α β := by
  refine ii_of_bound ((Kp_meas xs).pow_const 2) ((xs.length / 2 : ℝ) ^ 2) (fun t => ?_) α β
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_Kp_le xs t) 2

/-- `∫ K² ≤ 2 F_J + 2 C₁²`. -/
lemma integral_Kp_sq_le {init xs : List ℝ} (hxs : GreedyFrom B2 init xs) (J : ℕ) (hJ : 1 ≤ J)
    (hn : (xs.length : ℝ) ≤ 2 ^ J) :
    ∫ t in (0 : ℝ)..1, Kp xs t ^ 2 ≤ 2 * Haar.F (Qp xs) J + 2 * (2 * init.length + 7) ^ 2 := by
  set N : ℝ := (2 : ℝ) ^ J with hNdef
  have hN0 : 0 < N := by positivity
  have hN2 : 2 ≤ N := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hJ
  set C : ℝ := 2 * init.length + 7
  set S : ℕ → ℝ := fun i => (Qp xs (((i : ℝ) + 1) / N) - Qp xs ((i : ℝ) / N)) / (1 / N)
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := fun i : ℕ => (i : ℝ) / N) (n := 2 ^ J) (f := fun t => Kp xs t ^ 2)
    (fun k _ => Kp_sq_ii xs _ _)
  simp only [Nat.cast_zero, zero_div, Nat.cast_pow, Nat.cast_ofNat] at hsplit
  rw [show (2 : ℝ) ^ J / N = 1 by rw [hNdef, div_self hN0.ne']] at hsplit
  rw [← hsplit]
  have hcell : ∀ i ∈ Finset.range (2 ^ J),
      ∫ t in ((i : ℕ) : ℝ) / N..(((i + 1 : ℕ)) : ℝ) / N, Kp xs t ^ 2
        ≤ 1 / N * (2 * S i ^ 2 + 2 * C ^ 2) := by
    intro i _
    have hab : ((i : ℕ) : ℝ) / N ≤ ((i + 1 : ℕ) : ℝ) / N := by
      push_cast; exact div_le_div_of_nonneg_right (by linarith) hN0.le
    have hlen : ((i + 1 : ℕ) : ℝ) / N - (i : ℝ) / N = 1 / N := by push_cast; field_simp; ring
    calc ∫ t in ((i : ℕ) : ℝ) / N..(((i + 1 : ℕ)) : ℝ) / N, Kp xs t ^ 2
        ≤ ∫ _t in ((i : ℕ) : ℝ) / N..(((i + 1 : ℕ)) : ℝ) / N, (2 * S i ^ 2 + 2 * C ^ 2) := by
          apply intervalIntegral.integral_mono_on hab (Kp_sq_ii xs _ _) intervalIntegrable_const
          intro t ht
          have hb := Kp_cell hxs ((i : ℝ) / N) (1 / N) t (by positivity)
            (by rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith)
            (by rw [mul_one_div, div_le_one hN0]; linarith) ht.1
            (by have := ht.2; push_cast at this; rw [← add_div] at *; linarith [this])
          rw [show (i : ℝ) / N + 1 / N = ((i : ℝ) + 1) / N by rw [← add_div]] at hb
          rw [abs_le] at hb
          have : Kp xs t ^ 2 ≤ 2 * S i ^ 2 + 2 * (Kp xs t - S i) ^ 2 := by
            nlinarith [sq_nonneg (Kp xs t - 2 * S i)]
          have hC : (Kp xs t - S i) ^ 2 ≤ C ^ 2 := by
            simp only [S]; nlinarith
          linarith
      _ = 1 / N * (2 * S i ^ 2 + 2 * C ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
  calc ∑ i ∈ Finset.range (2 ^ J), ∫ t in ((i : ℕ) : ℝ) / N..(((i + 1 : ℕ)) : ℝ) / N, Kp xs t ^ 2
      ≤ ∑ i ∈ Finset.range (2 ^ J), 1 / N * (2 * S i ^ 2 + 2 * C ^ 2) := Finset.sum_le_sum hcell
    _ = 2 * Haar.F (Qp xs) J + 2 * C ^ 2 := by
      unfold Haar.F
      simp only [S]
      rw [Finset.mul_sum]
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      push_cast
      have h1 : ((2 : ℝ) ^ J) * (1 / N * (2 * C ^ 2)) = 2 * C ^ 2 := by
        rw [hNdef]; field_simp
      rw [h1]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hNdef]
      field_simp

/-- **Logarithmic energy.** For greedy `B₂` sequences from any initial list of `m` points, and any
`J ≥ 1` with `n ≤ 2^J`, `E(xs) ≤ 110 J (3 + 9m/8)² + 4 (2m+7)²`. -/
theorem b2_energy_log {init xs : List ℝ} (hxs : GreedyFrom B2 init xs) (J : ℕ) (hJ : 1 ≤ J)
    (hn : (xs.length : ℝ) ≤ 2 ^ J) :
    energy xs ≤ 110 * J * (3 + 9 * init.length / 8) ^ 2 + 4 * (2 * init.length + 7) ^ 2 := by
  have hB : (0 : ℝ) < 3 + 9 * init.length / 8 := by positivity
  have hF := F_le (Qp xs) _ (Qp_per xs) (Qp_HT hxs) hB J
  have hI := integral_Kp_sq_le hxs J hJ hn
  rw [b2_energy_eq]
  nlinarith

end Circle
end GreedyDiscrepancy
