import GreedyDiscrepancy.EnergyLog

/-!
# Logarithmic discrepancy from the slope chain

The chain bound controls differences between grid slopes. The slopes sum to zero by periodicity,
so each slope is bounded in absolute value. On a dyadic grid the cell estimate transfers this
bound to `Kp`, and the arc identity gives the discrepancy bound.
-/

set_option warningAsError true

namespace GreedyDiscrepancy
namespace Circle

private lemma grid_cell_width (N i : ℕ) :
    ((i : ℝ) + 1) / N - (i : ℝ) / N = 1 / N := by
  rw [← sub_div, show (i : ℝ) + 1 - i = 1 by ring]

/-- The forward chain around the grid bounds the increase between any two grid slopes. -/
lemma grid_slope_diff {Q : ℝ → ℝ} {B' : ℝ} {N : ℕ}
    (hper : ∀ u, Q (u + 1) = Q u) (hQ : Cover.HTBound Q B') (hB : 0 ≤ B')
    (hN : 1 ≤ N) {i j : ℕ} (hi : i < N) (hj : j < N) :
    Cover.sl Q ((j : ℝ) / N) (((j : ℝ) + 1) / N) -
      Cover.sl Q ((i : ℝ) / N) (((i : ℝ) + 1) / N) ≤ 3 * B' * Real.logb 2 N := by
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hN
  have forward (k : ℕ) (hik : i ≤ k) (hk : k + 1 ≤ i + N) :
      Cover.sl Q ((k : ℝ) / N) (((k : ℝ) + 1) / N) -
        Cover.sl Q ((i : ℝ) / N) (((i : ℝ) + 1) / N) ≤ 3 * B' * Real.logb 2 N := by
    let M := k + 1 - i
    have hM : 1 ≤ M := by dsimp [M]; omega
    have hMN : M ≤ N := by dsimp [M]; omega
    have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
    have hlen : (M : ℝ) * (1 / N) ≤ 1 := by
      rw [mul_one_div, div_le_one hN₀]
      exact hMN'
    have hend : (i : ℝ) + M = (k : ℝ) + 1 := by
      exact_mod_cast (show i + M = k + 1 by dsimp [M]; omega)
    have hchain := Cover.chain hQ hB M hM ((i : ℝ) / N) (1 / N) (by positivity) hlen
    simp only [mul_one_div, ← add_div, hend, show (i : ℝ) + (M - 1) = k by linarith] at hchain
    calc
      _ ≤ 3 * Real.logb 2 M * B' := hchain
      _ = 3 * B' * Real.logb 2 M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Cover.logb_mono (by positivity) hMN') (by positivity)
  by_cases hij : i ≤ j
  · exact forward j hij (by omega)
  · have hshift (x : ℝ) : (x + N) / N = x / N + 1 := by
      rw [add_div, div_self hN₀.ne']
    have hwrap : Cover.sl Q (((j + N : ℕ) : ℝ) / N) ((((j + N : ℕ) : ℝ) + 1) / N) =
        Cover.sl Q ((j : ℝ) / N) (((j : ℝ) + 1) / N) := by
      simp only [Nat.cast_add]
      rw [show (j : ℝ) + N + 1 = ((j : ℝ) + 1) + N by ring, hshift, hshift]
      unfold Cover.sl
      rw [hper, hper, add_sub_add_right_eq_sub]
    rw [← hwrap]
    exact forward (j + N) (by omega) (by omega)

/-- The grid increments telescope to zero over one period. -/
lemma grid_slope_sum {Q : ℝ → ℝ} {N : ℕ} (hper : ∀ u, Q (u + 1) = Q u) (hN : 1 ≤ N) :
    ∑ i ∈ Finset.range N, (Q (((i : ℝ) + 1) / N) - Q ((i : ℝ) / N)) = 0 := by
  have hN₀ : (N : ℝ) ≠ 0 := by positivity
  have hsum := Finset.sum_range_sub (fun i : ℕ => Q ((i : ℝ) / N)) N
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, div_self hN₀,
    show Q 1 = Q 0 by simpa only [zero_add] using hper 0, sub_self] using hsum

/-- Each grid slope is bounded by its differences from the slopes of mean zero. -/
lemma grid_slope_abs {Q : ℝ → ℝ} {B' : ℝ} {N : ℕ}
    (hper : ∀ u, Q (u + 1) = Q u) (hQ : Cover.HTBound Q B') (hB : 0 ≤ B')
    (hN : 1 ≤ N) {i : ℕ} (hi : i < N) :
    |Cover.sl Q ((i : ℝ) / N) (((i : ℝ) + 1) / N)| ≤ 3 * B' * Real.logb 2 N := by
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hN
  let S (j : ℕ) := Cover.sl Q ((j : ℝ) / N) (((j : ℝ) + 1) / N)
  let C := 3 * B' * Real.logb 2 N
  have hsum : ∑ j ∈ Finset.range N, S j = 0 := by
    simp_rw [S, Cover.sl, grid_cell_width]
    rw [← Finset.sum_div, grid_slope_sum hper hN, zero_div]
  have htotal : ∑ j ∈ Finset.range N, (S i - S j) = (N : ℝ) * S i := by
    rw [Finset.sum_sub_distrib, hsum, sub_zero]
    simp [nsmul_eq_mul]
  change |S i| ≤ C
  apply le_of_mul_le_mul_left _ hN₀
  calc
    (N : ℝ) * |S i| = |∑ j ∈ Finset.range N, (S i - S j)| := by
      rw [htotal, abs_mul, abs_of_pos hN₀]
    _ ≤ ∑ j ∈ Finset.range N, |S i - S j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range N, C := by
      apply Finset.sum_le_sum
      intro j hj
      have hjN := Finset.mem_range.mp hj
      have hij : S j - S i ≤ C := grid_slope_diff hper hQ hB hN hi hjN
      have hji : S i - S j ≤ C := grid_slope_diff hper hQ hB hN hjN hi
      exact abs_le.mpr ⟨by linarith only [hij], hji⟩
    _ = (N : ℝ) * C := by simp [nsmul_eq_mul]

private lemma Kp_add_intCast (xs : List ℝ) (t : ℝ) (k : ℤ) :
    Kp xs (t + (k : ℝ)) = Kp xs t := by
  simp only [Kp, show ∀ x : ℝ, t + (k : ℝ) - x = t - x + (k : ℝ) by intro x; ring,
    Int.fract_add_intCast]

/-- The dyadic cell estimate transfers the chain bound to the right slope `Kp`. -/
theorem b2_Kp_log {init xs : List ℝ} (hxs : GreedyFrom B2 init xs) (J : ℕ) (hJ : 1 ≤ J)
    (hn : (xs.length : ℝ) ≤ 2 ^ J) (t : ℝ) :
    |Kp xs t| ≤ 3 * (3 + 9 * init.length / 8) * J + (2 * init.length + 7) := by
  let N : ℕ := 2 ^ J
  have hN₂ : 2 ≤ N := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ N := Nat.pow_le_pow_right (by norm_num) hJ
  have hN₀ : (0 : ℝ) < N := by positivity
  have hN₂' : (2 : ℝ) ≤ N := by exact_mod_cast hN₂
  have hpow : (N : ℝ) = (2 : ℝ) ^ J := by simp [N]
  have hlog : Real.logb 2 (N : ℝ) = (J : ℝ) := by
    rw [hpow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  -- Shift by the quotient of the cell index to land in the grid of one period.
  let k : ℤ := ⌊t * (N : ℝ)⌋
  let q : ℤ := k / (N : ℤ)
  let r : ℤ := k % (N : ℤ)
  let i : ℕ := r.toNat
  have hir : (i : ℤ) = r := Int.toNat_of_nonneg (Int.emod_nonneg k (by positivity))
  have hr : r < (N : ℤ) := Int.emod_lt_of_pos k (by positivity)
  have hi : i < N := by exact_mod_cast (hir.symm ▸ hr)
  have hk : (k : ℝ) = (i : ℝ) + (q : ℝ) * N := by
    exact_mod_cast (show k = (i : ℤ) + q * N by rw [hir]; exact (Int.emod_add_ediv_mul k N).symm)
  have hleft : (i : ℝ) / N ≤ t - (q : ℝ) := by
    rw [div_le_iff₀ hN₀, sub_mul]
    linarith only [hk, Int.floor_le (t * (N : ℝ))]
  have hright : t - (q : ℝ) ≤ (i : ℝ) / N + 1 / N := by
    rw [← add_div, le_div_iff₀ hN₀, sub_mul]
    linarith only [hk, Int.lt_floor_add_one (t * (N : ℝ))]
  have hw : (1 : ℝ) / N ≤ 1 / 2 := by
    rwa [div_le_div_iff₀ hN₀ (by norm_num), one_mul, one_mul]
  have hnw : (xs.length : ℝ) * (1 / N) ≤ 1 := by
    rwa [mul_one_div, div_le_one hN₀, hpow]
  have hcell := Kp_cell hxs ((i : ℝ) / N) (1 / N) (t - (q : ℝ)) (by positivity) hw hnw hleft hright
  have hshift : Kp xs (t - (q : ℝ)) = Kp xs t := by
    simpa only [Int.cast_neg, sub_eq_add_neg] using Kp_add_intCast xs t (-q)
  rw [hshift, ← add_div, ← grid_cell_width N i, ← Cover.sl] at hcell
  have hslope := grid_slope_abs (Qp_per xs) (Qp_HT hxs) (by positivity) (by omega) hi
  rw [hlog] at hslope
  calc
    |Kp xs t| ≤ |Kp xs t - Cover.sl (Qp xs) ((i : ℝ) / N) (((i : ℝ) + 1) / N)| +
        |Cover.sl (Qp xs) ((i : ℝ) / N) (((i : ℝ) + 1) / N)| := by
      simpa only [sub_zero] using abs_sub_le (Kp xs t)
        (Cover.sl (Qp xs) ((i : ℝ) / N) (((i : ℝ) + 1) / N)) 0
    _ ≤ _ := by simpa only [add_comm] using add_le_add hcell hslope

/-- The discrepancy of every arc of length less than one is bounded by the chain estimate. -/
theorem b2_arc_discrepancy_chain {init xs : List ℝ} (hxs : GreedyFrom B2 init xs) (J : ℕ) (hJ : 1 ≤ J)
    (hn : (xs.length : ℝ) ≤ 2 ^ J) (α ℓ : ℝ) (h0 : 0 ≤ ℓ) (h1 : ℓ < 1) :
    |(arcCount xs α ℓ : ℝ) - xs.length * ℓ| ≤
      2 * (3 * (3 + 9 * init.length / 8) * J + (2 * init.length + 7)) := by
  rw [← Kp_arc xs α ℓ h0 h1]
  calc
    _ ≤ |Kp xs (α + ℓ)| + |Kp xs α| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (Kp xs (α + ℓ)) (-Kp xs α)
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add (b2_Kp_log hxs J hJ hn (α + ℓ)) (b2_Kp_log hxs J hJ hn α)

end Circle
end GreedyDiscrepancy
