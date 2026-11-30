import GreedyDiscrepancy.NonConvexMain

/-!
# The lower Fourier bound alone does not give logarithmic energy

For `1 < s < 2` the kernel `f_s(t) = ∑_{m≥1} m^{-s} cos(2π m t)` is continuous, even, has mean
zero and Fourier coefficients `m^{-s}/2 ≥ 1/(2m²)`. Nevertheless every list of `n ≥ 1` points has
energy at least `2^{-s-1} n^{2-s}` (`counter_energy_ge`), by the Fejér kernel. So Open Problem 1 of
Brown and Steinerberger fails when only the lower Fourier bound is assumed.
-/

namespace GreedyDiscrepancy
namespace Fourier

open Real Circle

/-- The Fejér identity: `2 ∑_{m<L} (L-m) cos(mθ) − L = (∑_{r<L} cos rθ)² + (∑_{r<L} sin rθ)²`. -/
lemma fejer (θ : ℝ) (L : ℕ) :
    2 * ∑ m ∈ Finset.range L, ((L : ℝ) - m) * cos (m * θ) - L =
      (∑ r ∈ Finset.range L, cos (r * θ)) ^ 2 + (∑ r ∈ Finset.range L, sin (r * θ)) ^ 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hterm : ∀ m ∈ Finset.range L,
        cos (((L - 1 - m : ℕ) : ℝ) * θ) * cos (L * θ) + sin (((L - 1 - m : ℕ) : ℝ) * θ) * sin (L * θ)
          = cos (((m : ℝ) + 1) * θ) := by
      intro m hm
      have hmL : m < L := Finset.mem_range.mp hm
      calc _ = cos (L * θ - ((L - 1 - m : ℕ) : ℝ) * θ) := by rw [cos_sub]; ring
        _ = cos (((m : ℝ) + 1) * θ) := by
          congr 1
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hcross : (∑ r ∈ Finset.range L, cos (r * θ)) * cos (L * θ) +
        (∑ r ∈ Finset.range L, sin (r * θ)) * sin (L * θ) =
        ∑ m ∈ Finset.range L, cos (((m : ℝ) + 1) * θ) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_range_reflect (fun r => cos (r * θ) * cos (L * θ) + sin (r * θ) * sin (L * θ))]
      exact Finset.sum_congr rfl hterm
    have e1 : ∑ x ∈ Finset.range L, ((L : ℝ) + 1 - x) * cos (x * θ) =
        ∑ x ∈ Finset.range L, ((L : ℝ) - x) * cos (x * θ) + ∑ x ∈ Finset.range L, cos (x * θ) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro x _; ring
    have e2 : ∑ x ∈ Finset.range L, cos ((x : ℝ) * θ) + cos ((L : ℝ) * θ) =
        1 + ∑ m ∈ Finset.range L, cos (((m : ℝ) + 1) * θ) := by
      have := Finset.sum_range_succ (fun x : ℕ => cos ((x : ℝ) * θ)) L
      rw [← this, Finset.sum_range_succ']
      push_cast; simp only [zero_mul, cos_zero]; ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun r : ℕ => cos ((r : ℝ) * θ)),
      Finset.sum_range_succ (fun r : ℕ => sin ((r : ℝ) * θ))]
    push_cast
    rw [e1]
    have hsc := sin_sq_add_cos_sq ((L : ℝ) * θ)
    nlinarith [ih, hcross, e2]

/-- Double sums over a list dominate the diagonal for a nonnegative function. -/
lemma double_sum_ge_diag (g : ℝ → ℝ → ℝ) (hg : ∀ x y, 0 ≤ g x y) (xs : List ℝ) :
    (xs.map fun x => g x x).sum ≤ (xs.map fun x => (xs.map fun y => g x y).sum).sum := by
  apply List.sum_le_sum
  intro x hx
  exact List.single_le_sum (fun z hz => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz; exact hg x y) _
    (List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- The Fejér coefficients. -/
noncomputable def fejC (M : ℕ) (k : ℕ) : ℝ := if k < M then (M : ℝ) - k else 0

lemma fejC_support (M : ℕ) : ∀ k, M ≤ k → fejC M k = 0 := fun k hk => by
  simp [fejC, not_lt.mpr hk]

lemma kser_fejC (M : ℕ) (t : ℝ) :
    kser (fejC M) t = ∑ k ∈ Finset.range M, 2 * ((M : ℝ) - k) * cos (om k * t) := by
  unfold kser tser
  rw [tsum_eq_sum (s := Finset.range M)]
  · apply Finset.sum_congr rfl
    intro k hk; simp [fejC, Finset.mem_range.mp hk]
  · intro k hk; rw [Finset.mem_range, not_lt] at hk; simp [fejC, not_lt.mpr hk]

/-- The Fejér kernel is nonnegative: `(M+1) + kser (fejC M) ≥ 0`, with value `(M+1)²` at `0`. -/
lemma fejer_kernel (M : ℕ) (t : ℝ) :
    (M : ℝ) + 1 + kser (fejC M) t =
      (∑ r ∈ Finset.range (M + 1), cos (r * (2 * π * t))) ^ 2 +
        (∑ r ∈ Finset.range (M + 1), sin (r * (2 * π * t))) ^ 2 := by
  rw [← fejer, kser_fejC]
  have hR : ∑ m ∈ Finset.range (M + 1), (((M + 1 : ℕ) : ℝ) - m) * cos (m * (2 * π * t)) =
      (M : ℝ) + 1 + ∑ k ∈ Finset.range M, ((M : ℝ) - k) * cos (om k * t) := by
    rw [Finset.sum_range_succ']
    have e : ∀ k ∈ Finset.range M,
        (((M + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) * cos (((k + 1 : ℕ) : ℝ) * (2 * π * t)) =
          ((M : ℝ) - k) * cos (om k * t) := by
      intro k _
      rw [show ((k + 1 : ℕ) : ℝ) * (2 * π * t) = om k * t by unfold om; push_cast; ring]
      push_cast; ring
    rw [Finset.sum_congr rfl e]
    push_cast; simp only [zero_mul, cos_zero]; ring
  have hL : ∑ k ∈ Finset.range M, 2 * ((M : ℝ) - k) * cos (om k * t) =
      2 * ∑ k ∈ Finset.range M, ((M : ℝ) - k) * cos (om k * t) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  rw [hR, hL]; push_cast; ring

lemma fejer_kernel_nonneg (M : ℕ) (t : ℝ) : 0 ≤ (M : ℝ) + 1 + kser (fejC M) t := by
  rw [fejer_kernel]; positivity

lemma fejer_kernel_zero (M : ℕ) : (M : ℝ) + 1 + kser (fejC M) 0 = ((M : ℝ) + 1) ^ 2 := by
  rw [fejer_kernel]; simp

/-- **Fejér lower bound** for the weighted exponential sums. -/
lemma sum_map_const' (xs : List ℝ) (r : ℝ) : (xs.map fun _ => r).sum = xs.length * r := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring

lemma fejer_energy_ge (M : ℕ) (xs : List ℝ) :
    (xs.length : ℝ) * ((M : ℝ) + 1) ^ 2 - (xs.length : ℝ) ^ 2 * ((M : ℝ) + 1) ≤
      energyF (kser (fejC M)) xs := by
  have hd := double_sum_ge_diag (fun x y => (M : ℝ) + 1 + kser (fejC M) (x - y))
    (fun x y => fejer_kernel_nonneg M (x - y)) xs
  simp only [sub_self, fejer_kernel_zero] at hd
  have hl : (xs.map fun _ : ℝ => ((M : ℝ) + 1) ^ 2).sum = xs.length * ((M : ℝ) + 1) ^ 2 :=
    sum_map_const' xs _
  rw [hl] at hd
  have hsplit : (xs.map fun x => (xs.map fun y => (M : ℝ) + 1 + kser (fejC M) (x - y)).sum).sum =
      (xs.length : ℝ) ^ 2 * ((M : ℝ) + 1) + energyF (kser (fejC M)) xs := by
    unfold energyF pot
    have : ∀ x, (xs.map fun y => (M : ℝ) + 1 + kser (fejC M) (x - y)).sum =
        xs.length * ((M : ℝ) + 1) + (xs.map fun y => kser (fejC M) (x - y)).sum := by
      intro x; rw [List.sum_map_add, sum_map_const']
    simp_rw [this]
    rw [List.sum_map_add, sum_map_const']; ring
  rw [hsplit] at hd
  linarith

/-- The counterexample kernel `∑_{m≥1} m^{-s} cos(2π m t)`. -/
noncomputable def cntC (s : ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ (-s) / 2

lemma cntC_lower {s : ℝ} (hs : s ≤ 2) (k : ℕ) : (1 / 2) / ((k : ℝ) + 1) ^ 2 ≤ cntC s k := by
  unfold cntC
  have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  have : ((k : ℝ) + 1) ^ (-(2 : ℝ)) ≤ ((k : ℝ) + 1) ^ (-s) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  rw [Real.rpow_neg (by positivity), Real.rpow_two] at this
  rw [div_div, mul_comm, ← div_div, one_div]
  linarith [this]

/-- **The lower Fourier bound does not suffice.** For `1 < s ≤ 2`, every list of `n ≥ 1` points
has `E_n(f_s) ≥ 2^{-s-1} n^{2-s}`. -/
theorem counter_energy_ge {s : ℝ} (hs : 1 < s) (xs : List ℝ) (hn : 1 ≤ xs.length) :
    (2 : ℝ) ^ (-s - 1) * (xs.length : ℝ) ^ (2 - s) ≤ energyF (kser (cntC s)) xs := by
  set n := xs.length with hndef
  set M := 2 * n - 1 with hM
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hM1 : (M : ℝ) + 1 = 2 * n := by rw [hM, Nat.cast_sub (by omega)]; push_cast; ring
  have hcpos : ∀ k, 0 ≤ cntC s k := fun k => by unfold cntC; positivity
  have hcsum : Summable fun k => |cntC s k| := by
    have h := (Real.summable_nat_rpow_inv.mpr hs)
    have h2 := (summable_nat_add_iff 1).mpr h
    refine (h2.div_const 2).congr (fun k => ?_)
    rw [abs_of_nonneg (hcpos k)]
    unfold cntC
    push_cast
    rw [Real.rpow_neg (by positivity)]
  have hdsum := summable_finite M (fejC_support M)
  have hfe := fejer_energy_ge M xs
  rw [energy_kser hdsum] at hfe
  rw [energy_kser hcsum]
  -- compare termwise on the first M modes
  have hX : ∀ k, 0 ≤ CS k xs ^ 2 + SN k xs ^ 2 := fun k => by positivity
  have hfin : ∑' k, 2 * fejC M k * (CS k xs ^ 2 + SN k xs ^ 2) =
      ∑ k ∈ Finset.range M, 2 * fejC M k * (CS k xs ^ 2 + SN k xs ^ 2) := by
    rw [tsum_eq_sum (s := Finset.range M)]
    intro k hk; rw [Finset.mem_range, not_lt] at hk; simp [fejC_support M k hk]
  rw [hfin] at hfe
  have hcmp : ∀ k ∈ Finset.range M,
      (2 * n : ℝ) ^ (-s) / (2 * (2 * n)) * (2 * fejC M k * (CS k xs ^ 2 + SN k xs ^ 2)) ≤
        2 * cntC s k * (CS k xs ^ 2 + SN k xs ^ 2) := by
    intro k hk
    have hkM : k < M := Finset.mem_range.mp hk
    have hfk : fejC M k = (M : ℝ) - k := by simp [fejC, hkM]
    have hk1 : (k : ℝ) + 1 ≤ 2 * n := by
      have : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hkM
      linarith
    have hpow : (2 * n : ℝ) ^ (-s) ≤ ((k : ℝ) + 1) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hk1 (by linarith)
    have hfrac : 2 * fejC M k / (2 * (2 * n)) ≤ 1 := by
      rw [hfk, div_le_one (by positivity)]
      have : (M : ℝ) ≤ 2 * n := by linarith
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have hkM' : (k : ℝ) + 1 ≤ M := by exact_mod_cast hkM
    have hfk0 : 0 ≤ fejC M k := by rw [hfk]; linarith
    unfold cntC
    have hpow0 : 0 ≤ (2 * n : ℝ) ^ (-s) := by positivity
    calc (2 * n : ℝ) ^ (-s) / (2 * (2 * n)) * (2 * fejC M k * (CS k xs ^ 2 + SN k xs ^ 2))
        = (2 * n : ℝ) ^ (-s) * (2 * fejC M k / (2 * (2 * n))) * (CS k xs ^ 2 + SN k xs ^ 2) := by
          field_simp
      _ ≤ (2 * n : ℝ) ^ (-s) * 1 * (CS k xs ^ 2 + SN k xs ^ 2) := by
          gcongr
      _ ≤ ((k : ℝ) + 1) ^ (-s) * (CS k xs ^ 2 + SN k xs ^ 2) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right hpow (hX k)
      _ = 2 * (((k : ℝ) + 1) ^ (-s) / 2) * (CS k xs ^ 2 + SN k xs ^ 2) := by ring
  have hpart : ∑ k ∈ Finset.range M, 2 * cntC s k * (CS k xs ^ 2 + SN k xs ^ 2) ≤
      ∑' k, 2 * cntC s k * (CS k xs ^ 2 + SN k xs ^ 2) :=
    (summable_termE hcsum hcpos xs).sum_le_tsum _ (fun k _ => term_nonneg hcpos k xs)
  have hlow : (2 * n : ℝ) ^ (-s) / (2 * (2 * n)) *
      ((n : ℝ) * ((M : ℝ) + 1) ^ 2 - (n : ℝ) ^ 2 * ((M : ℝ) + 1)) ≤
      ∑' k, 2 * cntC s k * (CS k xs ^ 2 + SN k xs ^ 2) := by
    refine le_trans ?_ ((Finset.sum_le_sum hcmp).trans hpart)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hfe (by positivity)
  refine le_trans (le_of_eq ?_) hlow
  rw [hM1]
  have e2 : (2 * n : ℝ) ^ (-s) = (2 : ℝ) ^ (-s) * (n : ℝ) ^ (-s) :=
    Real.mul_rpow (by norm_num) hn0.le
  have e3 : (2 : ℝ) ^ (-s - 1) = (2 : ℝ) ^ (-s) / 2 := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  have e4 : (n : ℝ) ^ (2 - s) = (n : ℝ) ^ (-s) * (n : ℝ) ^ 2 := by
    rw [show (2 : ℝ) - s = -s + 2 by ring, Real.rpow_add hn0, Real.rpow_two]
  rw [e2, e3, e4]
  field_simp
  ring

end Fourier
end GreedyDiscrepancy
