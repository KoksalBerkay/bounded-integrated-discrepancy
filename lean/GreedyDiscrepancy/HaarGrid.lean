import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The discrete Haar identity on dyadic grids

For a `1`-periodic `Q : ℝ → ℝ` let `F_j = 2^j Σ_{i < 2^j} (Q((i+1)/2^j) − Q(i/2^j))²`. Passing from the
grid of spacing `2^{-j}` to `2^{-(j+1)}` splits each square into a coarse square and a second
difference (`(a² + b²)·2 = (a+b)² + (a−b)²`):

  `F_{j+1} = F_j + (1/(2N)) Σ_{c<2^j} d_{2c+1}²`,  `N = 2^{j+1}`,
  `d_x = N (Q((x+1)/N) + Q((x−1)/N) − 2 Q(x/N))`.

Since `F_0 = (Q 1 − Q 0)² = 0`, `F_J` is the sum of these level terms (`F_eq_sum`).
-/

namespace GreedyDiscrepancy
namespace Haar

open Finset

/-- `2^j Σ_{i<2^j} (Q((i+1)/2^j) − Q(i/2^j))²`. -/
noncomputable def F (Q : ℝ → ℝ) (j : ℕ) : ℝ :=
  (2 : ℝ) ^ j * ∑ i ∈ range (2 ^ j), (Q (((i : ℝ) + 1) / 2 ^ j) - Q ((i : ℝ) / 2 ^ j)) ^ 2

/-- The normalised second difference at grid point `x` of the grid with `N` points. -/
noncomputable def d2 (Q : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (N : ℝ) * (Q ((x + 1) / N) + Q ((x - 1) / N) - 2 * Q (x / N))

/-- The level term: `(1/(2N)) Σ_{c<2^j} d_{2c+1}²` with `N = 2^{j+1}`. -/
noncomputable def level (Q : ℝ → ℝ) (j : ℕ) : ℝ :=
  1 / (2 * (2 : ℝ) ^ (j + 1)) * ∑ c ∈ range (2 ^ j), (d2 Q (2 ^ (j + 1)) (2 * (c : ℝ) + 1)) ^ 2

lemma sum_range_two_mul (f : ℕ → ℝ) (M : ℕ) :
    ∑ i ∈ range (2 * M), f i = ∑ c ∈ range M, (f (2 * c) + f (2 * c + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

lemma F_succ (Q : ℝ → ℝ) (j : ℕ) : F Q (j + 1) = F Q j + level Q j := by
  have hM : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2 : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
  unfold F level d2
  rw [show 2 ^ (j + 1) = 2 * 2 ^ j by ring, sum_range_two_mul, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  push_cast
  rw [h2]
  have e1 : (2 * (c : ℝ) + 1 + 1) / (2 * 2 ^ j) = ((c : ℝ) + 1) / 2 ^ j := by
    field_simp; ring
  have e2 : (2 * (c : ℝ)) / (2 * 2 ^ j) = (c : ℝ) / 2 ^ j := by field_simp
  have e3 : (2 * (c : ℝ) + 1 - 1) / (2 * 2 ^ j) = (c : ℝ) / 2 ^ j := by field_simp; ring
  rw [e1, e2, e3]
  field_simp
  ring

lemma F_zero (Q : ℝ → ℝ) (hper : ∀ u, Q (u + 1) = Q u) : F Q 0 = 0 := by
  unfold F
  simp only [pow_zero, range_one, sum_singleton, Nat.cast_zero, zero_add, div_one, one_mul]
  have := hper 0
  rw [zero_add] at this
  rw [this]; ring

/-- **Discrete Haar identity.** `F_J = Σ_{j<J} level_j`. -/
lemma F_eq_sum (Q : ℝ → ℝ) (hper : ∀ u, Q (u + 1) = Q u) (J : ℕ) :
    F Q J = ∑ j ∈ range J, level Q j := by
  induction J with
  | zero => simp [F_zero Q hper]
  | succ J ih => rw [F_succ, ih, sum_range_succ]

end Haar
end GreedyDiscrepancy
