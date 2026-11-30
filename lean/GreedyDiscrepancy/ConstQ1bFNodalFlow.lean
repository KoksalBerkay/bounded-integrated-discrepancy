import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Finset

/-! box-nodal-contact-flow (finite weak duality) and box-nodal-adjacent-flow
(cyclic summation by parts with adjacent edges). -/

/-- Weak duality: with `f_j - f_i ≤ C_ij` and a nonnegative flow `p`, the divergence
`ω_j = ∑_i p_ij - ∑_k p_jk` satisfies `∑ ω_j f_j ≤ ∑ p_ij C_ij`. -/
theorem q1b_nodal_flow_dual {ι : Type*} [Fintype ι] (f : ι → ℝ) (C p : ι → ι → ℝ)
    (hC : ∀ i j, f j - f i ≤ C i j) (hp : ∀ i j, 0 ≤ p i j) :
    ∑ j, (∑ i, p i j - ∑ k, p j k) * f j ≤ ∑ i, ∑ j, p i j * C i j := by
  have e : ∑ j, (∑ i, p i j - ∑ k, p j k) * f j = ∑ i, ∑ j, p i j * (f j - f i) := by
    simp only [sub_mul, sum_mul, mul_sub, sum_sub_distrib]
    congr 1
    exact sum_comm
  rw [e]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hC i j) (hp i j)

/-- Cyclic summation by parts on `Fin (m+1)` sites (indices mod `m+1` via `Fin` addition):
for `∑ ω = 0` and `z_j = λ - ∑_{i ≤ j} ω_i`, `∑ ω_j f_j = ∑ z_j (f_{j+1} - f_j)`. Written for
sequences on `ℕ` with period `N`. -/
theorem q1b_cyclic_parts (N : ℕ) (ω f : ℕ → ℝ) (lam : ℝ)
    (hf : f N = f 0) (hω : ∑ j ∈ range N, ω j = 0) :
    ∑ j ∈ range N, ω j * f j =
      ∑ j ∈ range N, (lam - ∑ i ∈ range (j + 1), ω i) * (f (j + 1) - f j) := by
  -- Abel summation: ∑_{j<N} z_j (f_{j+1} - f_j) = z_{N-1} f_N - z_0 f_0 - ∑_{1≤j<N} (z_j - z_{j-1}) f_j
  have key : ∀ K : ℕ, ∑ j ∈ range K, (lam - ∑ i ∈ range (j + 1), ω i) * (f (j + 1) - f j) =
      (lam - ∑ i ∈ range K, ω i) * f K - lam * f 0 + ∑ j ∈ range K, ω j * f j := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, ih]
      simp only [sum_range_succ]
      ring
  rw [key N, hω, hf]; ring

/-- The adjacent-edge bound: if `f_{j+1} - f_j ≤ C⁺_j` and `f_j - f_{j+1} ≤ C⁻_j`, then for any
weights `z_j`, `∑ z_j (f_{j+1} - f_j) ≤ ∑ [(z_j)₊ C⁺_j + (-z_j)₊ C⁻_j]`. -/
theorem q1b_adjacent_flow_bound (N : ℕ) (z f Cp Cm : ℕ → ℝ)
    (hp : ∀ j, f (j + 1) - f j ≤ Cp j) (hm : ∀ j, f j - f (j + 1) ≤ Cm j) :
    ∑ j ∈ range N, z j * (f (j + 1) - f j) ≤
      ∑ j ∈ range N, (max (z j) 0 * Cp j + max (-z j) 0 * Cm j) := by
  refine sum_le_sum fun j _ => ?_
  rcases le_total 0 (z j) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -z j ≤ 0), zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (hp j) h
  · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -z j), zero_mul, zero_add]
    have := mul_le_mul_of_nonneg_left (hm j) (by linarith : 0 ≤ -z j)
    linarith

end GreedyDiscrepancy.Circle

#print axioms GreedyDiscrepancy.Circle.q1b_nodal_flow_dual
#print axioms GreedyDiscrepancy.Circle.q1b_cyclic_parts
#print axioms GreedyDiscrepancy.Circle.q1b_adjacent_flow_bound
