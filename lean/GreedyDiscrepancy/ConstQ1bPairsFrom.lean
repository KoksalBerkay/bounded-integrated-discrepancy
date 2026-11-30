import GreedyDiscrepancy.ConstQ1bSharpStatement

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Filter Fourier Finset

/-- The pointwise pair bound implies the uncovered budget after any fixed transition band. -/
theorem q1b_M2_of_pointwise_pairs_from (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1) = x i :: xs i) (hg : ∀ i, IsStep B2 (xs i) (x i)) (R : ℕ)
    (hP : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i < q1bSharpPairs (xs n).length,
      q1bSharpCoveredCount (xs n).length (q1bSharpMatchedLength (xs 0).length (xs n)) + R ≤ i →
      q1bSharpPair (xs n) (q1bSharpDepth (xs n).length + 2*i) ≤ 1/9 + ε) :
    Q1bM2 xs := by
  intro ε hε
  let K : ℝ := 3/4 * (2 + ((xs 0).length : ℝ))^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hlen (n : ℕ) : (xs n).length = (xs 0).length + n := by
    induction n with
    | zero => simp
    | succ n ih => rw [hx, List.length_cons, ih, Nat.add_assoc]
  have hreach (n : ℕ) : GreedyFrom B2 (xs 0) (xs n) := by
    induction n with
    | zero => exact .base
    | succ n ih => rw [hx]; exact ih.step (hg n)
  have hlogNat : Tendsto (fun n => Nat.log 2 (xs n).length) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (2^b : ℕ)] with n hn
    rw [hlen]
    exact Nat.le_log_of_pow_le (by decide) (by omega)
  have hlog : Tendsto (fun n => (Nat.log 2 (xs n).length : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hlogNat
  filter_upwards [hP (ε/2) (by positivity), hlog.eventually_ge_atTop (2 * (2*K*R) / ε)]
    with n hn hfixed
  let a := (xs n).length
  let p := q1bSharpPairs a
  let u := q1bSharpCoveredCount a (q1bSharpMatchedLength (xs 0).length (xs n))
  have hcount : p-u ≤ Nat.log 2 a := by
    dsimp only [p, q1bSharpPairs]
    omega
  have hunif (j : ℕ) : hScale (dyScale j) (xs n) ≤ K :=
    q1b_sharp_dyScale_uniform (hreach n) j
  change (∑ i ∈ range (p-u),
    (q1bSharpPair (xs n) (q1bSharpDepth a + 2*(u+i)) - 1/9)) ≤ ε*(Nat.log 2 a : ℝ)
  calc
    _ ≤ ∑ i ∈ range (p-u), (ε/2 + if i < R then 2*K else 0) := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.1 hi
      by_cases h : i < R
      · rw [if_pos h, q1bSharpPair]
        linarith [hunif (q1bSharpDepth a + 2*(u+i)),
          hunif (q1bSharpDepth a + 2*(u+i) + 1)]
      · rw [if_neg h, add_zero]
        have hb := hn (u+i) (by change u+i < p; omega)
          (by change u+R ≤ u+i; omega)
        linarith
    _ = (p-u : ℕ)*(ε/2) + ∑ i ∈ range (p-u), (if i < R then 2*K else 0) := by
      rw [sum_add_distrib]
      simp
    _ ≤ (Nat.log 2 a : ℝ)*(ε/2) + R*(2*K) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (by positivity)
      · calc
          _ = ∑ i ∈ (range (p-u)).filter (fun i => i < R), 2*K := by rw [sum_filter]
          _ ≤ ∑ _i ∈ range R, 2*K := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro i hi
              exact mem_range.2 (mem_filter.1 hi).2
            · intro i _ _
              positivity
          _ = R*(2*K) := by simp
    _ ≤ _ := by
      have h := (div_le_iff₀ hε).1 hfixed
      change 2 * (2*K*R) ≤ (Nat.log 2 a : ℝ) * ε at h
      linarith

end GreedyDiscrepancy.Circle
