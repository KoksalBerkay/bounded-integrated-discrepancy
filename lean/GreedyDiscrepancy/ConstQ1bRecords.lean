import GreedyDiscrepancy.ConstQ1bTimeShift

/-!
# The record reduction of M2

Failure of the sharp eventual bound produces, for some `δ > 0` and every level `K`, a record time `n`:
the tilted energy `R(t) = energy (xs t) - (1/18 + δ/2) log₂ |xs t|` is at least `K` at `n` and at least
as large as at every earlier time. Equivalently the energy grew at slope at least `1/18 + δ/2` over every
window ending at `n`. M2 is therefore equivalent to excluding such steep records.
-/

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Filter

/-- The tilted energy with slope `c`. -/
noncomputable def q1bTilt (xs : ℕ → List ℝ) (c : ℝ) (t : ℕ) : ℝ :=
  energy (xs t) - c * Real.logb 2 ((xs t).length : ℝ)

/-- A record of the tilted energy at level `K`: at least `K`, and at least every earlier value. -/
def q1bSteepRecord (xs : ℕ → List ℝ) (c K : ℝ) (n : ℕ) : Prop :=
  K ≤ q1bTilt xs c n ∧ ∀ a ≤ n, q1bTilt xs c a ≤ q1bTilt xs c n

/-- Any value at least `K` at some time produces a record at level `K` no later than that time. -/
lemma q1b_exists_record (xs : ℕ → List ℝ) (c K : ℝ) {n₀ : ℕ} (h : K ≤ q1bTilt xs c n₀) :
    ∃ n ≤ n₀, q1bSteepRecord xs c K n := by
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image (Finset.range (n₀ + 1)) (q1bTilt xs c)
    ⟨n₀, Finset.self_mem_range_succ n₀⟩
  have hn' : n ≤ n₀ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  refine ⟨n, hn', le_trans h (hmax n₀ (Finset.self_mem_range_succ n₀)), fun a ha => ?_⟩
  exact hmax a (Finset.mem_range.2 (Nat.lt_succ_of_le (ha.trans hn')))

/-- At a record the energy grew with slope at least `c` over every earlier window. -/
lemma q1b_record_steep {xs : ℕ → List ℝ} {c K : ℝ} {n : ℕ} (h : q1bSteepRecord xs c K n) {a : ℕ}
    (ha : a ≤ n) :
    c * (Real.logb 2 ((xs n).length : ℝ) - Real.logb 2 ((xs a).length : ℝ)) ≤
      energy (xs n) - energy (xs a) := by
  have := h.2 a ha; unfold q1bTilt at this; linarith

/-- **Record reduction.** If M2 fails, there is `δ > 0` such that the tilted energy with slope `1/18 + δ/2`
has records at every level `K`, arbitrarily late. Contrapositively, excluding such steep records proves M2. -/
theorem q1b_not_M2_steep_records (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1) = x i :: xs i) (hg : ∀ i, IsStep B2 (xs i) (x i)) (h : ¬ Q1bM2 xs) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℝ, ∀ N : ℕ, ∃ n, N < n ∧ q1bSteepRecord xs (1/18 + δ/2) K n := by
  rw [q1b_M2_iff_sharp_eventually xs x hx hg] at h
  push Not at h
  obtain ⟨δ, hδ, hfreq⟩ := h
  refine ⟨δ, hδ, fun K N => ?_⟩
  have hl : ∀ t, (xs t).length = (xs 0).length + t := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [hx t, List.length_cons, ih]; ring
  have hlog : Tendsto (fun t : ℕ => Real.logb 2 ((xs t).length : ℝ)) atTop atTop := by
    have hfun : (fun t : ℕ => ((xs t).length : ℝ)) = fun t : ℕ => ((xs 0).length : ℝ) + (t : ℝ) := by
      funext t; rw [hl t]; push_cast; ring
    have : Tendsto (fun t : ℕ => ((xs t).length : ℝ)) atTop atTop := by
      rw [hfun]; exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    exact (Real.tendsto_logb_atTop (by norm_num)).comp this
  set c : ℝ := 1/18 + δ/2
  set S : ℝ := (Finset.range (N + 1)).sup' ⟨0, by simp⟩ (q1bTilt xs c)
  set M : ℝ := max K S + 1
  obtain ⟨n₀, hE, hbig⟩ := (hfreq.and_eventually (hlog.eventually_ge_atTop (2 * M / δ))).exists
  have htilt : M ≤ q1bTilt xs c n₀ := by
    unfold q1bTilt
    have h1 : M ≤ δ / 2 * Real.logb 2 ((xs n₀).length : ℝ) := by
      have := (div_le_iff₀ hδ).1 hbig; linarith
    simp only [c]; nlinarith
  obtain ⟨n, hnle, hrec⟩ := q1b_exists_record xs c M htilt
  refine ⟨n, ?_, le_trans (le_trans (le_max_left _ _) (by linarith)) hrec.1, hrec.2⟩
  by_contra hN
  push Not at hN
  have hS : q1bTilt xs c n ≤ S := Finset.le_sup' (q1bTilt xs c) (Finset.mem_range.2 (Nat.lt_succ_of_le hN))
  have : S + 1 ≤ q1bTilt xs c n := le_trans (by simp only [M]; linarith [le_max_right K S]) hrec.1
  linarith

end GreedyDiscrepancy.Circle
