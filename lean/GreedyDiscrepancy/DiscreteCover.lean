import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A discrete covering lemma for one-sided second differences

Let `Q : ℝ → ℝ` be `1`-periodic and suppose its slope increments over three points with arm ratio at
most `2` are bounded above:

  `sl(t,b) − sl(a,t) ≤ B'`  whenever `a < t < b`, `b − a ≤ 1`, `t − a ≤ 2(b − t)`, `b − t ≤ 2(t − a)`,

where `sl(a,b) = (Q b − Q a)/(b − a)`. On the grid `ℤ/N` with spacing `w = 1/N`, the normalised
second differences `t_x = sl(xw, (x+1)w) − sl((x−1)w, xw)` sum to zero, are bounded above by `B'`,
and (by a geometric chain of slope increments, `chain`) the sum of `−t_x` over any set of `k` grid
points is at most `3 B' k log₂(N/k)`. This gives an exponential tail for the negative parts and the
`L²` bound `Σ_x t_x² ≤ 55 N B'²` (`sum_sq_le`).

This is the discrete form of the covering lemma behind the logarithmic energy bound.
-/

namespace GreedyDiscrepancy
namespace Cover

/-- Slope of `Q` between `a` and `b`. -/
noncomputable def sl (Q : ℝ → ℝ) (a b : ℝ) : ℝ := (Q b - Q a) / (b - a)

/-- One-sided bound on slope increments with arm ratio `≤ 2` on arcs of length `≤ 1`. -/
def HTBound (Q : ℝ → ℝ) (B' : ℝ) : Prop :=
  ∀ a t b : ℝ, a < t → t < b → b - a ≤ 1 → t - a ≤ 2 * (b - t) → b - t ≤ 2 * (t - a) →
    sl Q t b - sl Q a t ≤ B'

section Chain

variable {Q : ℝ → ℝ} {B' : ℝ}

lemma logb_two_mul (x : ℝ) (hx : 0 < x) : Real.logb 2 (2 * x) = 1 + Real.logb 2 x := by
  rw [Real.logb_mul (by norm_num) (ne_of_gt hx), Real.logb_self_eq_one (by norm_num)]

lemma logb_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : Real.logb 2 x ≤ Real.logb 2 y :=
  Real.logb_le_logb_of_le (by norm_num) hx hxy

/-- **Geometric chain.** Over `M` steps of size `s`, the last slope exceeds the first by at most
`3 log₂ M · B'`. -/
lemma chain (hQ : HTBound Q B') (hB : 0 ≤ B') :
    ∀ M : ℕ, 1 ≤ M → ∀ α s : ℝ, 0 < s → (M : ℝ) * s ≤ 1 →
      sl Q (α + ((M : ℝ) - 1) * s) (α + M * s) - sl Q α (α + s) ≤ 3 * Real.logb 2 M * B' := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro hM α s hs hMs
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    -- the three basic increments, all with step `s`
    have HT := fun a t b h1 h2 h3 h4 h5 => hQ a t b h1 h2 h3 h4 h5
    rcases Nat.lt_or_ge M 4 with hlt | hge
    · interval_cases M
      · simp
      · -- M = 2
        have h := HT α (α + s) (α + 2 * s) (by linarith) (by linarith) (by push_cast at hMs; linarith)
          (by linarith) (by linarith)
        have hl : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
        push_cast
        rw [show α + ((2 : ℝ) - 1) * s = α + s by ring, hl]
        rw [show α + 2 * s = α + 2 * s from rfl] at h
        linarith
      · -- M = 3
        have h1 := HT (α + s) (α + 2 * s) (α + 3 * s) (by linarith) (by linarith)
          (by push_cast at hMs; linarith) (by linarith) (by linarith)
        have h2 := HT α (α + s) (α + 2 * s) (by linarith) (by linarith)
          (by push_cast at hMs; linarith) (by linarith) (by linarith)
        have hl : (1 : ℝ) ≤ Real.logb 2 (3 : ℝ) := by
          rw [show (1 : ℝ) = Real.logb 2 2 by rw [Real.logb_self_eq_one (by norm_num)]]
          exact logb_mono (by norm_num) (by norm_num)
        push_cast
        rw [show α + ((3 : ℝ) - 1) * s = α + 2 * s by ring]
        nlinarith [mul_le_mul_of_nonneg_right hl hB]
    · rcases Nat.even_or_odd M with ⟨r, hr⟩ | ⟨r, hr⟩
      · -- M = 2M' + 2 with M' = r - 1
        set M' := r - 1 with hM'
        have hMe : M = 2 * M' + 2 := by omega
        have hM'1 : 1 ≤ M' := by omega
        have hlt : M' < M := by omega
        have hM'r : (M' : ℝ) = (M - 2) / 2 := by
          rw [hMe]; push_cast; ring
        have hih := ih M' hlt hM'1 (α + s) (2 * s) (by linarith) (by rw [hM'r]; nlinarith)
        have e1 : α + s + ((M' : ℝ) - 1) * (2 * s) = α + ((M : ℝ) - 3) * s := by rw [hM'r]; ring
        have e2 : α + s + (M' : ℝ) * (2 * s) = α + ((M : ℝ) - 1) * s := by rw [hM'r]; ring
        rw [e1, e2, show α + s + 2 * s = α + 3 * s by ring] at hih
        have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hge
        have hA := HT (α + ((M : ℝ) - 3) * s) (α + ((M : ℝ) - 1) * s) (α + M * s)
          (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
        have hC := HT α (α + s) (α + 3 * s) (by linarith) (by linarith) (by nlinarith)
          (by linarith) (by linarith)
        have hlog : 1 + Real.logb 2 M' ≤ Real.logb 2 M := by
          rw [← logb_two_mul _ (by positivity)]
          exact logb_mono (by positivity) (by rw [hM'r]; linarith)
        have hl0 : 0 ≤ Real.logb 2 M' := Real.logb_nonneg (by norm_num) (by exact_mod_cast hM'1)
        nlinarith
      · -- M = 2M' + 3 with M' = r - 1
        set M' := r - 1 with hM'
        have hMe : M = 2 * M' + 3 := by omega
        have hM'1 : 1 ≤ M' := by omega
        have hlt : M' < M := by omega
        have hM'r : (M' : ℝ) = (M - 3) / 2 := by
          rw [hMe]; push_cast; ring
        have hih := ih M' hlt hM'1 (α + s) (2 * s) (by linarith) (by rw [hM'r]; nlinarith)
        have e1 : α + s + ((M' : ℝ) - 1) * (2 * s) = α + ((M : ℝ) - 4) * s := by rw [hM'r]; ring
        have e2 : α + s + (M' : ℝ) * (2 * s) = α + ((M : ℝ) - 2) * s := by rw [hM'r]; ring
        rw [e1, e2, show α + s + 2 * s = α + 3 * s by ring] at hih
        have hM5 : (5 : ℝ) ≤ M := by
          have : 5 ≤ M := by omega
          exact_mod_cast this
        have hA := HT (α + ((M : ℝ) - 2) * s) (α + ((M : ℝ) - 1) * s) (α + M * s)
          (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
        have hB2 := HT (α + ((M : ℝ) - 4) * s) (α + ((M : ℝ) - 2) * s) (α + ((M : ℝ) - 1) * s)
          (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
        have hC := HT α (α + s) (α + 3 * s) (by linarith) (by linarith) (by nlinarith)
          (by linarith) (by linarith)
        have hlog : 1 + Real.logb 2 M' ≤ Real.logb 2 M := by
          rw [← logb_two_mul _ (by positivity)]
          exact logb_mono (by positivity) (by rw [hM'r]; linarith)
        have hl0 : 0 ≤ Real.logb 2 M' := Real.logb_nonneg (by norm_num) (by exact_mod_cast hM'1)
        nlinarith

end Chain

/-- The increment of consecutive slopes on the grid of spacing `1 / N`. -/
noncomputable def tx (Q : ℝ → ℝ) (N : ℕ) (x : ℤ) : ℝ :=
  sl Q ((x : ℝ) / N) (((x : ℝ) + 1) / N) - sl Q (((x : ℝ) - 1) / N) ((x : ℝ) / N)

section Discrete

variable {Q : ℝ → ℝ} {B' : ℝ} {N : ℕ}

lemma tx_le (hQ : HTBound Q B') (hN : 2 ≤ N) (x : ℤ) : tx Q N x ≤ B' := by
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := by linarith
  have hw : 0 < (1 : ℝ) / N := by positivity
  have hlen : (1 : ℝ) / N + 1 / N ≤ 1 := calc
    _ = 2 / (N : ℝ) := by ring
    _ ≤ 1 := (div_le_iff₀ hN₀).2 (by simpa using hN₂)
  unfold tx
  apply hQ
  all_goals
    repeat' first | rw [add_div] | rw [sub_div]
    linarith

private noncomputable def leftSlope (Q : ℝ → ℝ) (N : ℕ) (x : ℕ) : ℝ :=
  sl Q (((x : ℝ) - 1) / N) ((x : ℝ) / N)

private lemma tx_nat (x : ℕ) : tx Q N x = leftSlope Q N (x + 1) - leftSlope Q N x := by
  simp [tx, leftSlope]

private lemma leftSlope_add_period (hper : ∀ u, Q (u + 1) = Q u) (hN : 2 ≤ N) (x : ℕ) :
    leftSlope Q N (x + N) = leftSlope Q N x := by
  have hN₀ : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hshift (a : ℝ) : (a + N) / N = a / N + 1 := by rw [add_div, div_self hN₀]
  simp only [leftSlope, Nat.cast_add]
  rw [show (x : ℝ) + N - 1 = ((x : ℝ) - 1) + N by ring, hshift, hshift]
  unfold sl
  rw [hper, hper, add_sub_add_right_eq_sub]

lemma sum_tx_zero (hper : ∀ u, Q (u + 1) = Q u) (hN : 2 ≤ N) :
    ∑ x ∈ Finset.range N, tx Q N x = 0 := by
  simp_rw [tx_nat]
  rw [Finset.sum_range_sub]
  have hlast := leftSlope_add_period hper hN 0
  rw [zero_add] at hlast
  rw [hlast, sub_self]

private lemma sum_logb_le (k : ℕ) (hk : 0 < k) (M : ℕ → ℕ)
    (hM : ∀ i ∈ Finset.range k, 0 < M i) (hsum : ∑ i ∈ Finset.range k, M i = N)
    (hN : 0 < N) :
    ∑ i ∈ Finset.range k, Real.logb 2 (M i) ≤ (k : ℝ) * Real.logb 2 ((N : ℝ) / k) := by
  let y : ℝ := (N : ℝ) / k
  have hk₀ : (k : ℝ) ≠ 0 := by positivity
  have hy : 0 < y := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htotal : ∑ i ∈ Finset.range k, (M i : ℝ) = N := by exact_mod_cast hsum
  calc
    _ ≤ ∑ i ∈ Finset.range k, (Real.logb 2 y + ((M i : ℝ) / y - 1) / Real.log 2) := by
      apply Finset.sum_le_sum
      intro i hi
      have hm : (0 : ℝ) < M i := by exact_mod_cast hM i hi
      have ht := Real.log_le_sub_one_of_pos (div_pos hm hy)
      rw [Real.log_div hm.ne' hy.ne'] at ht
      have ht' := div_le_div_of_nonneg_right ht hlog.le
      rw [sub_div] at ht'
      unfold Real.logb
      linarith only [ht']
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, htotal]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [show (N : ℝ) / y = k by
        apply (div_eq_iff hy.ne').2
        dsimp [y]
        field_simp [hk₀]]
      rw [sub_self, zero_div, add_zero]

/-- Sum the chain bounds over gaps between successive elements in the sorted set. -/
private lemma sum_neg_tx_le (hper : ∀ u, Q (u + 1) = Q u) (hQ : HTBound Q B')
    (hB : 0 < B') (hN : 2 ≤ N) (S : Finset ℕ) (hS : S ⊆ Finset.range N) (hk : 0 < S.card) :
    ∑ x ∈ S, -tx Q N x ≤ 3 * B' * ((S.card : ℝ) * Real.logb 2 ((N : ℝ) / S.card)) := by
  let k := S.card
  -- `orderEmbOfFin` indexes `S.sort` (see `Finset.orderEmbOfFin_apply`).
  let e := S.orderEmbOfFin (rfl : S.card = k)
  let a := e ⟨0, hk⟩
  let s (i : ℕ) := if hi : i < k then e ⟨i, hi⟩ else a + N
  have hs₀ : s 0 = a := dif_pos hk
  have hsk : s k = a + N := dif_neg (Nat.lt_irrefl k)
  have hmem (i : Fin k) : e i ∈ S := Finset.orderEmbOfFin_mem _ _ _
  have hgrid (i : Fin k) : e i < N := Finset.mem_range.mp (hS (hmem i))
  have hstep (i : ℕ) (hi : i < k) : s i < s (i + 1) ∧ s (i + 1) ≤ s i + N := by
    dsimp only [s]
    by_cases hj : i + 1 < k
    · rw [dif_pos hi, dif_pos hj]
      exact ⟨e.strictMono (show (⟨i, hi⟩ : Fin k) < ⟨i + 1, hj⟩ from Nat.lt_succ_self i),
        by have := hgrid ⟨i + 1, hj⟩; omega⟩
    · rw [dif_pos hi, dif_neg hj]
      have ha : a ≤ e ⟨i, hi⟩ := e.monotone (Nat.zero_le i)
      have hiN := hgrid ⟨i, hi⟩
      omega
  let M (i : ℕ) := s (i + 1) - s i
  have hgap (i : ℕ) (hi : i < k) : 0 < M i ∧ M i ≤ N ∧ s i + M i = s (i + 1) := by
    have := hstep i hi
    dsimp [M]
    omega
  have hsum : ∑ i ∈ Finset.range k, M i = N := by
    have hcast : ∑ i ∈ Finset.range k, (M i : ℤ) = N := calc
      _ = ∑ i ∈ Finset.range k, ((s (i + 1) : ℤ) - s i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Int.ofNat_sub (Nat.le_of_lt (hstep i (Finset.mem_range.mp hi)).1)
      _ = N := by rw [Finset.sum_range_sub (fun i => (s i : ℤ)), hs₀, hsk, Nat.cast_add]; ring
    exact_mod_cast hcast
  have hindex (f : ℕ → ℝ) : ∑ i ∈ Finset.range k, f (s i) = ∑ x ∈ S, f x := by
    refine Finset.sum_bij (fun i hi => e ⟨i, Finset.mem_range.mp hi⟩) (fun i hi => hmem _) ?_ ?_ ?_
    · intro i hi j hj hij
      exact congrArg Fin.val (e.injective hij)
    · intro x hx
      let j := (S.orderIsoOfFin (rfl : S.card = k)).symm ⟨x, hx⟩
      exact ⟨j, Finset.mem_range.mpr j.isLt,
        congrArg Subtype.val ((S.orderIsoOfFin (rfl : S.card = k)).apply_symm_apply ⟨x, hx⟩)⟩
    · intro i hi
      dsimp only [s]
      rw [dif_pos (Finset.mem_range.mp hi)]
  have hcycle : ∑ i ∈ Finset.range k, (leftSlope Q N (s (i + 1)) - leftSlope Q N (s i + 1)) =
      ∑ x ∈ S, -tx Q N x := by
    have hshift : ∑ i ∈ Finset.range k, (leftSlope Q N (s (i + 1)) - leftSlope Q N (s i)) = 0 := by
      rw [Finset.sum_range_sub (fun i => leftSlope Q N (s i)), hs₀, hsk,
        leftSlope_add_period hper hN, sub_self]
    have hdiff := hindex (fun x => -tx Q N x)
    simp only [tx_nat, neg_sub, Finset.sum_sub_distrib] at hdiff ⊢
    rw [Finset.sum_sub_distrib] at hshift
    linarith
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hchain (i : ℕ) (hi : i ∈ Finset.range k) :
      leftSlope Q N (s (i + 1)) - leftSlope Q N (s i + 1) ≤
        3 * B' * Real.logb 2 (M i) := by
    obtain ⟨hm, hmN, heq⟩ := hgap i (Finset.mem_range.mp hi)
    have hmN' : (M i : ℝ) ≤ N := by exact_mod_cast hmN
    have heq' : (s i : ℝ) + M i = s (i + 1) := by exact_mod_cast heq
    have hlen : (M i : ℝ) * (1 / N) ≤ 1 := by
      rw [mul_one_div]
      exact (div_le_iff₀ hN₀).2 (by simpa using hmN')
    have hc := chain hQ hB.le (M i) hm ((s i : ℝ) / N) (1 / N) (by positivity) hlen
    simp only [mul_one_div, ← add_div, heq', show (s i : ℝ) + (M i - 1) = (s (i + 1) : ℝ) - 1 by
      linarith] at hc
    simpa only [leftSlope, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, mul_right_comm] using hc
  calc
    _ = ∑ i ∈ Finset.range k, (leftSlope Q N (s (i + 1)) - leftSlope Q N (s i + 1)) := hcycle.symm
    _ ≤ ∑ i ∈ Finset.range k, 3 * B' * Real.logb 2 (M i) := Finset.sum_le_sum hchain
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_logb_le k hk M (fun i hi => (hgap i (Finset.mem_range.mp hi)).1) hsum (by omega))
        (by positivity)

lemma tail (hper : ∀ u, Q (u + 1) = Q u) (hQ : HTBound Q B') (hB : 0 < B')
    (hN : 2 ≤ N) (lam : ℝ) (hlam : 0 ≤ lam) :
    (((Finset.range N).filter (fun x : ℕ => tx Q N x < -lam)).card : ℝ) ≤
      (N : ℝ) * (2 : ℝ) ^ (-(lam / (3 * B'))) := by
  rcases hlam.eq_or_lt with hzero | _
  · rw [← hzero]
    simp only [zero_div, neg_zero, Real.rpow_zero, mul_one]
    exact_mod_cast (Finset.card_filter_le (Finset.range N) (fun x => tx Q N x < (0 : ℝ))).trans_eq
      (Finset.card_range N)
  let S := (Finset.range N).filter (fun x : ℕ => tx Q N x < -lam)
  change (S.card : ℝ) ≤ _
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  by_cases hk : 0 < S.card
  · have hk₀ : (0 : ℝ) < S.card := by exact_mod_cast hk
    have hlower : (S.card : ℝ) * lam < ∑ x ∈ S, -tx Q N x := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hk)
      intro x hx
      exact lt_neg_of_lt_neg (Finset.mem_filter.mp hx).2
    have hupper := sum_neg_tx_le hper hQ hB hN S (Finset.filter_subset _ _) hk
    have hlog : lam / (3 * B') < Real.logb 2 ((N : ℝ) / S.card) := by
      apply (div_lt_iff₀ (by positivity : 0 < 3 * B')).2
      apply (lt_of_mul_lt_mul_left ?_ hk₀.le)
      calc
        _ < 3 * B' * ((S.card : ℝ) * Real.logb 2 ((N : ℝ) / S.card)) := hlower.trans_le hupper
        _ = _ := by ring
    have hexp : (2 : ℝ) ^ (lam / (3 * B')) < (N : ℝ) / S.card :=
      (Real.lt_logb_iff_rpow_lt (by norm_num) (div_pos hN₀ hk₀)).mp hlog
    have hprod := (lt_div_iff₀ hk₀).mp hexp
    rw [mul_comm] at hprod
    rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv]
    exact ((lt_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).2 hprod).le
  · have hkzero : S.card = 0 := by omega
    rw [hkzero, Nat.cast_zero]
    exact (mul_pos hN₀ (Real.rpow_pos_of_pos (by norm_num) _)).le

private lemma sq_le_sum_layers (y δ : ℝ) (hy : 0 ≤ y) (hδ : 0 < δ) (n : ℕ) :
    (min y ((n : ℝ) * δ)) ^ 2 ≤
      ∑ i ∈ Finset.range n, if (i : ℝ) * δ < y then (2 * (i : ℝ) + 1) * δ ^ 2 else 0 := by
  induction n with
  | zero => simp [min_eq_right hy]
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hnext : (n : ℝ) * δ ≤ ((n : ℝ) + 1) * δ := by linarith
    by_cases hi : (n : ℝ) * δ < y
    · rw [if_pos hi]
      rw [min_eq_right hi.le] at ih
      calc
        _ ≤ (((n : ℝ) + 1) * δ) ^ 2 := by
          apply pow_le_pow_left₀ (le_min hy (by positivity)) (min_le_right _ _) 2
        _ = ((n : ℝ) * δ) ^ 2 + (2 * (n : ℝ) + 1) * δ ^ 2 := by ring
        _ ≤ _ := add_le_add ih le_rfl
    · have hny := le_of_not_gt hi
      rw [if_neg hi, add_zero, min_eq_left (hny.trans hnext)]
      simpa only [min_eq_left hny] using ih

private lemma sum_layer_weights (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1) / (2 : ℝ) ^ i =
      6 - (4 * (n : ℝ) + 6) / (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, pow_succ]
    have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
    ring

lemma sum_sq_le (hper : ∀ u, Q (u + 1) = Q u) (hQ : HTBound Q B') (hB : 0 < B')
    (hN : 2 ≤ N) : ∑ x ∈ Finset.range N, (tx Q N x) ^ 2 ≤ 55 * (N : ℝ) * B' ^ 2 := by
  let y (x : ℕ) := max 0 (-tx Q N x)
  let δ := 3 * B'
  have hy (x : ℕ) : 0 ≤ y x := le_max_left _ _
  have hδ : 0 < δ := by positivity
  obtain ⟨n, hn⟩ := exists_nat_ge ((∑ x ∈ Finset.range N, y x) / δ)
  have hcut (x : ℕ) (hx : x ∈ Finset.range N) : y x ≤ (n : ℝ) * δ :=
    (Finset.single_le_sum (fun j _ => hy j) hx).trans ((div_le_iff₀ hδ).mp hn)
  let weight (i : ℕ) := (2 * (i : ℝ) + 1) * δ ^ 2
  have hcount (i : ℕ) :
      ∑ x ∈ Finset.range N, (if (i : ℝ) * δ < y x then weight i else 0) ≤
        ((N : ℝ) * δ ^ 2) * ((2 * (i : ℝ) + 1) / (2 : ℝ) ^ i) := by
    have hi : 0 ≤ (i : ℝ) * δ := by positivity
    have htest (x : ℕ) : ((i : ℝ) * δ < y x) ↔ tx Q N x < -((i : ℝ) * δ) := by
      simp only [y, lt_max_iff, not_lt.mpr hi, false_or]
      constructor <;> intro h <;> linarith
    have ht := tail hper hQ hB hN ((i : ℝ) * δ) hi
    have hdiv : (i : ℝ) * δ / (3 * B') = i := mul_div_cancel_right₀ _ hδ.ne'
    rw [hdiv, Real.rpow_neg (by norm_num), Real.rpow_natCast] at ht
    simp only [htest, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ ((N : ℝ) * ((2 : ℝ) ^ i)⁻¹) * weight i :=
        mul_le_mul_of_nonneg_right ht (by dsimp [weight]; positivity)
      _ = _ := by dsimp [weight]; ring
  have hlayers : ∑ x ∈ Finset.range N, (y x) ^ 2 ≤ (N : ℝ) * δ ^ 2 * 6 := by
    calc
      _ ≤ ∑ x ∈ Finset.range N,
          ∑ i ∈ Finset.range n, (if (i : ℝ) * δ < y x then weight i else 0) := by
        apply Finset.sum_le_sum
        intro x hx
        simpa only [min_eq_left (hcut x hx), weight] using sq_le_sum_layers (y x) δ (hy x) hδ n
      _ ≤ _ := by
        rw [Finset.sum_comm]
        refine (Finset.sum_le_sum (fun i _ => hcount i)).trans ?_
        rw [← Finset.mul_sum, sum_layer_weights]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
  calc
    _ ≤ ∑ x ∈ Finset.range N, (B' ^ 2 + (y x) ^ 2) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : 0 ≤ tx Q N x
      · have hs := pow_le_pow_left₀ hx (tx_le hQ hN x) 2
        linarith [sq_nonneg (y x)]
      · have heq : y x = -tx Q N x := max_eq_right (by linarith)
        rw [heq, neg_sq]
        linarith [sq_nonneg B']
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc
        _ ≤ (N : ℝ) * B' ^ 2 + (N : ℝ) * δ ^ 2 * 6 := add_le_add le_rfl hlayers
        _ = _ := by dsimp [δ]; ring

end Discrete

section Linear

variable {Q : ℝ → ℝ} {B' D : ℝ} {N : ℕ}

/-- One-sided slope increments with a linear error term. -/
def HTBoundL (Q : ℝ → ℝ) (B' D : ℝ) : Prop :=
  ∀ a t b : ℝ, a < t → t < b → b - a ≤ 1 → t - a ≤ 2 * (b - t) → b - t ≤ 2 * (t - a) →
    sl Q t b - sl Q a t ≤ B' + D * (b - a)

/-- Subtracting `D u²` removes the linear error. -/
lemma htBound_sub_sq (hQ : HTBoundL Q B' D) : HTBound (fun u => Q u - D * u ^ 2) B' := by
  intro a t b h1 h2 h3 h4 h5
  have h := hQ a t b h1 h2 h3 h4 h5
  have e1 : sl (fun u => Q u - D * u ^ 2) t b = sl Q t b - D * (t + b) := by
    unfold sl
    have : b - t ≠ 0 := by linarith
    field_simp
    ring
  have e2 : sl (fun u => Q u - D * u ^ 2) a t = sl Q a t - D * (a + t) := by
    unfold sl
    have : t - a ≠ 0 := by linarith
    field_simp
    ring
  rw [e1, e2]; linarith

/-- **Geometric chain with linear error.** -/
lemma chainL (hQ : HTBoundL Q B' D) (hB : 0 ≤ B') (hD : 0 ≤ D) (M : ℕ) (hM : 1 ≤ M)
    (α s : ℝ) (hs : 0 < s) (hMs : (M : ℝ) * s ≤ 1) :
    sl Q (α + ((M : ℝ) - 1) * s) (α + M * s) - sl Q α (α + s) ≤
      3 * Real.logb 2 M * B' + 2 * D * ((M : ℝ) * s) := by
  have hc := chain (htBound_sub_sq hQ) hB M hM α s hs hMs
  have e1 : sl (fun u => Q u - D * u ^ 2) (α + ((M : ℝ) - 1) * s) (α + M * s)
      = sl Q (α + ((M : ℝ) - 1) * s) (α + M * s) - D * (2 * α + (2 * M - 1) * s) := by
    unfold sl
    rw [show α + (M : ℝ) * s - (α + ((M : ℝ) - 1) * s) = s by ring]
    field_simp
    ring
  have e2 : sl (fun u => Q u - D * u ^ 2) α (α + s) = sl Q α (α + s) - D * (2 * α + s) := by
    unfold sl
    rw [show α + s - α = s by ring]
    field_simp
    ring
  rw [e1, e2] at hc
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  nlinarith [mul_nonneg hD hs.le]

lemma tx_leL (hQ : HTBoundL Q B' D) (hN : 2 ≤ N) (x : ℤ) : tx Q N x ≤ B' + D * (2 / N) := by
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := by linarith
  have hw : 0 < (1 : ℝ) / N := by positivity
  have hlen : (2 : ℝ) / N ≤ 1 := (div_le_iff₀ hN₀).2 (by simpa using hN₂)
  have e : ((x : ℝ) + 1) / N - ((x : ℝ) - 1) / N = 2 / N := by ring
  have e1 : (x : ℝ) / N - ((x : ℝ) - 1) / N = 1 / N := by ring
  have e2 : ((x : ℝ) + 1) / N - (x : ℝ) / N = 1 / N := by ring
  have h := hQ (((x : ℝ) - 1) / N) ((x : ℝ) / N) (((x : ℝ) + 1) / N)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [e] at h
  unfold tx; exact h

/-- Sum the chain bounds with linear error over the gaps of a set of grid points. -/
lemma sum_neg_tx_leL (hper : ∀ u, Q (u + 1) = Q u) (hQ : HTBoundL Q B' D)
    (hB : 0 ≤ B') (hD : 0 ≤ D) (hN : 2 ≤ N) (S : Finset ℕ) (hS : S ⊆ Finset.range N)
    (hk : 0 < S.card) :
    ∑ x ∈ S, -tx Q N x ≤ 3 * B' * ((S.card : ℝ) * Real.logb 2 ((N : ℝ) / S.card)) + 2 * D := by
  let k := S.card
  let e := S.orderEmbOfFin (rfl : S.card = k)
  let a := e ⟨0, hk⟩
  let s (i : ℕ) := if hi : i < k then e ⟨i, hi⟩ else a + N
  have hs₀ : s 0 = a := dif_pos hk
  have hsk : s k = a + N := dif_neg (Nat.lt_irrefl k)
  have hmem (i : Fin k) : e i ∈ S := Finset.orderEmbOfFin_mem _ _ _
  have hgrid (i : Fin k) : e i < N := Finset.mem_range.mp (hS (hmem i))
  have hstep (i : ℕ) (hi : i < k) : s i < s (i + 1) ∧ s (i + 1) ≤ s i + N := by
    dsimp only [s]
    by_cases hj : i + 1 < k
    · rw [dif_pos hi, dif_pos hj]
      exact ⟨e.strictMono (show (⟨i, hi⟩ : Fin k) < ⟨i + 1, hj⟩ from Nat.lt_succ_self i),
        by have := hgrid ⟨i + 1, hj⟩; omega⟩
    · rw [dif_pos hi, dif_neg hj]
      have ha : a ≤ e ⟨i, hi⟩ := e.monotone (Nat.zero_le i)
      have hiN := hgrid ⟨i, hi⟩
      omega
  let M (i : ℕ) := s (i + 1) - s i
  have hgap (i : ℕ) (hi : i < k) : 0 < M i ∧ M i ≤ N ∧ s i + M i = s (i + 1) := by
    have := hstep i hi
    dsimp [M]
    omega
  have hsum : ∑ i ∈ Finset.range k, M i = N := by
    have hcast : ∑ i ∈ Finset.range k, (M i : ℤ) = N := calc
      _ = ∑ i ∈ Finset.range k, ((s (i + 1) : ℤ) - s i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Int.ofNat_sub (Nat.le_of_lt (hstep i (Finset.mem_range.mp hi)).1)
      _ = N := by rw [Finset.sum_range_sub (fun i => (s i : ℤ)), hs₀, hsk, Nat.cast_add]; ring
    exact_mod_cast hcast
  have hindex (f : ℕ → ℝ) : ∑ i ∈ Finset.range k, f (s i) = ∑ x ∈ S, f x := by
    refine Finset.sum_bij (fun i hi => e ⟨i, Finset.mem_range.mp hi⟩) (fun i hi => hmem _) ?_ ?_ ?_
    · intro i hi j hj hij
      exact congrArg Fin.val (e.injective hij)
    · intro x hx
      let j := (S.orderIsoOfFin (rfl : S.card = k)).symm ⟨x, hx⟩
      exact ⟨j, Finset.mem_range.mpr j.isLt,
        congrArg Subtype.val ((S.orderIsoOfFin (rfl : S.card = k)).apply_symm_apply ⟨x, hx⟩)⟩
    · intro i hi
      dsimp only [s]
      rw [dif_pos (Finset.mem_range.mp hi)]
  have hcycle : ∑ i ∈ Finset.range k, (leftSlope Q N (s (i + 1)) - leftSlope Q N (s i + 1)) =
      ∑ x ∈ S, -tx Q N x := by
    have hshift : ∑ i ∈ Finset.range k, (leftSlope Q N (s (i + 1)) - leftSlope Q N (s i)) = 0 := by
      rw [Finset.sum_range_sub (fun i => leftSlope Q N (s i)), hs₀, hsk,
        leftSlope_add_period hper hN, sub_self]
    have hdiff := hindex (fun x => -tx Q N x)
    simp only [tx_nat, neg_sub, Finset.sum_sub_distrib] at hdiff ⊢
    rw [Finset.sum_sub_distrib] at hshift
    linarith
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hchain (i : ℕ) (hi : i ∈ Finset.range k) :
      leftSlope Q N (s (i + 1)) - leftSlope Q N (s i + 1) ≤
        3 * B' * Real.logb 2 (M i) + 2 * D * ((M i : ℝ) / N) := by
    obtain ⟨hm, hmN, heq⟩ := hgap i (Finset.mem_range.mp hi)
    have hmN' : (M i : ℝ) ≤ N := by exact_mod_cast hmN
    have heq' : (s i : ℝ) + M i = s (i + 1) := by exact_mod_cast heq
    have hlen : (M i : ℝ) * (1 / N) ≤ 1 := by
      rw [mul_one_div]
      exact (div_le_iff₀ hN₀).2 (by simpa using hmN')
    have hc := chainL hQ hB hD (M i) hm ((s i : ℝ) / N) (1 / N) (by positivity) hlen
    simp only [mul_one_div, ← add_div, heq', show (s i : ℝ) + (M i - 1) = (s (i + 1) : ℝ) - 1 by
      linarith] at hc
    simp only [leftSlope, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    linarith [hc]
  calc
    _ = ∑ i ∈ Finset.range k, (leftSlope Q N (s (i + 1)) - leftSlope Q N (s i + 1)) := hcycle.symm
    _ ≤ ∑ i ∈ Finset.range k, (3 * B' * Real.logb 2 (M i) + 2 * D * ((M i : ℝ) / N)) :=
        Finset.sum_le_sum hchain
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div]
      have hMs : ∑ i ∈ Finset.range k, (M i : ℝ) = N := by exact_mod_cast hsum
      rw [hMs, div_self hN₀.ne', mul_one]
      have := mul_le_mul_of_nonneg_left
        (sum_logb_le k hk M (fun i hi => (hgap i (Finset.mem_range.mp hi)).1) hsum (by omega))
        (by positivity : (0 : ℝ) ≤ 3 * B')
      linarith

/-- **Tail with linear error.** -/
lemma tailL (hper : ∀ u, Q (u + 1) = Q u) (hQ : HTBoundL Q B' D) (hB : 0 < B') (hD : 0 ≤ D)
    (hN : 2 ≤ N) (lam : ℝ) (hlam : 0 < lam) :
    (((Finset.range N).filter (fun x : ℕ => tx Q N x < -lam)).card : ℝ) ≤
      (N : ℝ) * (2 : ℝ) ^ (-(lam / (6 * B'))) + 4 * D / lam := by
  let S := (Finset.range N).filter (fun x : ℕ => tx Q N x < -lam)
  change (S.card : ℝ) ≤ _
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpos1 : 0 ≤ (N : ℝ) * (2 : ℝ) ^ (-(lam / (6 * B'))) :=
    (mul_pos hN₀ (Real.rpow_pos_of_pos (by norm_num) _)).le
  have hpos2 : 0 ≤ 4 * D / lam := by positivity
  by_cases hk : 0 < S.card
  · have hk₀ : (0 : ℝ) < S.card := by exact_mod_cast hk
    have hlower : (S.card : ℝ) * lam < ∑ x ∈ S, -tx Q N x := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hk)
      intro x hx
      exact lt_neg_of_lt_neg (Finset.mem_filter.mp hx).2
    have hupper := sum_neg_tx_leL hper hQ hB.le hD hN S (Finset.filter_subset _ _) hk
    by_cases hsmall : (S.card : ℝ) * lam ≤ 4 * D
    · have : (S.card : ℝ) ≤ 4 * D / lam := by rw [le_div_iff₀ hlam]; exact hsmall
      linarith
    · push Not at hsmall
      have hlog : lam / (6 * B') < Real.logb 2 ((N : ℝ) / S.card) := by
        rw [div_lt_iff₀ (by positivity : 0 < 6 * B')]
        have h2 : (S.card : ℝ) * lam < 6 * B' * ((S.card : ℝ) * Real.logb 2 ((N : ℝ) / S.card)) := by
          linarith
        have h3 : (S.card : ℝ) * lam < (S.card : ℝ) * (Real.logb 2 ((N : ℝ) / S.card) * (6 * B')) := by
          linarith
        exact lt_of_mul_lt_mul_left h3 hk₀.le
      have hexp : (2 : ℝ) ^ (lam / (6 * B')) < (N : ℝ) / S.card :=
        (Real.lt_logb_iff_rpow_lt (by norm_num) (div_pos hN₀ hk₀)).mp hlog
      have hprod := (lt_div_iff₀ hk₀).mp hexp
      rw [mul_comm] at hprod
      have : (S.card : ℝ) ≤ (N : ℝ) * (2 : ℝ) ^ (-(lam / (6 * B'))) := by
        rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv]
        exact ((lt_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).2 hprod).le
      linarith
  · have hkzero : S.card = 0 := by omega
    rw [hkzero, Nat.cast_zero]
    linarith

/-- Every single drop is at most `3 B' log₂ N + 2D`. -/
lemma neg_tx_le_maxL (hper : ∀ u, Q (u + 1) = Q u) (hQ : HTBoundL Q B' D)
    (hB : 0 ≤ B') (hD : 0 ≤ D) (hN : 2 ≤ N) (x : ℕ) (hx : x < N) :
    -tx Q N x ≤ 3 * B' * Real.logb 2 N + 2 * D := by
  have h := sum_neg_tx_leL hper hQ hB hD hN {x} (by simpa using hx) (by simp)
  simpa using h

lemma logb_sq_le (y : ℝ) (hy : 1 ≤ y) : Real.logb 2 y ^ 2 ≤ 9 * y := by
  have hl := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ y) (by norm_num : (0 : ℝ) < 1 / 2)
  have hsq : y ^ ((1 : ℝ) / 2) = Real.sqrt y := by rw [Real.sqrt_eq_rpow]
  rw [hsq] at hl
  have hl0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have h2 : (2 : ℝ) / 3 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlb : Real.logb 2 y ≤ 3 * Real.sqrt y := by
    unfold Real.logb
    rw [div_le_iff₀ (by linarith)]
    have : Real.sqrt y / (1 / 2) = 2 * Real.sqrt y := by ring
    nlinarith [Real.sqrt_nonneg y]
  have hlb0 : 0 ≤ Real.logb 2 y := Real.logb_nonneg (by norm_num) hy
  have hs2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt (by linarith)
  nlinarith

/-- **Second moment with linear error.** -/
lemma sum_sq_leL (hper : ∀ u, Q (u + 1) = Q u) (hQ : HTBoundL Q B' D) (hB : 0 < B')
    (hD : 0 ≤ D) (hN : 2 ≤ N) :
    ∑ x ∈ Finset.range N, (tx Q N x) ^ 2 ≤ 280 * (N : ℝ) * B' ^ 2 + 700 * D ^ 2 := by
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  set L := Real.logb 2 (N : ℝ) with hL
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) hN1
  have hL2 : L ^ 2 ≤ 9 * N := logb_sq_le N hN1
  let y (x : ℕ) := max 0 (-tx Q N x)
  let δ := 6 * B'
  have hy (x : ℕ) : 0 ≤ y x := le_max_left _ _
  have hδ : 0 < δ := by positivity
  set X := 3 * B' * L + 2 * D with hX
  have hX0 : 0 ≤ X := by positivity
  let n := ⌈X / δ⌉₊
  have hn1 : X / δ ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) < X / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hcut (x : ℕ) (hx : x ∈ Finset.range N) : y x ≤ (n : ℝ) * δ := by
    have hm := neg_tx_le_maxL hper hQ hB.le hD hN x (Finset.mem_range.mp hx)
    have : X ≤ (n : ℝ) * δ := by rwa [div_le_iff₀ hδ] at hn1
    exact max_le (by positivity) (by linarith)
  let weight (i : ℕ) := (2 * (i : ℝ) + 1) * δ ^ 2
  have hcount (i : ℕ) :
      ∑ x ∈ Finset.range N, (if (i : ℝ) * δ < y x then weight i else 0) ≤
        ((N : ℝ) / (2 : ℝ) ^ i + 8 * D / (((i : ℝ) + 1) * δ)) * weight i := by
    have hi : 0 ≤ (i : ℝ) * δ := by positivity
    have htest (x : ℕ) : ((i : ℝ) * δ < y x) ↔ tx Q N x < -((i : ℝ) * δ) := by
      simp only [y, lt_max_iff, not_lt.mpr hi, false_or]
      constructor <;> intro h <;> linarith
    simp only [htest, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by dsimp [weight]; positivity)
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · subst hi0
      simp only [Nat.cast_zero, zero_mul, neg_zero, pow_zero, div_one, zero_add, one_mul]
      have hc0 := Finset.card_filter_le (Finset.range N) (fun x : ℕ => tx Q N x < (0 : ℝ))
      rw [Finset.card_range] at hc0
      have h8 : 0 ≤ 8 * D / δ := by positivity
      have hc0' : (((Finset.range N).filter (fun x : ℕ => tx Q N x < (0 : ℝ))).card : ℝ) ≤ N := by
        exact_mod_cast hc0
      linarith
    · have hip : (0 : ℝ) < i := by exact_mod_cast hipos
      have ht := tailL hper hQ hB hD hN ((i : ℝ) * δ) (by positivity)
      have hdiv : (i : ℝ) * δ / (6 * B') = i := mul_div_cancel_right₀ _ hδ.ne'
      rw [hdiv, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv] at ht
      have h4 : 4 * D / ((i : ℝ) * δ) ≤ 8 * D / (((i : ℝ) + 1) * δ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hipos
        nlinarith [mul_nonneg hD hδ.le, mul_nonneg (mul_nonneg hD hδ.le) hδ.le]
      linarith
  have hlayers : ∑ x ∈ Finset.range N, (y x) ^ 2 ≤ (N : ℝ) * δ ^ 2 * 6 + 16 * D * δ * n := by
    calc
      _ ≤ ∑ x ∈ Finset.range N,
          ∑ i ∈ Finset.range n, (if (i : ℝ) * δ < y x then weight i else 0) := by
        apply Finset.sum_le_sum
        intro x hx
        simpa only [min_eq_left (hcut x hx), weight] using sq_le_sum_layers (y x) δ (hy x) hδ n
      _ ≤ ∑ i ∈ Finset.range n,
          ((N : ℝ) / (2 : ℝ) ^ i + 8 * D / (((i : ℝ) + 1) * δ)) * weight i := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum (fun i _ => hcount i)
      _ ≤ ∑ i ∈ Finset.range n,
          ((N : ℝ) * δ ^ 2 * ((2 * (i : ℝ) + 1) / (2 : ℝ) ^ i) + 16 * D * δ) := by
        apply Finset.sum_le_sum
        intro i _
        have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
        have e1 : (N : ℝ) / (2 : ℝ) ^ i * weight i
            = (N : ℝ) * δ ^ 2 * ((2 * (i : ℝ) + 1) / (2 : ℝ) ^ i) := by
          dsimp [weight]; ring
        have e2 : 8 * D / (((i : ℝ) + 1) * δ) * weight i
            = 8 * D * δ * ((2 * (i : ℝ) + 1) / ((i : ℝ) + 1)) := by
          dsimp [weight]; field_simp
        have e3 : (2 * (i : ℝ) + 1) / ((i : ℝ) + 1) ≤ 2 := by
          rw [div_le_iff₀ hi1]; linarith
        rw [add_mul, e1, e2]
        nlinarith [mul_nonneg (mul_nonneg hD hδ.le) (by norm_num : (0 : ℝ) ≤ 8)]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_layer_weights, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        have : (N : ℝ) * δ ^ 2 * (6 - (4 * (n : ℝ) + 6) / (2 : ℝ) ^ n) ≤ (N : ℝ) * δ ^ 2 * 6 :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
        nlinarith
  have hnδ : (n : ℝ) * δ ≤ X + δ := by
    have := (lt_div_iff₀ hδ).mp (by linarith [hn2] : (n : ℝ) - 1 < X / δ)
    nlinarith
  set c := B' + D * (2 / (N : ℝ)) with hc
  have hpos (x : ℕ) : tx Q N x ≤ c := tx_leL hQ hN x
  have hc0 : 0 ≤ c := by positivity
  have hNc : (N : ℝ) * c ^ 2 ≤ 2 * N * B' ^ 2 + 4 * D ^ 2 := by
    have h1 : (N : ℝ) * (D * (2 / N)) ^ 2 = 4 * D ^ 2 / N := by field_simp; ring
    have h2 : 4 * D ^ 2 / (N : ℝ) ≤ 2 * D ^ 2 := by
      rw [div_le_iff₀ hN₀]
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith [sq_nonneg D]
    have h3 : c ^ 2 ≤ 2 * B' ^ 2 + 2 * (D * (2 / N)) ^ 2 := by
      rw [hc]; nlinarith [sq_nonneg (B' - D * (2 / N))]
    nlinarith [mul_le_mul_of_nonneg_left h3 hN₀.le]
  calc
    _ ≤ ∑ x ∈ Finset.range N, (c ^ 2 + (y x) ^ 2) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : 0 ≤ tx Q N x
      · have hs := pow_le_pow_left₀ hx (hpos x) 2
        linarith [sq_nonneg (y x)]
      · have heq : y x = -tx Q N x := max_eq_right (by linarith)
        rw [heq, neg_sq]
        linarith [sq_nonneg c]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hcross : 16 * D * δ * n ≤ 16 * D * (X + δ) := by
        nlinarith [mul_nonneg hD hδ.le]
      have hBL : 48 * B' * D * L ≤ 9 * (N : ℝ) * B' ^ 2 + 576 * D ^ 2 := by
        nlinarith [sq_nonneg (B' * L - 24 * D),
          mul_nonneg (sq_nonneg B') (by linarith : (0:ℝ) ≤ 9 * N - L ^ 2)]
      have hBD : 96 * B' * D ≤ 48 * (N : ℝ) * B' ^ 2 + 48 * D ^ 2 := by
        nlinarith [sq_nonneg (B' - D), mul_nonneg (sq_nonneg B') (by linarith : (0:ℝ) ≤ N - 1)]
      dsimp only [δ] at hlayers hcross
      rw [hX] at hcross
      nlinarith

end Linear

end Cover
end GreedyDiscrepancy
