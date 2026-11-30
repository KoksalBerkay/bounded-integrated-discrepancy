import GreedyDiscrepancy.EnergySharpLower
import Mathlib.Data.List.Sort
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Universal lower bounds for Bernoulli energy in dyadic windows

The spatial estimate uses the cubed weights of the jumps in a weighted sawtooth sum.
Dyadic half-block differences give the coefficient 1 / 48. Averaging twice at each
scale gives 283 / 13440 with a fixed additive loss.
-/

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open MeasureTheory Finset Filter
open Set (Ioo Icc uIcc)

private noncomputable def jumps (ps : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  (ps.map fun p => if p.1 ≤ t then p.2 else 0).sum

private lemma jumps_measurable (ps : List (ℝ × ℝ)) : Measurable (jumps ps) := by
  induction ps with
  | nil => exact measurable_const
  | cons p ps ih =>
    change Measurable (fun t => (if p.1 ≤ t then p.2 else 0) + jumps ps t)
    exact (measurable_const.piecewise measurableSet_Ici measurable_const).add ih

private lemma abs_jumps_le (ps : List (ℝ × ℝ)) (t : ℝ) :
    |jumps ps t| ≤ (ps.map fun p => |p.2|).sum := by
  induction ps with
  | nil => simp [jumps]
  | cons p ps ih =>
    change |(if p.1 ≤ t then p.2 else 0) + jumps ps t| ≤ |p.2| + _
    exact (abs_add_le _ _).trans (add_le_add (by split <;> simp) ih)

private lemma jumps_sq_ii (ps : List (ℝ × ℝ)) (W d a b : ℝ) :
    IntervalIntegrable (fun t => (d - W * t + jumps ps t) ^ 2) volume a b := by
  rw [intervalIntegrable_iff]
  have hm : Measurable (fun t => (d - W * t + jumps ps t) ^ 2) :=
    ((measurable_const.sub (measurable_const.mul measurable_id)).add (jumps_measurable ps)).pow_const 2
  refine IntegrableOn.of_bound (by simp) hm.aestronglyMeasurable
    ((|d| + |W| * (|a| + |b|) + (ps.map fun p => |p.2|).sum) ^ 2) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc] with t ht
  have ht' : |t| ≤ |a| + |b| := by
    have h := Set.uIoc_subset_uIcc ht
    rw [Set.uIcc] at h
    rw [abs_le]
    exact ⟨(le_min (by linarith [neg_abs_le a, abs_nonneg b])
      (by linarith [neg_abs_le b, abs_nonneg a])).trans h.1,
      h.2.trans (max_le (by linarith [le_abs_self a, abs_nonneg b])
        (by linarith [le_abs_self b, abs_nonneg a]))⟩
  rw [Real.norm_eq_abs, abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _) _ 2
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (by rw [abs_mul]; gcongr)) (abs_jumps_le ps t))

private lemma affine_cube_integral (W d a b : ℝ) :
    3 * W * (∫ t in a..b, (d - W * t) ^ 2) = (d - W * a) ^ 3 - (d - W * b) ^ 3 := by
  rw [← intervalIntegral.integral_const_mul]
  have hd (t : ℝ) (_ : t ∈ uIcc a b) :
      HasDerivAt (fun v : ℝ => -(d - W * v) ^ 3) (3 * W * (d - W * t) ^ 2) t := by
    refine (((hasDerivAt_pow 3 (d - W * t)).comp t
      ((hasDerivAt_const t d).sub ((hasDerivAt_id t).const_mul W))).neg).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun t : ℝ => 3 * W * (d - W * t) ^ 2)).intervalIntegrable _ _)]
  ring

/-- Splitting at the first site preserves both exterior cubic terms. -/
private lemma jumps_sq_lower (ps : List (ℝ × ℝ)) (W d a b : ℝ) (hab : a ≤ b)
    (hpos : ∀ p ∈ ps, 0 ≤ p.2) (hsite : ∀ p ∈ ps, p.1 ∈ Icc a b)
    (hsort : ps.Pairwise fun p r => p.1 ≤ r.1) :
    (d - W * a) ^ 3 - (d + (ps.map Prod.snd).sum - W * b) ^ 3 +
      (ps.map fun p => p.2 ^ 3).sum / 4 ≤
        3 * W * (∫ t in a..b, (d - W * t + jumps ps t) ^ 2) := by
  induction ps generalizing d a with
  | nil =>
    simpa [jumps] using (affine_cube_integral W d a b).ge
  | cons p ps ih =>
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hsort
    have hp := hsite p (by simp)
    have hw := hpos p (by simp)
    have hleft : (∫ t in a..p.1, (d - W * t + jumps (p :: ps) t) ^ 2) =
        ∫ t in a..p.1, (d - W * t) ^ 2 := by
      apply intervalIntegral.integral_congr_Ioo_of_le hp.1
      intro t ht
      have hz : jumps (p :: ps) t = 0 := by
        unfold jumps
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
        have hpr : p.1 ≤ r.1 := by
          rcases List.mem_cons.mp hr with rfl | hr
          · exact le_rfl
          · exact hfirst r hr
        exact if_neg (not_le.mpr (ht.2.trans_le hpr))
      change (d - W * t + jumps (p :: ps) t) ^ 2 = (d - W * t) ^ 2
      rw [hz, add_zero]
    have hright : (∫ t in p.1..b, (d - W * t + jumps (p :: ps) t) ^ 2) =
        ∫ t in p.1..b, (d + p.2 - W * t + jumps ps t) ^ 2 := by
      apply intervalIntegral.integral_congr_Ioo_of_le hp.2
      intro t ht
      change (d - W * t + ((if p.1 ≤ t then p.2 else 0) + jumps ps t)) ^ 2 = _
      rw [if_pos ht.1.le]
      ring
    rw [← intervalIntegral.integral_add_adjacent_intervals (jumps_sq_ii (p :: ps) W d a p.1)
      (jumps_sq_ii (p :: ps) W d p.1 b), hleft, hright, mul_add, affine_cube_integral]
    have hi := ih (d + p.2) p.1 hp.2
      (fun r hr => hpos r (List.mem_cons_of_mem _ hr))
      (fun r hr => ⟨hfirst r hr, (hsite r (List.mem_cons_of_mem _ hr)).2⟩) htail
    simp only [List.map_cons, List.sum_cons]
    have hcube := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 3 by norm_num) hw)
      (sq_nonneg (d - W * p.1 + p.2 / 2))
    linarith only [hi, show p.2 ^ 3 / 4 ≤ (d + p.2 - W * p.1) ^ 3 - (d - W * p.1) ^ 3 by
      nlinarith only [hcube]]

private lemma saw_eq_jump {t z : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    saw (t - z) = z - 1 / 2 - t + (if z ≤ t then 1 else 0) := by
  rcases le_or_gt z t with h | h
  · rw [saw, Int.fract_eq_self.mpr ⟨sub_nonneg.mpr h, by linarith [ht.2, hz.1]⟩, if_pos h]
    ring
  · have hf : Int.fract (t - z) = t - z + 1 := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith [ht.1, hz.2], by linarith, -1, by push_cast; ring⟩
    rw [saw, hf, if_neg (not_le.mpr h)]
    ring

private lemma weighted_saw_sum (ps : List (ℝ × ℝ)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hsite : ∀ p ∈ ps, p.1 ∈ Set.Ico (0 : ℝ) 1) :
    (ps.map fun p => p.2 * saw (t - p.1)).sum =
      (ps.map fun p => p.2 * (p.1 - 1 / 2)).sum - (ps.map Prod.snd).sum * t + jumps ps t := by
  induction ps with
  | nil => simp [jumps]
  | cons p ps ih =>
    have hp := saw_eq_jump ht (hsite p (by simp))
    simp only [List.map_cons, List.sum_cons, ih (fun r hr => hsite r (List.mem_cons_of_mem _ hr)), hp]
    change _ = _ - _ * t + ((if p.1 ≤ t then p.2 else 0) + jumps ps t)
    split <;> ring

/-- For a list of pairs (site, weight), the squared integral of the weighted sawtooth
sum is at least the sum of the cubed weights divided by twelve times their total weight. -/
theorem integral_weighted_saw_sq_lower (ps : List (ℝ × ℝ))
    (hpos : ∀ p ∈ ps, 0 ≤ p.2) (hW : 0 < (ps.map Prod.snd).sum) :
    (ps.map fun p => p.2 ^ 3).sum / (12 * (ps.map Prod.snd).sum) ≤
      ∫ t in (0 : ℝ)..1, (ps.map fun p => p.2 * saw (t - p.1)).sum ^ 2 := by
  classical
  let ns := ps.map fun p => (Int.fract p.1, p.2)
  let cmp := fun p r : ℝ × ℝ => decide (p.1 ≤ r.1)
  let ss := ns.mergeSort cmp
  have hperm : ss.Perm ns := List.mergeSort_perm _ _
  have hnorm (p : ℝ × ℝ) (hp : p ∈ ss) : ∃ r ∈ ps, (Int.fract r.1, r.2) = p :=
    List.mem_map.mp (hperm.mem_iff.mp hp)
  have hsort : ss.Pairwise (fun p r => p.1 ≤ r.1) := by
    refine (List.pairwise_mergeSort (le := cmp) ?_ ?_ ns).imp ?_
    · intro a b c
      simpa only [cmp, decide_eq_true_eq] using
        (le_trans : a.1 ≤ b.1 → b.1 ≤ c.1 → a.1 ≤ c.1)
    · intro a b
      simpa only [cmp, Bool.or_eq_true, decide_eq_true_eq] using le_total a.1 b.1
    · intro a b h
      simpa only [cmp, decide_eq_true_eq] using h
  have hw : (ss.map Prod.snd).sum = (ps.map Prod.snd).sum := by
    rw [(hperm.map Prod.snd).sum_eq]
    simp [ns, List.map_map, Function.comp_def]
  have hc : (ss.map fun p => p.2 ^ 3).sum = (ps.map fun p => p.2 ^ 3).sum := by
    rw [(hperm.map fun p => p.2 ^ 3).sum_eq]
    simp [ns, List.map_map, Function.comp_def]
  have hs (t : ℝ) :
      (ss.map fun p => p.2 * saw (t - p.1)).sum = (ps.map fun p => p.2 * saw (t - p.1)).sum := by
    rw [(hperm.map fun p => p.2 * saw (t - p.1)).sum_eq]
    simp only [ns, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro p _
    rw [show t - p.1 = (t - Int.fract p.1) + ((-⌊p.1⌋ : ℤ) : ℝ) by
      simp only [Int.fract, Int.cast_neg]; ring, saw_add_int]
  let W := (ss.map Prod.snd).sum
  let d := (ss.map fun p => p.2 * (p.1 - 1 / 2)).sum
  have hsite (p : ℝ × ℝ) (hp : p ∈ ss) : p.1 ∈ Set.Ico (0 : ℝ) 1 := by
    obtain ⟨r, _, rfl⟩ := hnorm p hp
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hi := jumps_sq_lower ss W d 0 1 zero_le_one
    (fun p hp => by obtain ⟨r, hr, rfl⟩ := hnorm p hp; exact hpos r hr)
    (fun p hp => ⟨(hsite p hp).1, (hsite p hp).2.le⟩) hsort
  change (d - W * 0) ^ 3 - (d + W - W * 1) ^ 3 + _ ≤ _ at hi
  rw [mul_zero, sub_zero, mul_one, add_sub_cancel_right, sub_self, zero_add, hc] at hi
  have he : (∫ t in (0 : ℝ)..1, (d - W * t + jumps ss t) ^ 2) =
      ∫ t in (0 : ℝ)..1, (ps.map fun p => p.2 * saw (t - p.1)).sum ^ 2 := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    change (d - W * t + jumps ss t) ^ 2 = (ps.map fun p => p.2 * saw (t - p.1)).sum ^ 2
    rw [← hs t, weighted_saw_sum ss ht hsite]
  rw [he] at hi
  change W = _ at hw
  rw [hw] at hi
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hi]

/-! ## Dyadic half-block differences -/

private noncomputable def blockSum (x : ℕ → ℝ) (q M : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range M, Kp (pref x (q + k)) t

private lemma blockSum_add (x : ℕ → ℝ) (q M N : ℕ) (t : ℝ) :
    blockSum x q (M + N) t = blockSum x q M t + blockSum x (q + M) N t := by
  simp only [blockSum, sum_range_add, add_assoc]

private lemma blockSum_sq_ii (x : ℕ → ℝ) (q M : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t => blockSum x q M t ^ 2) volume a b := by
  have hm : Measurable (blockSum x q M) := Finset.measurable_sum _ fun _ _ => Kp_meas _
  refine ii_of_bound (hm.pow_const 2) (((M : ℝ) * ((q : ℝ) + M) / 2) ^ 2) (fun t => ?_) a b
  rw [abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _) _ 2
  unfold blockSum
  calc
    _ ≤ ∑ k ∈ range M, |Kp (pref x (q + k)) t| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range M, ((q : ℝ) + M) / 2 := by
      apply sum_le_sum
      intro k hk
      have hk' : (k : ℝ) ≤ M := by exact_mod_cast (mem_range.mp hk).le
      have h := abs_Kp_le (pref x (q + k)) t
      rw [show (pref x (q + k)).length = q + k by simp [pref], Nat.cast_add] at h
      linarith
    _ = _ := by simp [mul_div_assoc]

private lemma blockDifference_sq_ii (x : ℕ → ℝ) (q M : ℕ) :
    IntervalIntegrable (fun t => (blockSum x (q + M) M t - blockSum x q M t) ^ 2) volume 0 1 := by
  have h := (((blockSum_sq_ii x q M 0 1).add (blockSum_sq_ii x (q + M) M 0 1)).const_mul 2).sub
    (blockSum_sq_ii x q (M + M) 0 1)
  convert h using 1
  funext t
  rw [blockSum_add]
  ring

private lemma Kp_pref_succ (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    Kp (pref x (n + 1)) t = Kp (pref x n) t + saw (t - x n) := by
  simp [pref, List.range_succ, Kp_eq_saw]

private lemma sum_rising_diff (f : ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ range M, ((k : ℝ) + 1) * (f (k + 1) - f k) =
      (M : ℝ) * f M - ∑ k ∈ range M, f k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, sum_range_succ, Nat.cast_succ]
    ring

private lemma sum_falling_diff (f : ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ range M, ((M : ℝ) - ((k : ℝ) + 1)) * (f (k + 1) - f k) =
      (∑ k ∈ range M, f k) - (M : ℝ) * f 0 := by
  simp_rw [sub_mul]
  rw [sum_sub_distrib, ← mul_sum, sum_range_sub, sum_rising_diff]
  ring

private lemma sum_list_range (M : ℕ) (f : ℕ → ℝ) :
    ((List.range M).map f).sum = ∑ k ∈ range M, f k := by
  induction M with
  | zero => simp
  | succ M ih => simp [List.range_succ, ih, sum_range_succ]

private noncomputable def blockSites (x : ℕ → ℝ) (q M : ℕ) : List (ℝ × ℝ) :=
  ((List.range M).map fun k => (x (q + k), (k : ℝ) + 1)) ++
    ((List.range M).map fun k => (x (q + M + k), (M : ℝ) - ((k : ℝ) + 1)))

private lemma blockSites_sum (x : ℕ → ℝ) (q M : ℕ) (f : ℝ × ℝ → ℝ) :
    ((blockSites x q M).map f).sum =
      (∑ k ∈ range M, f (x (q + k), (k : ℝ) + 1)) +
      ∑ k ∈ range M, f (x (q + M + k), (M : ℝ) - ((k : ℝ) + 1)) := by
  simp [blockSites, List.map_map, Function.comp_def, sum_list_range]

private lemma blockSites_nonneg (x : ℕ → ℝ) (q M : ℕ) :
    ∀ p ∈ blockSites x q M, 0 ≤ p.2 := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
    positivity
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    have hm : ((k + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast (List.mem_range.mp hk)
    push_cast at hm
    exact sub_nonneg.mpr hm

private lemma blockSites_difference (x : ℕ → ℝ) (q M : ℕ) (t : ℝ) :
    ((blockSites x q M).map fun p => p.2 * saw (t - p.1)).sum =
      blockSum x (q + M) M t - blockSum x q M t := by
  let A (k : ℕ) := Kp (pref x (q + k)) t
  let B (k : ℕ) := Kp (pref x (q + M + k)) t
  have hA (k : ℕ) : A (k + 1) - A k = saw (t - x (q + k)) := by
    dsimp only [A]
    rw [← add_assoc, Kp_pref_succ, add_sub_cancel_left]
  have hB (k : ℕ) : B (k + 1) - B k = saw (t - x (q + M + k)) := by
    dsimp only [B]
    rw [← add_assoc, Kp_pref_succ, add_sub_cancel_left]
  rw [blockSites_sum]
  dsimp only
  simp_rw [← hA, ← hB]
  rw [sum_rising_diff, sum_falling_diff]
  change (M : ℝ) * A M - blockSum x q M t +
    (blockSum x (q + M) M t - (M : ℝ) * A M) = _
  ring

private lemma sum_falling (f : ℝ → ℝ) (M : ℕ) :
    ∑ k ∈ range M, f ((M : ℝ) - ((k : ℝ) + 1)) = ∑ k ∈ range M, f (k : ℝ) := by
  calc
    _ = ∑ k ∈ range M, f (((M - 1 - k : ℕ) : ℝ)) := by
      apply sum_congr rfl
      intro k hk
      congr 1
      have h : M - 1 - k + (k + 1) = M := by have := mem_range.mp hk; omega
      have hr := congrArg (fun n : ℕ => (n : ℝ)) h
      push_cast only [Nat.cast_add, Nat.cast_one] at hr
      linarith
    _ = _ := sum_range_reflect (fun k : ℕ => f (k : ℝ)) M

private lemma sum_rising_add_falling (f : ℝ → ℝ) (M : ℕ) (hzero : f 0 = 0) :
    (∑ k ∈ range M, f ((k : ℝ) + 1)) + (∑ k ∈ range M, f ((M : ℝ) - ((k : ℝ) + 1))) =
      2 * (∑ k ∈ range M, f (k : ℝ)) + f M := by
  rw [sum_falling]
  have h := sum_range_sub (fun k : ℕ => f (k : ℝ)) M
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, hzero, sub_zero, sum_sub_distrib] at h
  linarith

private lemma sum_cast_range (M : ℕ) :
    ∑ k ∈ range M, (k : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

private lemma sum_cube_range (M : ℕ) :
    ∑ k ∈ range M, (k : ℝ) ^ 3 = ((M : ℝ) * ((M : ℝ) - 1) / 2) ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

private lemma blockDifference_sq_lower (x : ℕ → ℝ) (q M : ℕ) (hM : 0 < M) :
    ((M : ℝ) ^ 2 + 1) / 24 ≤
      ∫ t in (0 : ℝ)..1, (blockSum x (q + M) M t - blockSum x q M t) ^ 2 := by
  have hw : ((blockSites x q M).map Prod.snd).sum = (M : ℝ) ^ 2 := by
    rw [blockSites_sum]
    change (∑ k ∈ range M, (fun z : ℝ => z) ((k : ℝ) + 1)) +
      (∑ k ∈ range M, (fun z : ℝ => z) ((M : ℝ) - ((k : ℝ) + 1))) = _
    rw [sum_rising_add_falling (fun z : ℝ => z) M rfl]
    rw [sum_cast_range]
    ring
  have hc : ((blockSites x q M).map fun p => p.2 ^ 3).sum = (M : ℝ) ^ 2 * ((M : ℝ) ^ 2 + 1) / 2 := by
    rw [blockSites_sum]
    change (∑ k ∈ range M, (fun z : ℝ => z ^ 3) ((k : ℝ) + 1)) +
      (∑ k ∈ range M, (fun z : ℝ => z ^ 3) ((M : ℝ) - ((k : ℝ) + 1))) = _
    rw [sum_rising_add_falling (fun z : ℝ => z ^ 3) M (by norm_num)]
    rw [sum_cube_range]
    ring
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hi := integral_weighted_saw_sq_lower (blockSites x q M) (blockSites_nonneg x q M)
    (by rw [hw]; positivity)
  simp_rw [hw, hc, blockSites_difference] at hi
  convert hi using 1
  field_simp
  ring

private noncomputable def windowEnergy (x : ℕ → ℝ) (q M : ℕ) : ℝ :=
  ∑ k ∈ range M, energy (pref x (q + k))

private lemma windowEnergy_add (x : ℕ → ℝ) (q M N : ℕ) :
    windowEnergy x q (M + N) = windowEnergy x q M + windowEnergy x (q + M) N := by
  simp only [windowEnergy, sum_range_add, add_assoc]

private noncomputable def blockPotential (x : ℕ → ℝ) (q M : ℕ) : ℝ :=
  2 / (M : ℝ) ^ 2 * (∫ t in (0 : ℝ)..1, blockSum x q M t ^ 2)

private lemma blockPotential_nonneg (x : ℕ → ℝ) (q M : ℕ) : 0 ≤ blockPotential x q M :=
  mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _)

private lemma blockPotential_variance (x : ℕ → ℝ) (q M : ℕ) (hM : 0 < M) :
    blockPotential x q (M + M) + (1 + 1 / (M : ℝ) ^ 2) / 48 ≤
      (blockPotential x q M + blockPotential x (q + M) M) / 2 := by
  have hpar :
      (∫ t in (0 : ℝ)..1, blockSum x q (M + M) t ^ 2) +
        (∫ t in (0 : ℝ)..1, (blockSum x (q + M) M t - blockSum x q M t) ^ 2) =
        2 * ((∫ t in (0 : ℝ)..1, blockSum x q M t ^ 2) +
          (∫ t in (0 : ℝ)..1, blockSum x (q + M) M t ^ 2)) := by
    rw [← intervalIntegral.integral_add (blockSum_sq_ii x q (M + M) 0 1)
      (blockDifference_sq_ii x q M),
      ← intervalIntegral.integral_add (blockSum_sq_ii x q M 0 1) (blockSum_sq_ii x (q + M) M 0 1),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [blockSum_add]
    ring
  have heq :
      (blockPotential x q M + blockPotential x (q + M) M) / 2 =
        blockPotential x q (M + M) + (∫ t in (0 : ℝ)..1,
          (blockSum x (q + M) M t - blockSum x q M t) ^ 2) / (2 * (M : ℝ) ^ 2) := by
    have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    simp only [blockPotential, Nat.cast_add]
    field_simp
    linarith only [hpar]
  rw [heq, add_le_add_iff_left, le_div_iff₀ (by positivity)]
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  calc
    _ = ((M : ℝ) ^ 2 + 1) / 24 := by field_simp; ring
    _ ≤ _ := blockDifference_sq_lower x q M hM

private noncomputable def dyadicCorrection (L : ℕ) : ℝ :=
  (L : ℝ) / 48 + (1 - 1 / ((2 : ℝ) ^ L) ^ 2) / 36

private lemma dyadicCorrection_succ (L : ℕ) :
    dyadicCorrection (L + 1) = dyadicCorrection L + (1 + 1 / ((2 : ℝ) ^ L) ^ 2) / 48 := by
  simp only [dyadicCorrection, Nat.cast_add, Nat.cast_one, pow_succ (2 : ℝ) L]
  ring

private lemma windowEnergy_dyadic_aux (x : ℕ → ℝ) (L q : ℕ) :
    blockPotential x q (2 ^ L) + dyadicCorrection L ≤ windowEnergy x q (2 ^ L) / (2 : ℝ) ^ L := by
  induction L generalizing q with
  | zero => simp [blockPotential, dyadicCorrection, windowEnergy, blockSum, b2_energy_eq]
  | succ L ih =>
    let M : ℕ := 2 ^ L
    have hM : 0 < M := by dsimp [M]; positivity
    have hpow : (2 : ℕ) ^ (L + 1) = M + M := by simp [M, pow_succ, mul_two]
    have hcast : (M : ℝ) = (2 : ℝ) ^ L := by simp [M]
    have hp : (2 : ℝ) ^ (L + 1) = 2 * (M : ℝ) := by rw [hcast, pow_succ, mul_comm]
    rw [hpow, hp, dyadicCorrection_succ, ← hcast, windowEnergy_add]
    have ha := ih q
    have hb := ih (q + M)
    change blockPotential x q M + dyadicCorrection L ≤ windowEnergy x q M / (2 : ℝ) ^ L at ha
    change blockPotential x (q + M) M + dyadicCorrection L ≤
      windowEnergy x (q + M) M / (2 : ℝ) ^ L at hb
    rw [← hcast] at ha hb
    have hmean : (windowEnergy x q M + windowEnergy x (q + M) M) / (2 * (M : ℝ)) =
        (windowEnergy x q M / (M : ℝ) + windowEnergy x (q + M) M / (M : ℝ)) / 2 := by ring
    rw [hmean]
    linarith only [ha, hb, blockPotential_variance x q M hM]

/-- The dyadic window lower bound with the full finite-window correction. -/
theorem b2_energy_window_lower48_with_correction (x : ℕ → ℝ) (q L : ℕ) :
    (L : ℝ) / 48 + (1 - 1 / ((2 : ℝ) ^ L) ^ 2) / 36 ≤
      (∑ k ∈ range (2 ^ L), energy (pref x (q + k))) / (2 : ℝ) ^ L := by
  exact (le_add_of_nonneg_left (blockPotential_nonneg x q (2 ^ L))).trans
    (windowEnergy_dyadic_aux x L q)

/-- Every dyadic window of prefix lengths has mean Bernoulli energy at least L / 48. -/
theorem b2_energy_window_lower48 (x : ℕ → ℝ) (q L : ℕ) :
    (L : ℝ) / 48 ≤ (∑ k ∈ range (2 ^ L), energy (pref x (q + k))) / (2 : ℝ) ^ L := by
  refine (le_add_of_nonneg_right ?_).trans (b2_energy_window_lower48_with_correction x q L)
  have h : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
  have hsq : (1 : ℝ) ≤ ((2 : ℝ) ^ L) ^ 2 := one_le_pow₀ h
  exact div_nonneg (sub_nonneg.mpr (div_le_one (by positivity) |>.mpr hsq)) (by norm_num)

private lemma exists_shell_energy_ge (x : ℕ → ℝ) (L : ℕ) (v : ℝ)
    (hv : v ≤ (∑ k ∈ range (2 ^ L), energy (pref x (2 ^ L + 1 + k))) / (2 : ℝ) ^ L) :
    ∃ k < 2 ^ L, v ≤ energy (pref x (2 ^ L + 1 + k)) := by
  by_contra h
  push Not at h
  have hn : 0 < (2 : ℕ) ^ L := by positivity
  have hlt := sum_lt_sum_of_nonempty (s := range (2 ^ L)) ⟨0, mem_range.mpr hn⟩
    (fun k hk => h k (mem_range.mp hk))
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hlt
  exact (not_lt_of_ge ((le_div_iff₀ (by positivity)).mp hv)) (by simpa [mul_comm] using hlt)

private lemma energy_pref_nonneg (x : ℕ → ℝ) (n : ℕ) : 0 ≤ energy (pref x n) := by
  rw [b2_energy_eq]
  exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _)

private lemma energy_limsup_of_window_lower (x : ℕ → ℝ) (a b : ℝ)
    (hwindow : ∀ q L : ℕ, a * L - b ≤
      (∑ k ∈ range (2 ^ L), energy (pref x (q + k))) / (2 : ℝ) ^ L) :
    (a : EReal) ≤
      Filter.limsup (fun n : ℕ => ((energy (pref x n) / Real.logb 2 (n : ℝ) : ℝ) : EReal)) atTop := by
  by_contra! h
  obtain ⟨c, hclim, hc⟩ := EReal.lt_iff_exists_real_btwn.mp h
  have hc' := EReal.coe_lt_coe_iff.mp hc
  refine (not_le_of_gt hclim) (le_limsup_of_frequently_le' ?_)
  rw [frequently_atTop]
  intro q
  obtain ⟨N, hN⟩ := exists_nat_gt ((c + b) / (a - c))
  let L := max q N
  have hqL : q ≤ L := le_max_left _ _
  have hNL : N ≤ L := le_max_right _ _
  have hq : q ≤ 2 ^ L := hqL.trans (Nat.lt_two_pow_self (n := L)).le
  have hL : (c + b) / (a - c) < (L : ℝ) := hN.trans_le (by exact_mod_cast hNL)
  have hmul := (div_lt_iff₀ (sub_pos.mpr hc')).mp hL
  obtain ⟨k, hk, hE⟩ := exists_shell_energy_ge x L (a * L - b) (hwindow (2 ^ L + 1) L)
  let n := 2 ^ L + 1 + k
  have h2L : 0 < (2 : ℕ) ^ L := by positivity
  have hn : 1 < n := by dsimp [n]; omega
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have htop : n ≤ 2 ^ (L + 1) := by dsimp [n]; rw [pow_succ]; omega
  have htop' : (n : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast htop
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hlog : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos hbase hn'
  have hlogle : Real.logb 2 (n : ℝ) ≤ (L : ℝ) + 1 := by
    have hh := Real.logb_le_logb_of_le hbase (by linarith : 0 < (n : ℝ)) htop'
    simpa [Real.logb_pow, Real.logb_self_eq_one hbase] using hh
  refine ⟨n, by dsimp [n]; omega, EReal.coe_le_coe_iff.mpr ?_⟩
  calc
    c ≤ energy (pref x n) / ((L : ℝ) + 1) := by
      apply (le_div_iff₀ (by positivity)).mpr
      change a * L - b ≤ energy (pref x n) at hE
      nlinarith only [hmul, hE]
    _ ≤ _ := div_le_div_of_nonneg_left (energy_pref_nonneg x n) hlog hlogle

/-- The limit superior of the energy divided by the base-two logarithm is at least 1 / 48. -/
theorem b2_energy_limsup_lower48 (x : ℕ → ℝ) :
    ((1 / 48 : ℝ) : EReal) ≤
      Filter.limsup (fun n : ℕ => ((energy (pref x n) / Real.logb 2 (n : ℝ) : ℝ) : EReal)) atTop := by
  refine energy_limsup_of_window_lower x (1 / 48) 0 ?_
  intro q L
  simpa only [sub_zero, div_mul_eq_mul_div, one_mul] using b2_energy_window_lower48 x q L

/-! ## A second time average -/

private noncomputable def timeSum (f : ℕ → ℝ) (M q : ℕ) : ℝ :=
  ∑ k ∈ range M, f (q + k)

private noncomputable def doubleMean (f : ℕ → ℝ) (M q : ℕ) : ℝ :=
  timeSum (timeSum f M) M q / (M : ℝ) ^ 2

private noncomputable def riseWeight (t : ℝ) : ℝ := t * (t + 1) / 2

private noncomputable def midWeight (m t : ℝ) : ℝ := riseWeight m + m * t - t * (t + 1)

private noncomputable def fallWeight (m t : ℝ) : ℝ := (m - t) * (m - t - 1) / 2

private lemma sum_weighted_diff (f : ℕ → ℝ) (g : ℝ → ℝ) (M : ℕ) :
    ∑ k ∈ range M, g ((k : ℝ) + 1) * (f (k + 1) - f k) =
      g M * f M - g 0 * f 0 - ∑ k ∈ range M, (g ((k : ℝ) + 1) - g k) * f k := by
  have h := sum_range_sub (fun k : ℕ => g k * f k) M
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at h
  calc
    _ = (∑ k ∈ range M, (g ((k : ℝ) + 1) * f (k + 1) - g k * f k)) -
        ∑ k ∈ range M, (g ((k : ℝ) + 1) - g k) * f k := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [h]

private lemma timeSum_shift (f : ℕ → ℝ) (q M : ℕ) :
    timeSum f M (q + M) - timeSum f M q =
      (∑ k ∈ range M, ((k : ℝ) + 1) * (f (q + k + 1) - f (q + k))) +
      ∑ k ∈ range M, ((M : ℝ) - ((k : ℝ) + 1)) *
        (f (q + M + k + 1) - f (q + M + k)) := by
  rw [show (∑ k ∈ range M, ((k : ℝ) + 1) * (f (q + k + 1) - f (q + k))) =
    _ from sum_rising_diff (fun k => f (q + k)) M,
    show (∑ k ∈ range M, ((M : ℝ) - ((k : ℝ) + 1)) *
      (f (q + M + k + 1) - f (q + M + k))) =
    _ from sum_falling_diff (fun k => f (q + M + k)) M]
  unfold timeSum
  simp only [add_zero]
  ring

private lemma timeSum_succ (f : ℕ → ℝ) (q M : ℕ) :
    timeSum f M (q + 1) - timeSum f M q = f (q + M) - f q := by
  simpa only [timeSum, ← sum_sub_distrib, Nat.add_right_comm q 1, ← Nat.add_assoc, add_zero] using
    sum_range_sub (fun k => f (q + k)) M

private lemma doubleSum_shift (f : ℕ → ℝ) (q M : ℕ) :
    timeSum (timeSum f M) M (q + M) - timeSum (timeSum f M) M q =
      (∑ k ∈ range M, riseWeight ((k : ℝ) + 1) * (f (q + k + 1) - f (q + k))) +
      (∑ k ∈ range M, midWeight M ((k : ℝ) + 1) * (f (q + M + k + 1) - f (q + M + k))) +
      ∑ k ∈ range M, fallWeight M ((k : ℝ) + 1) *
        (f (q + 2 * M + k + 1) - f (q + 2 * M + k)) := by
  rw [timeSum_shift (timeSum f M)]
  simp_rw [timeSum_succ]
  have h₀ := sum_weighted_diff (fun k => f (q + k)) riseWeight M
  have h₁ := sum_weighted_diff (fun k => f (q + M + k)) (midWeight M) M
  have h₂ := sum_weighted_diff (fun k => f (q + 2 * M + k)) (fallWeight M) M
  have hr (t : ℝ) : riseWeight (t + 1) - riseWeight t = t + 1 := by unfold riseWeight; ring
  have hm (t : ℝ) : midWeight M (t + 1) - midWeight M t = M - 2 * (t + 1) := by
    unfold midWeight
    ring
  have hf (t : ℝ) : fallWeight M (t + 1) - fallWeight M t = (t + 1) - M := by
    unfold fallWeight
    ring
  have hent₀ : riseWeight 0 = 0 := by norm_num [riseWeight]
  have hent₁ : midWeight M 0 = riseWeight M := by simp [midWeight]
  have hent₂ : fallWeight M 0 = midWeight M M := by unfold fallWeight midWeight riseWeight; ring
  have hent₃ : fallWeight M M = 0 := by simp [fallWeight]
  simp only [hr, hm, hf, hent₀, hent₃, ← hent₁, ← hent₂, add_zero, zero_mul, sub_zero] at h₀ h₁ h₂
  simp only [← Nat.add_assoc] at h₀ h₁ h₂
  rw [h₀, h₁, h₂, show q + M + M = q + 2 * M by omega]
  simp_rw [show ∀ k : ℕ, q + k + M = q + M + k by omega,
    show ∀ k : ℕ, q + M + k + M = q + 2 * M + k by omega]
  simp_rw [mul_sub, sub_mul, mul_assoc]
  simp only [sum_sub_distrib, ← mul_sum]
  ring

-- The wide difference is the sum of two successive differences of shift M.
private noncomputable def spanSites (x : ℕ → ℝ) (q M : ℕ) (wide : Bool) : List (ℝ × ℝ) :=
  (List.range M).flatMap fun (k : ℕ) =>
    let t := (k : ℝ) + 1
    [(x (q + k), riseWeight t),
      (x (q + M + k), midWeight M t + if wide then riseWeight t else 0),
      (x (q + 2 * M + k), fallWeight M t + if wide then midWeight M t else 0),
      (x (q + 3 * M + k), if wide then fallWeight M t else 0)]

private lemma spanSites_sum (x : ℕ → ℝ) (q M : ℕ) (wide : Bool) (f : ℝ × ℝ → ℝ) :
    ((spanSites x q M wide).map f).sum =
      ∑ k ∈ range M,
        let t := (k : ℝ) + 1
        f (x (q + k), riseWeight t) +
          f (x (q + M + k), midWeight M t + if wide then riseWeight t else 0) +
          f (x (q + 2 * M + k), fallWeight M t + if wide then midWeight M t else 0) +
          f (x (q + 3 * M + k), if wide then fallWeight M t else 0) := by
  unfold spanSites
  rw [← sum_list_range]
  induction List.range M with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, ih]
    ring

private lemma spanSites_nonneg (x : ℕ → ℝ) (q M : ℕ) (wide : Bool) :
    ∀ p ∈ spanSites x q M wide, 0 ≤ p.2 := by
  intro p hp
  obtain ⟨k, hk, hp⟩ := List.mem_flatMap.mp hp
  have hk' := List.mem_range.mp hk
  have ht : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have hm : (k : ℝ) + 1 ≤ M := by exact_mod_cast (show k + 1 ≤ M by omega)
  have hr : 0 ≤ riseWeight ((k : ℝ) + 1) := by unfold riseWeight; positivity
  have hmid : 0 ≤ midWeight M ((k : ℝ) + 1) := by
    unfold midWeight riseWeight
    have h := mul_nonneg ht (sub_nonneg.mpr hm)
    have hM : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    nlinarith only [h, hm, mul_nonneg (sub_nonneg.mpr hM) (by positivity : 0 ≤ (M : ℝ))]
  have hf : 0 ≤ fallWeight M ((k : ℝ) + 1) := by
    rcases eq_or_lt_of_le (show k + 1 ≤ M by omega) with h | h
    · have he : (k : ℝ) + 1 = M := by exact_mod_cast h
      simp [he, fallWeight]
    · have he : (k : ℝ) + 1 + 1 ≤ M := by exact_mod_cast (show k + 1 + 1 ≤ M by omega)
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hm) (by linarith)) (by norm_num)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> cases wide <;>
    simp [hr, hmid, hf, add_nonneg]

private lemma spanSites_linear (x : ℕ → ℝ) (q M : ℕ) (wide : Bool) :
    ((spanSites x q M wide).map Prod.snd).sum = (if wide then 2 else 1) * (M : ℝ) ^ 3 := by
  rw [spanSites_sum]
  cases wide
  · simp only [Bool.false_eq_true, if_false, add_zero]
    calc
      _ = ∑ _k ∈ range M, (M : ℝ) ^ 2 := by
        apply sum_congr rfl
        intro k _
        simp only [riseWeight, midWeight, fallWeight]
        ring
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul, one_mul]; ring
  · simp only [if_true]
    calc
      _ = ∑ _k ∈ range M, 2 * (M : ℝ) ^ 2 := by
        apply sum_congr rfl
        intro k _
        simp only [riseWeight, midWeight, fallWeight]
        ring
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

-- Finite differences over a unit cell give its midpoint's even powers.
private noncomputable def evenPowerPrimitive (a b c d z : ℝ) : ℝ :=
  a * z + b * (z ^ 3 / 3 - z / 12) + c * (z ^ 5 / 5 - z ^ 3 / 6 + 7 * z / 240) +
    d * (z ^ 7 / 7 - z ^ 5 / 4 + 7 * z ^ 3 / 48 - 31 * z / 1344)

private lemma sum_midpoint_polynomial (M : ℕ) (a b c d : ℝ) :
    (∑ k ∈ range M, let y := ((k : ℝ) + 1) - ((M : ℝ) - 1) / 2
      a + b * y ^ 2 + c * y ^ 4 + d * y ^ 6) =
        evenPowerPrimitive a b c d (1 + (M : ℝ) / 2) -
          evenPowerPrimitive a b c d (1 - (M : ℝ) / 2) := by
  let F (k : ℕ) := evenPowerPrimitive a b c d ((k : ℝ) + 1 - (M : ℝ) / 2)
  calc
    _ = ∑ k ∈ range M, (F (k + 1) - F k) := by
      apply sum_congr rfl
      intro k _
      simp only [F, evenPowerPrimitive, Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := by
      rw [sum_range_sub]
      simp only [F, Nat.cast_zero, zero_add]
      congr 1
      congr 1
      ring

private lemma spanSites_cubic (x : ℕ → ℝ) (q M : ℕ) (wide : Bool) :
    ((spanSites x q M wide).map fun p => p.2 ^ 3).sum =
      if wide then 13 / 10 * (M : ℝ) ^ 7 + (M : ℝ) ^ 5 / 2 + (M : ℝ) ^ 3 / 5
      else 12 / 35 * (M : ℝ) ^ 7 + 3 / 10 * (M : ℝ) ^ 5 +
        3 / 10 * (M : ℝ) ^ 3 + 2 / 35 * (M : ℝ) := by
  rw [spanSites_sum]
  let m : ℝ := M
  cases wide
  · simp only [Bool.false_eq_true, if_false, add_zero]
    let a := (109 * m ^ 6 + 105 * m ^ 4 + 39 * m ^ 2 + 3) / 256
    let b := -(93 * m ^ 4 + 90 * m ^ 2 + 9) / 64
    let c := (51 * m ^ 2 + 9) / 16
    let d : ℝ := -3 / 4
    calc
      _ = ∑ k ∈ range M, let y := ((k : ℝ) + 1) - (m - 1) / 2
          a + b * y ^ 2 + c * y ^ 4 + d * y ^ 6 := by
        apply sum_congr rfl
        intro k _
        simp only [a, b, c, d, m, riseWeight, midWeight, fallWeight]
        ring
      _ = _ := by
        rw [sum_midpoint_polynomial]
        simp only [evenPowerPrimitive, a, b, c, d, m]
        ring
  · simp only [if_true]
    let a := (43 * m ^ 6 + 18 * m ^ 4 + 3 * m ^ 2) / 32
    let b := -3 * (m ^ 4 + m ^ 2) / 4
    let c := 3 * m ^ 2 / 2
    let d : ℝ := 0
    calc
      _ = ∑ k ∈ range M, let y := ((k : ℝ) + 1) - (m - 1) / 2
          a + b * y ^ 2 + c * y ^ 4 + d * y ^ 6 := by
        apply sum_congr rfl
        intro k _
        simp only [a, b, c, d, m, riseWeight, midWeight, fallWeight]
        ring
      _ = _ := by
        rw [sum_midpoint_polynomial]
        simp only [evenPowerPrimitive, a, b, c, d, m]
        ring

private lemma spanSites_difference (x : ℕ → ℝ) (q M : ℕ) (wide : Bool) (t : ℝ) :
    ((spanSites x q M wide).map fun p => p.2 * saw (t - p.1)).sum =
      timeSum (timeSum (fun n => Kp (pref x n) t) M) M (q + (if wide then 2 else 1) * M) -
        timeSum (timeSum (fun n => Kp (pref x n) t) M) M q := by
  let f (n : ℕ) := Kp (pref x n) t
  have hstep (n : ℕ) : f (n + 1) - f n = saw (t - x n) := by
    simp only [f, Kp_pref_succ, add_sub_cancel_left]
  have hshift (s : ℕ) := doubleSum_shift f s M
  simp only [hstep] at hshift
  rw [spanSites_sum]
  cases wide
  · simp only [Bool.false_eq_true, if_false, one_mul, add_zero, zero_mul]
    rw [hshift q]
    simp only [sum_add_distrib]
  · simp only [if_true]
    have hadd : timeSum (timeSum f M) M (q + 2 * M) - timeSum (timeSum f M) M q =
        (timeSum (timeSum f M) M ((q + M) + M) - timeSum (timeSum f M) M (q + M)) +
        (timeSum (timeSum f M) M (q + M) - timeSum (timeSum f M) M q) := by
      rw [show q + M + M = q + 2 * M by omega]
      ring
    rw [hadd, hshift (q + M), hshift q]
    simp_rw [show ∀ k : ℕ, q + M + M + k = q + 2 * M + k by omega,
      show ∀ k : ℕ, q + M + 2 * M + k = q + 3 * M + k by omega, add_mul, sum_add_distrib]
    ring

private noncomputable def doubleDiscrepancy (x : ℕ → ℝ) (M q : ℕ) (t : ℝ) : ℝ :=
  doubleMean (fun n => Kp (pref x n) t) M q

private lemma doubleDiscrepancy_sq_diff (x : ℕ → ℝ) (q M : ℕ) (hM : 0 < M) (wide : Bool) :
    (if wide then 13 / 240 else 1 / 35) ≤
      ∫ t in (0 : ℝ)..1, (doubleDiscrepancy x M (q + (if wide then 2 else 1) * M) t -
        doubleDiscrepancy x M q t) ^ 2 := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hweight : 0 < (if wide then 2 else 1) * (M : ℝ) ^ 3 := by cases wide <;> simp <;> positivity
  have hi := integral_weighted_saw_sq_lower (spanSites x q M wide) (spanSites_nonneg x q M wide)
    (by rwa [spanSites_linear])
  let S (t : ℝ) := ((spanSites x q M wide).map fun p => p.2 * saw (t - p.1)).sum
  have hscale :
      (∫ t in (0 : ℝ)..1, (doubleDiscrepancy x M (q + (if wide then 2 else 1) * M) t -
        doubleDiscrepancy x M q t) ^ 2) = (∫ t in (0 : ℝ)..1, S t ^ 2) / (M : ℝ) ^ 4 := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [doubleDiscrepancy, doubleMean, S]
    rw [spanSites_difference]
    ring
  rw [hscale]
  apply le_trans _ (div_le_div_of_nonneg_right hi (by positivity : 0 ≤ (M : ℝ) ^ 4))
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by rw [spanSites_linear]; positivity),
    spanSites_linear, spanSites_cubic]
  cases wide
  · simp only [Bool.false_eq_true, if_false]
    nlinarith only [pow_nonneg hm.le 5, pow_nonneg hm.le 3, hm.le]
  · simp only [if_true]
    nlinarith only [pow_nonneg hm.le 5, pow_nonneg hm.le 3]

private lemma timeSum_add_length (f : ℕ → ℝ) (M N q : ℕ) :
    timeSum f (M + N) q = timeSum f M q + timeSum f N (q + M) := by
  simp only [timeSum, sum_range_add, add_assoc]

-- Doubling both averages yields the coefficients 1, 2, 1 at offsets 0, M, 2M.
private lemma doubleMean_double (f : ℕ → ℝ) (M q : ℕ) :
    doubleMean f (M + M) q =
      (doubleMean f M q + 2 * doubleMean f M (q + M) + doubleMean f M (q + 2 * M)) / 4 := by
  unfold doubleMean
  rw [timeSum_add_length, show q + 2 * M = q + M + M by omega]
  simp_rw [show timeSum f (M + M) = fun s => timeSum f M s + timeSum f M (s + M) from
    funext (timeSum_add_length f M M)]
  simp only [timeSum, sum_add_distrib, Nat.add_right_comm q, Nat.add_right_comm (q + M)]
  push_cast
  ring

private lemma abs_timeSum_le (f : ℕ → ℝ) (M q : ℕ) (C : ℝ)
    (hC : ∀ k < M, |f (q + k)| ≤ C) : |timeSum f M q| ≤ (M : ℝ) * C := by
  unfold timeSum
  calc
    _ ≤ ∑ k ∈ range M, |f (q + k)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range M, C := sum_le_sum fun k hk => hC k (mem_range.mp hk)
    _ = _ := by simp

private lemma doubleDiscrepancy_measurable (x : ℕ → ℝ) (M q : ℕ) :
    Measurable (doubleDiscrepancy x M q) := by
  unfold doubleDiscrepancy doubleMean timeSum
  exact (Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ => Kp_meas _).div_const _

private lemma abs_doubleDiscrepancy_le (x : ℕ → ℝ) (M q : ℕ) (t : ℝ) :
    |doubleDiscrepancy x M q t| ≤ (M : ℝ) ^ 2 * (((q : ℝ) + 2 * M) / 2) / (M : ℝ) ^ 2 := by
  let f (n : ℕ) := Kp (pref x n) t
  let B : ℝ := ((q : ℝ) + 2 * M) / 2
  change |timeSum (timeSum f M) M q / (M : ℝ) ^ 2| ≤ (M : ℝ) ^ 2 * B / (M : ℝ) ^ 2
  rw [abs_div, abs_of_nonneg (sq_nonneg (M : ℝ))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ (M : ℝ) * ((M : ℝ) * B) := by
      apply abs_timeSum_le
      intro i hi
      apply abs_timeSum_le
      intro j hj
      have hn : q + i + j ≤ q + 2 * M := by omega
      change |Kp (pref x (q + i + j)) t| ≤ B
      have h := abs_Kp_le (pref x (q + i + j)) t
      rw [show (pref x (q + i + j)).length = q + i + j by simp [pref]] at h
      have hn' : ((q + i + j : ℕ) : ℝ) ≤ (q : ℝ) + 2 * M := by exact_mod_cast hn
      exact h.trans (div_le_div_of_nonneg_right hn' (by norm_num))
    _ = _ := by ring

private lemma sq_ii_of_bound {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ t, |f t| ≤ C) : IntervalIntegrable (fun t => f t ^ 2) volume 0 1 := by
  refine ii_of_bound (hf.pow_const 2) (C ^ 2) (fun t => ?_) 0 1
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC t) 2

private lemma doubleDiscrepancy_sq_ii (x : ℕ → ℝ) (M q : ℕ) :
    IntervalIntegrable (fun t => doubleDiscrepancy x M q t ^ 2) volume 0 1 :=
  sq_ii_of_bound (doubleDiscrepancy_measurable x M q) (abs_doubleDiscrepancy_le x M q)

private lemma doubleDiscrepancy_diff_sq_ii (x : ℕ → ℝ) (M q r : ℕ) :
    IntervalIntegrable (fun t => (doubleDiscrepancy x M r t - doubleDiscrepancy x M q t) ^ 2)
      volume 0 1 :=
  sq_ii_of_bound ((doubleDiscrepancy_measurable x M r).sub (doubleDiscrepancy_measurable x M q))
    fun t => (abs_sub _ _).trans (add_le_add (abs_doubleDiscrepancy_le x M r t)
      (abs_doubleDiscrepancy_le x M q t))

private noncomputable def doublePotential (x : ℕ → ℝ) (M q : ℕ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..1, doubleDiscrepancy x M q t ^ 2

private lemma doublePotential_nonneg (x : ℕ → ℝ) (M q : ℕ) : 0 ≤ doublePotential x M q :=
  mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _)

private lemma doublePotential_variance (x : ℕ → ℝ) (M q : ℕ) (hM : 0 < M) :
    doublePotential x (M + M) q + 283 / 13440 ≤
      (doublePotential x M q + 2 * doublePotential x M (q + M) +
        doublePotential x M (q + 2 * M)) / 4 := by
  let A := doubleDiscrepancy x M q
  let B := doubleDiscrepancy x M (q + M)
  let C := doubleDiscrepancy x M (q + 2 * M)
  let D := doubleDiscrepancy x (M + M) q
  let I (g : ℝ → ℝ) := ∫ t in (0 : ℝ)..1, g t ^ 2
  have hD (t : ℝ) : D t = (A t + 2 * B t + C t) / 4 :=
    doubleMean_double _ M q
  have hAB := doubleDiscrepancy_diff_sq_ii x M q (q + M)
  have hBC := doubleDiscrepancy_diff_sq_ii x M (q + M) (q + 2 * M)
  have hAC := doubleDiscrepancy_diff_sq_ii x M q (q + 2 * M)
  have hA := doubleDiscrepancy_sq_ii x M q
  have hB := doubleDiscrepancy_sq_ii x M (q + M)
  have hC := doubleDiscrepancy_sq_ii x M (q + 2 * M)
  have hDii := doubleDiscrepancy_sq_ii x (M + M) q
  change IntervalIntegrable (fun t => (B t - A t) ^ 2) volume 0 1 at hAB
  change IntervalIntegrable (fun t => (C t - B t) ^ 2) volume 0 1 at hBC
  change IntervalIntegrable (fun t => (C t - A t) ^ 2) volume 0 1 at hAC
  change IntervalIntegrable (fun t => A t ^ 2) volume 0 1 at hA
  change IntervalIntegrable (fun t => B t ^ 2) volume 0 1 at hB
  change IntervalIntegrable (fun t => C t ^ 2) volume 0 1 at hC
  change IntervalIntegrable (fun t => D t ^ 2) volume 0 1 at hDii
  have hvariance :
      I D + (1 / 8 : ℝ) * (I (fun t => B t - A t) + I (fun t => C t - B t)) +
        (1 / 16 : ℝ) * I (fun t => C t - A t) =
        (1 / 4 : ℝ) * (I A + 2 * I B + I C) := by
    dsimp only [I]
    rw [← intervalIntegral.integral_add hAB hBC, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hDii ((hAB.add hBC).const_mul (1 / 8)),
      ← intervalIntegral.integral_add (hDii.add ((hAB.add hBC).const_mul (1 / 8)))
        (hAC.const_mul (1 / 16)),
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hA (hB.const_mul 2),
      ← intervalIntegral.integral_add (hA.add (hB.const_mul 2)) hC,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [hD]
    ring
  have hl : (1 / 35 : ℝ) ≤ I (fun t => B t - A t) := by
    simpa only [Bool.false_eq_true, if_false, one_mul, I, B, A] using
      doubleDiscrepancy_sq_diff x q M hM false
  have hr : (1 / 35 : ℝ) ≤ I (fun t => C t - B t) := by
    simpa only [Bool.false_eq_true, if_false, one_mul, I, B, C, show q + M + M = q + 2 * M by omega] using
      doubleDiscrepancy_sq_diff x (q + M) M hM false
  have hw : (13 / 240 : ℝ) ≤ I (fun t => C t - A t) := by
    simpa only [if_true, I, C, A] using doubleDiscrepancy_sq_diff x q M hM true
  change 2 * I D + _ ≤ (2 * I A + 2 * (2 * I B) + 2 * I C) / 4
  linarith only [hvariance, hl, hr, hw]

private lemma timeSum_le_of_shift (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (q R d N : ℕ) (h : d + R ≤ N) :
    timeSum f R (q + d) ≤ timeSum f N q := by
  calc
    _ ≤ timeSum f (d + R) q := by
      rw [timeSum_add_length]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => hf _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr h) fun _ _ _ => hf _

/-- When the three translated ranges fit inside the preceding scale, the binomial
average of their potential sums is bounded by that scale's full sum. -/
private lemma timeSum_doublePotential_step (x : ℕ → ℝ) (M q R S : ℕ)
    (hM : 0 < M) (hS : R + 2 * M ≤ S) :
    timeSum (doublePotential x (M + M)) R q + (283 / 13440 : ℝ) * R ≤
      timeSum (doublePotential x M) S q := by
  let V := doublePotential x M
  have hV (n : ℕ) : 0 ≤ V n := doublePotential_nonneg x M n
  have hs := sum_le_sum (s := range R) (fun s _ => doublePotential_variance x M (q + s) hM)
  simp_rw [show ∀ s : ℕ, q + s + M = q + M + s by omega,
    show ∀ s : ℕ, q + s + 2 * M = q + 2 * M + s by omega] at hs
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div, ← mul_sum] at hs
  have ha := timeSum_le_of_shift V hV q R 0 S (by omega)
  rw [add_zero] at ha
  have hb := timeSum_le_of_shift V hV q R M S (by omega)
  have hc := timeSum_le_of_shift V hV q R (2 * M) S (by omega)
  change timeSum (doublePotential x (M + M)) R q + (R : ℝ) * (283 / 13440) ≤
    (timeSum V R q + 2 * timeSum V R (q + M) + timeSum V R (q + 2 * M)) / 4 at hs
  linarith only [hs, ha, hb, hc]

/-- The time averages at scale 2^J occupy 2 * 2^J - 1 consecutive prefix lengths.
The admissible starting ranges shrink geometrically, so their total loss is bounded. -/
private lemma windowEnergy_double_aux (x : ℕ → ℝ) (q T J : ℕ) (hJ : 2 * 2 ^ J ≤ T) :
    timeSum (doublePotential x (2 ^ J)) (T - 2 * 2 ^ J) q +
      (283 / 13440 : ℝ) * ((T : ℝ) * J - 4 * (2 : ℝ) ^ J + 4) ≤
      timeSum (fun n => energy (pref x n)) (T - 2) q := by
  induction J with
  | zero => simp [doublePotential, doubleDiscrepancy, doubleMean, timeSum, b2_energy_eq]
  | succ J ih =>
    let M : ℕ := 2 ^ J
    have hM : 0 < M := by dsimp [M]; positivity
    have hp : (2 : ℕ) ^ (J + 1) = M + M := by simp [M, pow_succ, mul_two]
    have hp' : (2 : ℝ) ^ (J + 1) = 2 * (M : ℝ) := by
      simp only [M, Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_comm]
    rw [hp] at hJ
    have h4M : 4 * M ≤ T := by omega
    let R : ℕ := T - 4 * M
    let S : ℕ := T - 2 * M
    have hRS : R + 2 * M ≤ S := by dsimp [R, S]; omega
    have hprev := ih (show 2 * M ≤ T by omega)
    have hstep := timeSum_doublePotential_step x M q R S hM hRS
    have hR : (R : ℝ) = (T : ℝ) - 4 * (M : ℝ) := by
      simp only [R, Nat.cast_sub h4M, Nat.cast_mul, Nat.cast_ofNat]
    have hcast : (M : ℝ) = (2 : ℝ) ^ J := by simp [M]
    change timeSum (doublePotential x M) S q +
      (283 / 13440 : ℝ) * ((T : ℝ) * J - 4 * (2 : ℝ) ^ J + 4) ≤ _ at hprev
    rw [hp, hp', Nat.cast_succ, show T - 2 * (M + M) = R by dsimp [R]; omega]
    rw [← hcast] at hprev
    nlinarith only [hprev, hstep, hR]

/-- The uniform dyadic-window mean has logarithmic coefficient 283 / 13440,
with a fixed additive loss of three times that coefficient. -/
theorem b2_energy_window_lower_double (x : ℕ → ℝ) (q L : ℕ) :
    (283 / 13440 : ℝ) * ((L : ℝ) - 3) ≤
      (∑ k ∈ range (2 ^ L), energy (pref x (q + k))) / (2 : ℝ) ^ L := by
  cases L with
  | zero =>
    have h := b2_energy_window_lower48 x q 0
    norm_num at h ⊢
    linarith only [h]
  | succ L =>
    let N : ℕ := 2 ^ (L + 1)
    have hN : 2 * 2 ^ L = N := by simp [N, pow_succ, mul_comm]
    have hN' : (N : ℝ) = (2 : ℝ) ^ (L + 1) := by simp [N]
    have hN2 : (N : ℝ) = 2 * (2 : ℝ) ^ L := by rw [hN', pow_succ, mul_comm]
    have h := windowEnergy_double_aux x q (N + 2) L (hN.trans_le (by omega))
    rw [hN, Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_ofNat] at h
    have hpos : 0 ≤ timeSum (doublePotential x (2 ^ L)) (N + 2 - N) q :=
      sum_nonneg fun _ _ => doublePotential_nonneg x _ _
    apply (le_div_iff₀ (by positivity)).mpr
    change _ ≤ timeSum (fun n => energy (pref x n)) N q
    rw [Nat.cast_succ, ← hN']
    nlinarith only [h, hpos, hN2, Nat.cast_nonneg (α := ℝ) L]

/-- The twice-averaged window estimate also bounds the pointwise limit superior. -/
theorem b2_energy_limsup_lower_double (x : ℕ → ℝ) :
    ((283 / 13440 : ℝ) : EReal) ≤
      Filter.limsup (fun n : ℕ => ((energy (pref x n) / Real.logb 2 (n : ℝ) : ℝ) : EReal)) atTop := by
  refine energy_limsup_of_window_lower x (283 / 13440) ((283 / 13440) * 3) ?_
  intro q L
  simpa only [mul_sub] using b2_energy_window_lower_double x q L

end GreedyDiscrepancy.Circle
