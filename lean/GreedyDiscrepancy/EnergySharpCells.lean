import GreedyDiscrepancy.EnergyLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open MeasureTheory Set Filter Finset
open scoped Topology

private lemma phi_hasDerivWithinAt (x t : ℝ) :
    HasDerivWithinAt (phi x) (saw (t - x)) (Ici t) t := by
  let k : ℤ := ⌊t - x⌋
  have hk : (k : ℝ) ≤ t - x := Int.floor_le _
  have ht : t < x + k + 1 := by linarith [Int.lt_floor_add_one (t - x)]
  let r (s : ℝ) := s - x - k
  have hr : HasDerivAt r 1 t := ((hasDerivAt_id t).sub_const x).sub_const (k : ℝ)
  have hp : HasDerivAt (fun s => -((r s) ^ 2 - r s + 1 / 6) / 2) (saw (t - x)) t := by
    refine ((((hr.pow 2).sub hr).add_const (1 / 6)).neg.div_const 2).congr_deriv ?_
    simp only [r, saw, Int.fract, k]
    ring
  refine hp.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (le_refl t)
  filter_upwards [Ico_mem_nhdsGE ht] with s hs
  have hr0 : 0 ≤ r s := by dsimp [r]; linarith [hs.1]
  have hr1 : r s ≤ 1 := by dsimp [r]; linarith [hs.2]
  have he : r s + k = s - x := by dsimp [r]; ring
  rw [phi, ← he, B2_kernel.int_shift, B2_eq_on hr0 hr1]

private lemma Qp_hasDerivWithinAt (xs : List ℝ) (t : ℝ) :
    HasDerivWithinAt (Qp xs) (Kp xs t) (Ici t) t := by
  induction xs with
  | nil => simpa [Qp_nil, Kp] using hasDerivWithinAt_const t (Ici t) (0 : ℝ)
  | cons x xs ih =>
    rw [Qp_cons]
    have he : Kp (x :: xs) t = Kp xs t + saw (t - x) := by
      simp [Kp_eq_saw, add_comm]
    rw [he]
    exact ih.add (phi_hasDerivWithinAt x t)

private lemma Kp_intervalIntegrable (xs : List ℝ) (a b : ℝ) :
    IntervalIntegrable (Kp xs) volume a b :=
  ii_of_bound (Kp_meas xs) (xs.length / 2) (abs_Kp_le xs) a b

/-- The circle potential is an interval-integral primitive of the right-continuous slope. -/
theorem integral_Kp_eq_Qp_sub (xs : List ℝ) (a b : ℝ) :
    (∫ t in a..b, Kp xs t) = Qp xs b - Qp xs a := by
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
  · exact ((pot_continuous B2_continuous xs).neg.div_const _).continuousOn
  · exact fun t _ => (Qp_hasDerivWithinAt xs t).mono Ioi_subset_Ici_self
  · exact Kp_intervalIntegrable xs a b

private lemma Kp_one_periodic (xs : List ℝ) : Function.Periodic (Kp xs) 1 := by
  intro t
  simp only [Kp_eq_saw, show ∀ x : ℝ, t + 1 - x = t - x + ((1 : ℤ) : ℝ) by
    intro x; push_cast; ring, saw_add_int]

private lemma b2_energy_integral_shift (xs : List ℝ) (a : ℝ) :
    energy xs = 2 * ∫ t in a..a + 1, Kp xs t ^ 2 := by
  rw [b2_energy_eq]
  congr 1
  have hp : Function.Periodic (fun t => Kp xs t ^ 2) 1 := by
    intro t
    simp only [Kp_one_periodic xs t]
  simpa only [add_comm a 1, zero_add] using (hp.intervalIntegral_add_eq a 0).symm

private lemma energy_cell {xs : List ℝ} {a b D : ℝ} (hab : a < b)
    (hosc : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, Kp xs u - Kp xs v ≤ D) :
    (∫ t in a..b, Kp xs t ^ 2) ≤
      (b - a) * (((Qp xs b - Qp xs a) / (b - a)) ^ 2 + D ^ 2 / 4) := by
  let A := Kp xs '' Icc a b
  have hA : A.Nonempty := ⟨Kp xs a, a, ⟨le_rfl, hab.le⟩, rfl⟩
  have hAb : BddAbove A := ⟨xs.length / 2, by
    rintro _ ⟨t, _, rfl⟩
    exact (le_abs_self _).trans (abs_Kp_le xs t)⟩
  let c := sSup A - D / 2
  let L := (Qp xs b - Qp xs a) / (b - a)
  have hpt (t : ℝ) (ht : t ∈ Icc a b) : (Kp xs t - c) ^ 2 ≤ D ^ 2 / 4 := by
    have hlo : sSup A ≤ Kp xs t + D := by
      apply csSup_le hA
      rintro _ ⟨u, hu, rfl⟩
      linarith [hosc u hu t ht]
    have hhi : Kp xs t ≤ sSup A := le_csSup hAb ⟨t, ht, rfl⟩
    dsimp only [c]
    nlinarith [mul_nonneg (show 0 ≤ sSup A - Kp xs t by linarith)
      (show 0 ≤ Kp xs t + D - sSup A by linarith)]
  have hii := Kp_intervalIntegrable xs a b
  have hs : IntervalIntegrable (fun t => (Kp xs t - c) ^ 2) volume a b := by
    refine ii_of_bound (((Kp_meas xs).sub measurable_const).pow_const 2)
      ((xs.length / 2 + |c|) ^ 2) ?_ a b
    intro t
    rw [abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact (abs_sub _ _).trans (add_le_add_left (abs_Kp_le xs t) _)
  have heq : (∫ t in a..b, (Kp xs t - c) ^ 2) =
      (∫ t in a..b, Kp xs t ^ 2) - (2 * c) * (Qp xs b - Qp xs a) + (b - a) * c ^ 2 := by
    simp_rw [show ∀ t, (Kp xs t - c) ^ 2 = Kp xs t ^ 2 - (2 * c) * Kp xs t + c ^ 2 by
      intro t; ring]
    rw [intervalIntegral.integral_add ((Kp_sq_ii xs a b).sub (hii.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub (Kp_sq_ii xs a b) (hii.const_mul _),
      intervalIntegral.integral_const_mul, integral_Kp_eq_Qp_sub, intervalIntegral.integral_const, smul_eq_mul]
  have hI := intervalIntegral.integral_mono_on hab.le hs
    (intervalIntegrable_const (c := D ^ 2 / 4)) hpt
  rw [heq, intervalIntegral.integral_const, smul_eq_mul] at hI
  have hL : (b - a) * L = Qp xs b - Qp xs a := by
    dsimp [L]
    field_simp [ne_of_gt (sub_pos.mpr hab)]
  change _ ≤ (b - a) * (L ^ 2 + D ^ 2 / 4)
  rw [← hL] at hI
  nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sq_nonneg (L - c))]

private lemma greedy_inserted_pairwise {init xs : List ℝ} (hxs : GreedyFrom B2 init xs) :
    ∃ ys, xs = ys ++ init ∧ ys.Pairwise (fun x y =>
      1 / (2 * ((xs.length : ℝ) - 1)) ≤ Int.fract (x - y) ∧
      1 / (2 * ((xs.length : ℝ) - 1)) ≤ Int.fract (y - x)) := by
  induction hxs with
  | base => exact ⟨[], rfl, List.Pairwise.nil⟩
  | @step old x _ hx ih =>
    obtain ⟨ys, hy, hs⟩ := ih
    refine ⟨x :: ys, by rw [hy]; rfl, List.pairwise_cons.mpr ⟨?_, ?_⟩⟩
    · intro y hym
      have hym' : y ∈ old := by rw [hy]; exact List.mem_append_left _ hym
      simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
        b2_separation hx hym'
    · by_cases hlen : 2 ≤ old.length
      · have hlen' : (2 : ℝ) ≤ old.length := by exact_mod_cast hlen
        have ht : 1 / (2 * (old.length : ℝ)) ≤ 1 / (2 * ((old.length : ℝ) - 1)) :=
          one_div_le_one_div_of_le (by linarith) (by linarith)
        apply hs.imp
        intro y z hsep
        simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
          And.intro (ht.trans hsep.1) (ht.trans hsep.2)
      · have hys : ys.length < 2 := by
          rw [hy, List.length_append] at hlen
          omega
        rcases ys with _ | ⟨y, _ | ⟨z, ys⟩⟩
        · simp
        · simp
        · simp at hys

private lemma two_of_pairwise_in_arc {ys : List ℝ} {a w D : ℝ}
    (hw : w < 2 * D) (hw₁ : w < 1)
    (hsep : ys.Pairwise (fun x y => D ≤ Int.fract (x - y) ∧ D ≤ Int.fract (y - x))) :
    arcCount ys a w ≤ 2 := by
  let p := fun x : ℝ => decide (1 - w ≤ Int.fract (a - x))
  let r := fun x : ℝ => 1 - Int.fract (a - x)
  let zs := ys.filter p
  have hz : ∀ x ∈ zs, 0 < r x ∧ r x ≤ w := by
    intro x hx
    have hp : 1 - w ≤ Int.fract (a - x) := of_decide_eq_true (List.mem_filter.mp hx).2
    dsimp [r]
    constructor <;> linarith [Int.fract_lt_one (a - x)]
  have hdist (x y : ℝ) (hx : x ∈ zs) (hy : y ∈ zs)
      (hxy : D ≤ Int.fract (x - y) ∧ D ≤ Int.fract (y - x)) : D ≤ |r x - r y| := by
    have hfract (u v : ℝ) : Int.fract (u - v) = Int.fract (r u - r v) := by
      rw [show u - v = (r u - r v) + ((⌊a - v⌋ - ⌊a - u⌋ : ℤ) : ℝ) by
        simp only [r, Int.fract, Int.cast_sub]; ring, Int.fract_add_intCast]
    rw [hfract x y, hfract y x] at hxy
    rcases le_total (r x) (r y) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      rw [Int.fract_eq_self.mpr ⟨sub_nonneg.mpr h, by linarith [(hz x hx).1, (hz y hy).2]⟩] at hxy
      linarith [hxy.2]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      rw [Int.fract_eq_self.mpr ⟨sub_nonneg.mpr h, by linarith [(hz y hy).1, (hz x hx).2]⟩] at hxy
      exact hxy.1
  have hpw : zs.Pairwise (fun x y => D ≤ |r x - r y|) := by
    apply (hsep.filter p).imp_of_mem
    exact fun {x y} hx hy hxy => hdist x y hx hy hxy
  rw [arcCount, List.countP_eq_length_filter]
  change zs.length ≤ 2
  generalize hzs : zs = zs' at hpw ⊢
  have hz' := hz
  rw [hzs] at hz'
  rcases zs' with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs'⟩⟩⟩
  · simp
  · simp
  · simp
  · have hpair := List.pairwise_cons.mp hpw
    have hxy := hpair.1 y (by simp)
    have hxz := hpair.1 z (by simp)
    have hyz := (List.pairwise_cons.mp hpair.2).1 z (by simp)
    have hx := hz' x (by simp)
    have hy := hz' y (by simp)
    have hz := hz' z (by simp)
    exfalso
    rcases le_total (r x) (r y) with h₁ | h₁ <;>
      rcases le_total (r x) (r z) with h₂ | h₂ <;>
      rcases le_total (r y) (r z) with h₃ | h₃ <;>
      simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, *] at hxy hxz hyz <;>
      linarith

private lemma greedy_arc_range {init xs : List ℝ} (hxs : GreedyFrom B2 init xs)
    (hn : 2 ≤ xs.length) {a w : ℝ} (hw : 0 < w) (hwn : (xs.length : ℝ) * w ≤ 1)
    (hw₁ : w < 1) :
    arcCount xs a w ≤ arcCount init a w + 2 := by
  obtain ⟨ys, hys, hsep⟩ := greedy_inserted_pairwise hxs
  have h₂ : (2 : ℝ) ≤ xs.length := by exact_mod_cast hn
  have hs : w < 2 * (1 / (2 * ((xs.length : ℝ) - 1))) := by
    rw [show (2 : ℝ) * (1 / (2 * ((xs.length : ℝ) - 1))) = 1 / ((xs.length : ℝ) - 1) by
      have hne : (xs.length : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hne]]
    apply (lt_div_iff₀ (by linarith : (0 : ℝ) < (xs.length : ℝ) - 1)).mpr
    nlinarith
  have hc := two_of_pairwise_in_arc (a := a) hs hw₁ hsep
  rw [hys, arcCount, List.countP_append]
  change arcCount ys a w + arcCount init a w ≤ _
  omega

private lemma cell_slope_osc {init xs : List ℝ} (hxs : GreedyFrom B2 init xs) (hn : 2 ≤ xs.length)
    {a w : ℝ} (hw : 0 < w) (hwn : (xs.length : ℝ) * w ≤ 1) (hw₁ : w < 1) :
    ∀ u ∈ Icc a (a + w), ∀ v ∈ Icc a (a + w),
      Kp xs u - Kp xs v ≤ (arcCount init a w : ℝ) + 2 := by
  intro u hu v hv
  have harc (s : ℝ) (hs : s ∈ Icc a (a + w)) :
      Kp xs s - Kp xs a = (arcCount xs a (s - a) : ℝ) - xs.length * (s - a) := by
    have h := Kp_arc xs a (s - a) (by linarith [hs.1]) (by linarith [hs.2])
    simpa using h
  have hcount : (arcCount xs a w : ℝ) ≤ (arcCount init a w : ℝ) + 2 := by
    exact_mod_cast greedy_arc_range hxs hn hw hwn hw₁ (a := a)
  have h₀ := Nat.cast_nonneg (α := ℝ) (arcCount xs a (v - a))
  have h₁ := Nat.cast_nonneg (α := ℝ) (arcCount init a w)
  have hlen := Nat.cast_nonneg (α := ℝ) xs.length
  rcases le_total u v with huv | hvu
  · have hm : (arcCount xs a (u - a) : ℝ) ≤ arcCount xs a (v - a) := by
      exact_mod_cast arcCount_mono xs a (sub_le_sub_right huv a)
    nlinarith [harc u hu, harc v hv, mul_le_mul_of_nonneg_left
      (show v - u ≤ w by linarith [hu.1, hv.2]) hlen]
  · have hm : (arcCount xs a (u - a) : ℝ) ≤ arcCount xs a w := by
      exact_mod_cast arcCount_mono xs a (show u - a ≤ w by linarith [hu.2])
    nlinarith [harc u hu, harc v hv, mul_nonneg hlen (sub_nonneg.mpr hvu)]

/-- Energy of a shifted grid plus the total variance within its finest cells. -/
theorem energy_le_shifted_grid {init xs : List ℝ} (hxs : GreedyFrom B2 init xs)
    (hn : 2 ≤ xs.length) (J : ℕ) (hJ : 1 ≤ J) (hmesh : (xs.length : ℝ) ≤ 2 ^ J)
    (a : ℝ) :
    energy xs ≤ 2 * Haar.F (fun t => Qp xs (a + t)) J +
      (2 + (4 * (init.length : ℝ) + (init.length : ℝ) ^ 2) / (2 * 2 ^ J)) := by
  let N : ℕ := 2 ^ J
  let w : ℝ := 1 / (N : ℝ)
  let p (i : ℕ) : ℝ := a + (i : ℝ) / N
  let r (i : ℕ) : ℝ := arcCount init (p i) w
  have hN : (0 : ℝ) < N := by dsimp [N]; positivity
  have hN2 : (2 : ℝ) ≤ N := by
    change (2 : ℝ) ≤ ((2 ^ J : ℕ) : ℝ)
    push_cast
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hJ
  have hw : 0 < w := by dsimp [w]; positivity
  have hw₁ : w < 1 := (div_lt_one hN).mpr (by linarith)
  have hn' : (xs.length : ℝ) * w ≤ 1 := by
    rw [show w = 1 / (N : ℝ) from rfl, mul_one_div, div_le_one hN]
    change (xs.length : ℝ) ≤ ((2 ^ J : ℕ) : ℝ)
    push_cast
    exact hmesh
  have hstep (i : ℕ) : p (i + 1) = p i + w := by
    simp only [p, w, Nat.cast_add, Nat.cast_one, add_div, add_assoc]
  have hp₀ : p 0 = a := by simp [p]
  have hpN : p N = a + 1 := by simp [p]
  have hNw : (N : ℝ) * w = 1 := by dsimp [w]; field_simp
  have hseed : ∑ i ∈ range N, r i = (init.length : ℝ) := by
    have he (i : ℕ) : r i = (Kp init (p (i + 1)) - Kp init (p i)) + init.length * w := by
      have h := Kp_arc init (p i) w hw.le hw₁
      rw [← hstep] at h
      dsimp only [r]
      linarith
    simp_rw [he]
    rw [sum_add_distrib, sum_range_sub (fun i => Kp init (p i)), hp₀, hpN, Kp_one_periodic, sub_self]
    simp only [sum_const, card_range, nsmul_eq_mul, zero_add]
    rw [mul_left_comm, hNw, mul_one]
  have hre (i : ℕ) : 0 ≤ r i := Nat.cast_nonneg _
  have hrsq : ∑ i ∈ range N, r i ^ 2 ≤ (init.length : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ i ∈ range N, (r i * (init.length : ℝ)) := by
        apply sum_le_sum
        intro i hi
        have hr := (single_le_sum (f := r) (fun i _ => hre i) hi).trans_eq hseed
        simpa only [pow_two] using mul_le_mul_of_nonneg_left hr (hre i)
      _ = _ := by rw [← sum_mul, hseed, pow_two]
  let slope (i : ℕ) : ℝ := (Qp xs (p (i + 1)) - Qp xs (p i)) / w
  have hcell (i : ℕ) :
      (∫ t in p i..p (i + 1), Kp xs t ^ 2) ≤ w * (slope i ^ 2 + (r i + 2) ^ 2 / 4) := by
    have h := energy_cell (xs := xs) (a := p i) (b := p i + w) (D := r i + 2)
      (by linarith) (cell_slope_osc hxs hn hw hn' hw₁)
    simpa only [slope, hstep, add_sub_cancel_left] using h
  have hF : ∑ i ∈ range N, w * slope i ^ 2 = Haar.F (fun t => Qp xs (a + t)) J := by
    unfold Haar.F
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [p, slope, w, N, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  have herror : ∑ i ∈ range N, (r i + 2) ^ 2 ≤ (init.length : ℝ) ^ 2 + 4 * init.length + 4 * N := by
    simp_rw [show ∀ x : ℝ, (x + 2) ^ 2 = x ^ 2 + 4 * x + 4 by intro x; ring]
    simp only [sum_add_distrib, ← mul_sum, hseed, sum_const, card_range, nsmul_eq_mul]
    linarith
  rw [b2_energy_integral_shift xs a]
  have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := p) (n := N) (f := fun t => Kp xs t ^ 2) (fun _ _ => Kp_sq_ii xs _ _)
  rw [hp₀, hpN] at hs
  rw [← hs]
  have hsum := sum_le_sum (s := range N) (fun i _ => hcell i)
  simp only [mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div] at hsum
  rw [hF, ← mul_sum] at hsum
  have haux := mul_le_mul_of_nonneg_left herror hw.le
  have hwdef : w = 1 / (2 : ℝ) ^ J := by simp [w, N]
  rw [show (4 * (init.length : ℝ) + (init.length : ℝ) ^ 2) / (2 * 2 ^ J) =
      w * (4 * (init.length : ℝ) + (init.length : ℝ) ^ 2) / 2 by rw [hwdef]; ring]
  nlinarith

end GreedyDiscrepancy.Circle
