import GreedyDiscrepancy.EnergyLog
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open MeasureTheory Finset Filter
open Set (EqOn uIcc uIoc_of_le countable_singleton)

private lemma integral_sq_affine_lower {f : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hf : EqOn f (fun t => c * t + d) (Set.Ioo a b)) :
    c ^ 2 * (b - a) ^ 3 / 12 ≤ ∫ t in a..b, f t ^ 2 := by
  have heq : (∫ t in a..b, f t ^ 2) = ∫ t in a..b, (c * t + d) ^ 2 := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(countable_singleton b).ae_notMem volume] with t ht hmem
    rw [uIoc_of_le hab] at hmem
    rw [hf ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩]
  rw [heq]
  have hderiv (t : ℝ) (_ : t ∈ uIcc a b) :
      HasDerivAt (fun x : ℝ => c ^ 2 * x ^ 3 / 3 + c * d * x ^ 2 + d ^ 2 * x) ((c * t + d) ^ 2) t := by
    refine ((((hasDerivAt_pow 3 t).const_mul (c ^ 2)).div_const 3).add
      ((hasDerivAt_pow 2 t).const_mul (c * d))).add ((hasDerivAt_id t).const_mul (d ^ 2))
        |>.congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous (fun t : ℝ => (c * t + d) ^ 2)).intervalIntegrable _ _)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg (c * (a + b) / 2 + d))]

/-- A function affine with slope `c` between at most `S.card` cuts has a fixed
lower bound on its squared integral. -/
private lemma integral_sq_ge_of_cuts (S : Finset ℝ) (hS : ∀ t ∈ S, t ∈ Set.Icc (0 : ℝ) 1)
    (f : ℝ → ℝ) (c : ℝ) (hii : ∀ a b, IntervalIntegrable (fun t => f t ^ 2) volume a b)
    (hf : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → (∀ t ∈ S, t ∉ Set.Ioo a b) →
      ∃ d, EqOn f (fun t => c * t + d) (Set.Ioo a b)) :
    c ^ 2 / (12 * ((S.card : ℝ) + 1) ^ 2) ≤ ∫ t in (0 : ℝ)..1, f t ^ 2 := by
  classical
  let T := insert (0 : ℝ) (insert 1 S)
  have hT (t : ℝ) (ht : t ∈ T) : t ∈ Set.Icc (0 : ℝ) 1 := by
    rcases mem_insert.mp ht with rfl | ht
    · norm_num
    rcases mem_insert.mp ht with rfl | ht
    · norm_num
    exact hS t ht
  have hT0 : (0 : ℝ) ∈ T := by simp [T]
  have hT1 : (1 : ℝ) ∈ T := by simp [T]
  have hcard : 2 ≤ T.card := by
    have ht : ({0, 1} : Finset ℝ) ⊆ T := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hT0
      · exact hT1
    have h := card_le_card ht
    norm_num at h
    exact h
  let D := T.card - 1
  let e := T.orderEmbOfFin (rfl : T.card = T.card)
  let p (i : ℕ) := if hi : i < T.card then e ⟨i, hi⟩ else 1
  have hD : 0 < D := by dsimp [D]; omega
  have hDlt : D < T.card := by dsimp [D]; omega
  have hm (i : Fin T.card) : e i ∈ T := orderEmbOfFin_mem _ _ _
  have he (t : ℝ) (ht : t ∈ T) : ∃ i : Fin T.card, e i = t := by
    let e' := T.orderIsoOfFin (rfl : T.card = T.card)
    exact ⟨e'.symm ⟨t, ht⟩, congrArg Subtype.val (e'.apply_symm_apply ⟨t, ht⟩)⟩
  have h₀ : p 0 = 0 := by
    have hlt : 0 < T.card := by omega
    simp only [p, dif_pos hlt]
    obtain ⟨i, hi⟩ := he 0 hT0
    exact le_antisymm (hi ▸ e.monotone (by exact Nat.zero_le i.val : (⟨0, hlt⟩ : Fin T.card) ≤ i))
      (hT _ (hm _)).1
  have h₁ : p D = 1 := by
    simp only [p, dif_pos hDlt]
    obtain ⟨i, hi⟩ := he 1 hT1
    have hle : i ≤ (⟨D, hDlt⟩ : Fin T.card) := by
      change i.val ≤ D
      have := i.isLt
      dsimp [D]
      omega
    exact le_antisymm (hT _ (hm _)).2 (hi ▸ e.monotone hle)
  have hpt (i : ℕ) (hi : i < T.card) : p i ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [p, dif_pos hi]
    exact hT _ (hm _)
  have hstep (i : ℕ) (hi : i < D) : p i < p (i + 1) := by
    have hi' : i + 1 < T.card := by omega
    simp only [p, dif_pos hi', dif_pos (show i < T.card by omega)]
    exact e.strictMono (show (⟨i, by omega⟩ : Fin T.card) < ⟨i + 1, hi'⟩ from Nat.lt_succ_self i)
  have hgap (i : ℕ) (hi : i < D) (t : ℝ) (ht : t ∈ S) : t ∉ Set.Ioo (p i) (p (i + 1)) := by
    intro hmem
    obtain ⟨j, rfl⟩ := he t (by simp [T, ht])
    have hi' : i + 1 < T.card := by omega
    simp only [p, dif_pos hi', dif_pos (show i < T.card by omega), Set.mem_Ioo] at hmem
    have hleft := e.lt_iff_lt.mp hmem.1
    have hright := e.lt_iff_lt.mp hmem.2
    change i < j.val at hleft
    change j.val < i + 1 at hright
    omega
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := p) (n := D) (f := fun t => f t ^ 2) (fun _ _ => hii _ _)
  rw [h₀, h₁] at hsplit
  let l (i : ℕ) := p (i + 1) - p i
  have hl : ∑ i ∈ range D, l i = 1 := by
    dsimp only [l]
    rw [sum_range_sub, h₀, h₁, sub_zero]
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  let w : ℝ := 1 / (D : ℝ)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hDw : (D : ℝ) * w = 1 := by dsimp [w]; field_simp
  have hcubes : w ^ 2 ≤ ∑ i ∈ range D, l i ^ 3 := by
    calc
      _ = ∑ i ∈ range D, (3 * w ^ 2 * l i - 2 * w ^ 3) := by
        rw [sum_sub_distrib, ← mul_sum, hl]
        simp only [sum_const, card_range, nsmul_eq_mul]
        nlinarith [congrArg (fun r : ℝ => r * w ^ 2) hDw]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have hli : 0 ≤ l i := sub_nonneg.mpr (hstep i (mem_range.mp hi)).le
        nlinarith [mul_nonneg (sq_nonneg (l i - w)) (show 0 ≤ l i + 2 * w by linarith)]
  have hDc : D ≤ S.card + 1 := by
    have hTcard : T.card ≤ S.card + 2 := by
      dsimp only [T]
      have ha := card_insert_le (a := (0 : ℝ)) (s := insert 1 S)
      have hb := card_insert_le (a := (1 : ℝ)) (s := S)
      omega
    dsimp [D]
    omega
  have hDc' : (D : ℝ) ≤ (S.card : ℝ) + 1 := by exact_mod_cast hDc
  rw [← hsplit]
  calc
    _ ≤ c ^ 2 / (12 * (D : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)
    _ = c ^ 2 / 12 * w ^ 2 := by simp only [w, div_pow, one_pow]; ring
    _ ≤ c ^ 2 / 12 * (∑ i ∈ range D, l i ^ 3) :=
      mul_le_mul_of_nonneg_left hcubes (by positivity)
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      have hli := hstep i hi'
      obtain ⟨d, h⟩ := hf (p i) (p (i + 1)) (hpt i (by omega)).1 hli
        (hpt (i + 1) (by omega)).2 (hgap i hi')
      simpa only [l, div_mul_eq_mul_div] using integral_sq_affine_lower hli.le h

private noncomputable def blockSum (x : ℕ → ℝ) (q M : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range M, Kp (pref x (q + k)) t

private lemma length_pref (x : ℕ → ℝ) (n : ℕ) : (pref x n).length = n := by
  simp [pref]

private lemma Kp_pref_succ (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    Kp (pref x (n + 1)) t = Kp (pref x n) t + saw (t - x n) := by
  simp [pref, List.range_succ, Kp_eq_saw]

private lemma blockSum_add (x : ℕ → ℝ) (q M N : ℕ) (t : ℝ) :
    blockSum x q (M + N) t = blockSum x q M t + blockSum x (q + M) N t := by
  simp only [blockSum, sum_range_add, add_assoc]

private lemma blockSum_measurable (x : ℕ → ℝ) (q M : ℕ) : Measurable (blockSum x q M) :=
  Finset.measurable_sum _ fun _ _ => Kp_meas _

private lemma abs_blockSum_le (x : ℕ → ℝ) (q M : ℕ) (t : ℝ) :
    |blockSum x q M t| ≤ (M : ℝ) * (q + M) / 2 := by
  unfold blockSum
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ range M, ((q : ℝ) + M) / 2 := by
      apply sum_le_sum
      intro k hk
      have hk' : (k : ℝ) ≤ M := by exact_mod_cast (mem_range.mp hk).le
      have h := abs_Kp_le (pref x (q + k)) t
      rw [length_pref, Nat.cast_add] at h
      linarith
    _ = _ := by simp [mul_div_assoc]

private lemma blockSum_sq_ii (x : ℕ → ℝ) (q M : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t => blockSum x q M t ^ 2) volume a b := by
  refine ii_of_bound ((blockSum_measurable x q M).pow_const 2) (((M : ℝ) * (q + M) / 2) ^ 2)
    (fun t => ?_) a b
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_blockSum_le x q M t) 2

private lemma blockDifference_sq_ii (x : ℕ → ℝ) (q M : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t => (blockSum x q M t - blockSum x (q + M) M t) ^ 2) volume a b := by
  have hI := ((blockSum_sq_ii x q M a b).add (blockSum_sq_ii x (q + M) M a b)).const_mul 2
  have h := hI.sub (blockSum_sq_ii x q (M + M) a b)
  convert h using 1
  funext t
  rw [blockSum_add]
  ring

private lemma saw_sub_on_gap {u v y : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1)
    (hgap : Int.fract y ∉ Set.Ioc u v) :
    saw (v - y) - saw (u - y) = -(v - u) := by
  let z := u + (1 - Int.fract (u - y))
  have hz : u < z := by dsimp [z]; linarith [Int.fract_lt_one (u - y)]
  have hf : Int.fract z = Int.fract y := by
    rw [show z = y + ((⌊u - y⌋ + 1 : ℤ) : ℝ) by
      simp only [z, Int.fract, Int.cast_add, Int.cast_one]; ring, Int.fract_add_intCast]
  have hlt : Int.fract (u - y) + (v - u) < 1 := by
    by_contra hh
    have hle : z ≤ v := by dsimp [z]; linarith
    have hz' : Int.fract z = z := Int.fract_eq_self.mpr ⟨by linarith, hle.trans_lt hv⟩
    exact hgap ⟨by linarith, by linarith⟩
  have hr : Int.fract (v - y) = Int.fract (u - y) + (v - u) := by
    have h₀ : 0 ≤ Int.fract (u - y) + (v - u) := by
      linarith [Int.fract_nonneg (u - y)]
    rw [show v - y = (Int.fract (u - y) + (v - u)) + (⌊u - y⌋ : ℝ) by
      simp only [Int.fract]; ring, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨h₀, hlt⟩]
  simp only [saw, hr]
  ring

/-- The difference between the two half-block sums has a lower bound in spatial mean square. -/
private lemma blockDifference_sq_lower (x : ℕ → ℝ) (q M : ℕ) (hM : 0 < M) :
    (M : ℝ) ^ 2 / 48 ≤ ∫ t in (0 : ℝ)..1, (blockSum x q M t - blockSum x (q + M) M t) ^ 2 := by
  classical
  let S := (range (2 * M - 1)).image (fun k => Int.fract (x (q + k)))
  have hS (t : ℝ) (ht : t ∈ S) : t ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨k, _, rfl⟩ := mem_image.mp ht
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  let f (t : ℝ) := blockSum x q M t - blockSum x (q + M) M t
  have hMf : (0 : ℝ) < M := by exact_mod_cast hM
  have hF (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hgap : ∀ t ∈ S, t ∉ Set.Ioo a b) :
      ∃ d, EqOn f (fun t => (M : ℝ) ^ 2 * t + d) (Set.Ioo a b) := by
    have hslope (u v : ℝ) (hu : u ∈ Set.Ioo a b) (hv : v ∈ Set.Ioo a b) (huv : u ≤ v) :
        f v - f u = (M : ℝ) ^ 2 * (v - u) := by
      have hfstep (k : ℕ) (hk : k < 2 * M - 1) :
          saw (v - x (q + k)) - saw (u - x (q + k)) = -(v - u) := by
        apply saw_sub_on_gap (ha.trans hu.1.le) huv (hv.2.trans_le hb)
        intro ht
        have hm : Int.fract (x (q + k)) ∈ S := mem_image.mpr ⟨k, mem_range.mpr hk, rfl⟩
        exact hgap _ hm ⟨hu.1.trans ht.1, ht.2.trans_lt hv.2⟩
      have hprefix (k : ℕ) (hk : k < 2 * M) :
          Kp (pref x (q + k)) v - Kp (pref x (q + k)) u =
            Kp (pref x q) v - Kp (pref x q) u - (k : ℝ) * (v - u) := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [← Nat.add_assoc q k 1, Kp_pref_succ, Kp_pref_succ, Nat.cast_add, Nat.cast_one]
          linarith [ih (by omega), hfstep k (by omega)]
      have hterm (k : ℕ) (hk : k ∈ range M) :
          (Kp (pref x (q + k)) v - Kp (pref x (q + k)) u) -
            (Kp (pref x ((q + M) + k)) v - Kp (pref x ((q + M) + k)) u) =
            (M : ℝ) * (v - u) := by
        have hk' := mem_range.mp hk
        rw [add_assoc, hprefix k (by omega), hprefix (M + k) (by omega), Nat.cast_add]
        ring
      dsimp only [f, blockSum]
      rw [sub_sub_sub_comm, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
      rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul]
      ring
    let u := (a + b) / 2
    have hu : u ∈ Set.Ioo a b := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
    refine ⟨f u - (M : ℝ) ^ 2 * u, ?_⟩
    intro v hv
    rcases le_total u v with h | h
    · linarith [hslope u v hu hv h]
    · linarith [hslope v u hv hu h]
  have h := integral_sq_ge_of_cuts S hS f ((M : ℝ) ^ 2) (blockDifference_sq_ii x q M) hF
  have hcard : S.card + 1 ≤ 2 * M := by
    have hle : S.card ≤ (range (2 * M - 1)).card := card_image_le
    rw [card_range] at hle
    omega
  have hc : (S.card : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast hcard
  have hcmp : (M : ℝ) ^ 2 / 48 ≤ ((M : ℝ) ^ 2) ^ 2 / (12 * ((S.card : ℝ) + 1) ^ 2) := by
    calc
      _ = ((M : ℝ) ^ 2) ^ 2 / (12 * (2 * (M : ℝ)) ^ 2) := by
        field_simp [hMf.ne']
        ring
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)
  exact hcmp.trans h

private noncomputable def windowEnergy (x : ℕ → ℝ) (q M : ℕ) : ℝ :=
  ∑ k ∈ range M, energy (pref x (q + k))

private lemma windowEnergy_add (x : ℕ → ℝ) (q M N : ℕ) :
    windowEnergy x q (M + N) = windowEnergy x q M + windowEnergy x (q + M) N := by
  simp only [windowEnergy, sum_range_add, add_assoc]

private lemma integral_block_parallelogram (x : ℕ → ℝ) (q M : ℕ)
    (hdiff : IntervalIntegrable (fun t => (blockSum x q M t - blockSum x (q + M) M t) ^ 2) volume 0 1) :
    (∫ t in (0 : ℝ)..1, blockSum x q (M + M) t ^ 2) +
      (∫ t in (0 : ℝ)..1, (blockSum x q M t - blockSum x (q + M) M t) ^ 2) =
      2 * ((∫ t in (0 : ℝ)..1, blockSum x q M t ^ 2) +
        (∫ t in (0 : ℝ)..1, blockSum x (q + M) M t ^ 2)) := by
  rw [← intervalIntegral.integral_add (blockSum_sq_ii x q (M + M) 0 1) hdiff,
    ← intervalIntegral.integral_add (blockSum_sq_ii x q M 0 1) (blockSum_sq_ii x (q + M) M 0 1),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [blockSum_add]
  ring

private lemma windowEnergy_dyadic_aux (x : ℕ → ℝ) (L q : ℕ) :
    2 / (2 : ℝ) ^ L * (∫ t in (0 : ℝ)..1, blockSum x q (2 ^ L) t ^ 2) +
      (2 : ℝ) ^ L * (L : ℝ) / 96 ≤ windowEnergy x q (2 ^ L) := by
  induction L generalizing q with
  | zero => simp [windowEnergy, blockSum, b2_energy_eq]
  | succ L ih =>
    let M : ℕ := 2 ^ L
    have hM : 0 < M := by dsimp [M]; positivity
    have hMf : (0 : ℝ) < M := by exact_mod_cast hM
    have hpre (s : ℕ) :
        2 / (M : ℝ) * (∫ t in (0 : ℝ)..1, blockSum x s M t ^ 2) +
          (M : ℝ) * (L : ℝ) / 96 ≤ windowEnergy x s M := by
      simpa only [M, Nat.cast_pow, Nat.cast_ofNat] using ih s
    have hPar := integral_block_parallelogram x q M (blockDifference_sq_ii x q M 0 1)
    have hDiff := blockDifference_sq_lower x q M hM
    have hpow : 2 ^ (L + 1) = M + M := by dsimp [M]; ring
    have hp : (2 : ℝ) ^ (L + 1) = 2 * (M : ℝ) := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) hpow
      push_cast at h
      linarith
    rw [hpow, hp, windowEnergy_add, Nat.cast_succ]
    have ha := hpre q
    have hb := hpre (q + M)
    apply (mul_le_mul_iff_right₀ hMf).mp
    have hf : 2 / (2 * (M : ℝ)) * (M : ℝ) = 1 := by field_simp
    have hg : (2 / (M : ℝ)) * (M : ℝ) = 2 := by field_simp
    have ha' := mul_le_mul_of_nonneg_right ha hMf.le
    have hb' := mul_le_mul_of_nonneg_right hb hMf.le
    rw [add_mul, mul_right_comm (2 / (M : ℝ)), hg] at ha' hb'
    have hcancel (K : ℝ) : (M : ℝ) * (2 / (2 * (M : ℝ)) * K) = K := by
      rw [← mul_assoc, mul_comm (M : ℝ), hf, one_mul]
    rw [mul_add, hcancel, mul_add]
    nlinarith only [hPar, hDiff, ha', hb']

/-- Every dyadic time window has mean energy at least `L / 96`, uniformly in its starting point. -/
theorem b2_energy_window_lower (x : ℕ → ℝ) (q L : ℕ) :
    (L : ℝ) / 96 ≤ (∑ k ∈ range (2 ^ L), energy (pref x (q + k))) / (2 : ℝ) ^ L := by
  have h := windowEnergy_dyadic_aux x L q
  have hi : 0 ≤ ∫ t in (0 : ℝ)..1, blockSum x q (2 ^ L) t ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => sq_nonneg _)
  apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ L)).mpr
  change _ ≤ windowEnergy x q (2 ^ L)
  nlinarith only [h, mul_nonneg (by positivity : 0 ≤ 2 / (2 : ℝ) ^ L) hi]

/-- Mean of normalized energies for `2 ^ L < n ≤ 2 ^ (L + 1)`. -/
noncomputable def energyShellMean (x : ℕ → ℝ) (L : ℕ) : ℝ :=
  (∑ k ∈ range (2 ^ L),
    energy (pref x (2 ^ L + 1 + k)) / Real.log ((2 ^ L + 1 + k : ℕ) : ℝ)) / (2 : ℝ) ^ L

/-- The lower-bound constant from the notes holds on every nontrivial dyadic shell. -/
theorem b2_energy_shell_mean_lower (x : ℕ → ℝ) {L : ℕ} (hL : 1 ≤ L) :
    49 / (23328 * Real.log 2) ≤ energyShellMean x L := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  let c : ℝ := ((L : ℝ) + 1) * Real.log 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hpos (n : ℕ) : 0 ≤ energy (pref x n) := by
    rw [b2_energy_eq]
    exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) (fun t _ => sq_nonneg _))
  have hb (k : ℕ) (hk : k ∈ range (2 ^ L)) :
      energy (pref x (2 ^ L + 1 + k)) / c ≤
        energy (pref x (2 ^ L + 1 + k)) / Real.log ((2 ^ L + 1 + k : ℕ) : ℝ) := by
    have hk' := mem_range.mp hk
    have hn : 1 < 2 ^ L + 1 + k := by
      have : 0 < (2 : ℕ) ^ L := by positivity
      omega
    have hn' : (1 : ℝ) < ((2 ^ L + 1 + k : ℕ) : ℝ) := by exact_mod_cast hn
    have hm : 2 ^ L + 1 + k ≤ 2 ^ (L + 1) := by rw [pow_succ]; omega
    have hm' : ((2 ^ L + 1 + k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast hm
    have hl := Real.log_le_log (by linarith) hm'
    have he : Real.log ((2 : ℝ) ^ (L + 1)) = c := by
      simp only [Real.log_pow, Nat.cast_add, Nat.cast_one, c]
    rw [he] at hl
    exact div_le_div_of_nonneg_left (hpos _) (Real.log_pos hn') hl
  have hs := sum_le_sum hb
  rw [← sum_div] at hs
  have h := b2_energy_window_lower x (2 ^ L + 1) L
  unfold energyShellMean
  calc
    _ ≤ (L : ℝ) / 96 / c := by
      dsimp [c]
      rw [le_div_iff₀ hc]
      have he : 49 / (23328 * Real.log 2) * (((L : ℝ) + 1) * Real.log 2) =
          (49 / 23328 : ℝ) * ((L : ℝ) + 1) := by field_simp [hlog.ne']
      rw [he]
      linarith
    _ ≤ (∑ k ∈ range (2 ^ L), energy (pref x (2 ^ L + 1 + k))) / (2 : ℝ) ^ L / c :=
      div_le_div_of_nonneg_right h hc.le
    _ = (∑ k ∈ range (2 ^ L), energy (pref x (2 ^ L + 1 + k))) / c / (2 : ℝ) ^ L :=
      div_right_comm ..
    _ ≤ _ := div_le_div_of_nonneg_right hs (by positivity)

/-- Universal lower bound for the limit inferior of the normalized shell means. -/
theorem b2_energy_shell_liminf_lower (x : ℕ → ℝ) :
    ((49 / (23328 * Real.log 2) : ℝ) : EReal) ≤
      Filter.liminf (fun L : ℕ => (energyShellMean x L : EReal)) atTop := by
  refine le_liminf_of_le (hf := ⟨⊤, fun _ _ => le_top⟩) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
  exact EReal.coe_le_coe_iff.mpr (b2_energy_shell_mean_lower x hL)

private lemma exists_energy_ratio_ge (x : ℕ → ℝ) {L : ℕ} (hL : 1 ≤ L) :
    ∃ k < 2 ^ L,
      49 / (23328 * Real.log 2) ≤
        energy (pref x (2 ^ L + 1 + k)) / Real.log ((2 ^ L + 1 + k : ℕ) : ℝ) := by
  by_contra h
  push Not at h
  have hn : 0 < 2 ^ L := by positivity
  have hlt := sum_lt_sum_of_nonempty (s := range (2 ^ L)) ⟨0, mem_range.mpr hn⟩
    (fun k hk => h k (mem_range.mp hk))
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hlt
  have hb := (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ L)).mp (b2_energy_shell_mean_lower x hL)
  linarith

/-- Universal pointwise limit-superior lower bound for the normalized energy. -/
theorem b2_energy_limsup_lower (x : ℕ → ℝ) :
    ((49 / (23328 * Real.log 2) : ℝ) : EReal) ≤
      Filter.limsup (fun n : ℕ => ((energy (pref x n) / Real.log (n : ℝ) : ℝ) : EReal)) atTop := by
  refine le_limsup_of_frequently_le ?_ ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  rw [frequently_atTop]
  intro q
  let L := q + 1
  obtain ⟨k, _, hk⟩ := exists_energy_ratio_ge x (L := L) (by dsimp [L]; omega)
  have hq : q ≤ 2 ^ L := (Nat.le_succ q).trans (Nat.lt_two_pow_self (n := L)).le
  exact ⟨2 ^ L + 1 + k, by omega, EReal.coe_le_coe_iff.mpr hk⟩

end GreedyDiscrepancy.Circle
