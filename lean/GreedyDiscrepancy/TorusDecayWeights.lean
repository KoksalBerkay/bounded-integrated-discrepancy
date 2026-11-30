import GreedyDiscrepancy.TorusDecayChord

set_option warningAsError true

namespace GreedyDiscrepancy.Torus

open Function MeasureTheory
open scoped BigOperators

/-- Length of the interval at a given scale. -/
noncomputable def decayWidth (s : ℕ) : ℝ := (1 / 8) * (1 / 2)^s

lemma decayWidth_pos (s : ℕ) : 0 < decayWidth s := by unfold decayWidth; positivity

lemma decayWidth_le (s : ℕ) : decayWidth s ≤ 1 / 8 := by
  unfold decayWidth
  exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

lemma decayWidth_succ (s : ℕ) : decayWidth (s + 1) = decayWidth s / 2 := by
  unfold decayWidth
  rw [pow_succ]
  ring

/-- The interval quadratic normalized to have mean one. -/
noncomputable def decayRho (s : ℕ) (x : ℝ) : ℝ :=
  (6 / decayWidth s ^ 3) * arcBump (decayWidth s) x

lemma decayRho_continuous (s : ℕ) : Continuous (decayRho s) :=
  continuous_const.mul (arcBump_continuous _)

lemma decayRho_periodic (s : ℕ) : Periodic (decayRho s) 1 := by
  intro t
  simp only [decayRho, arcBump_periodic _ t]

lemma decayRho_nonneg (s : ℕ) (x : ℝ) : 0 ≤ decayRho s x := by
  unfold decayRho
  exact mul_nonneg (by positivity [decayWidth_pos s]) (arcBump_nonneg _ _)

lemma decayRho_mean (s : ℕ) : mean (decayRho s) = 1 := by
  have h := decayWidth_pos s
  unfold decayRho
  rw [mean_mul, arcBump_mean h (by linarith [decayWidth_le s])]
  field_simp

lemma decayRho_zero (s : ℕ) {x : ℝ} (hx : decayWidth s / 2 ≤ cdist x) :
    decayRho s x = 0 := by
  simp only [decayRho, arcBump_zero (decayWidth_pos s).le hx, mul_zero]

private noncomputable def decayWindow (L q x : ℝ) : ℝ :=
  max 0 (min 1 (7 - 2 * cdist (x - q) / L))

private lemma decayWindow_continuous (L q : ℝ) : Continuous (decayWindow L q) :=
  continuous_const.max (continuous_const.min
    (continuous_const.sub ((continuous_const.mul
      (cdist_continuous.comp (continuous_id.sub continuous_const))).div_const L)))

private lemma decayWindow_periodic (L q : ℝ) : Periodic (decayWindow L q) 1 := by
  intro t
  rw [decayWindow, show t + 1 - q = t - q + 1 by ring, cdist_periodic]
  rfl

private lemma decayWindow_bounds (L q x : ℝ) : 0 ≤ decayWindow L q x ∧ decayWindow L q x ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma decayWindow_one {L q x : ℝ} (hL : 0 < L) (hx : cdist (x - q) ≤ 3 * L) :
    decayWindow L q x = 1 := by
  have h : 2 * cdist (x - q) / L ≤ 6 := (div_le_iff₀ hL).mpr (by linarith)
  unfold decayWindow
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma decayWindow_zero {L q x : ℝ} (hL : 0 < L) (hx : (7 / 2) * L ≤ cdist (x - q)) :
    decayWindow L q x = 0 := by
  have h : 7 ≤ 2 * cdist (x - q) / L := (le_div_iff₀ hL).mpr (by linarith)
  unfold decayWindow
  rw [max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

private lemma window_conv_bounds (s : ℕ) (L q x : ℝ) :
    0 ≤ conv (decayRho s) (decayWindow L q) x ∧
      conv (decayRho s) (decayWindow L q) x ≤ 1 := by
  have hc : Continuous (fun t => decayRho s t * decayWindow L q (x - t)) :=
    (decayRho_continuous s).mul
    ((decayWindow_continuous L q).comp (continuous_const.sub continuous_id))
  constructor
  · rw [conv, ← mean_const 0]
    exact mean_mono continuous_const hc
      (fun t => mul_nonneg (decayRho_nonneg s t) (decayWindow_bounds _ _ _).1)
  · rw [conv, ← decayRho_mean s]
    exact mean_mono hc (decayRho_continuous s)
      (fun t => mul_le_of_le_one_right (decayRho_nonneg s t) (decayWindow_bounds _ _ _).2)

private lemma window_conv_one (s : ℕ) {L q x : ℝ} (hL : 0 < L)
    (hx : cdist (x - q) + decayWidth s / 2 ≤ 3 * L) :
    conv (decayRho s) (decayWindow L q) x = 1 := by
  rw [conv, ← decayRho_mean s]
  congr 1
  funext t
  by_cases ht : decayWidth s / 2 ≤ cdist t
  · rw [decayRho_zero s ht, zero_mul]
  have hc := cdist_add_le (x - q) (-t)
  rw [cdist_even, show x - q + -t = x - t - q by ring] at hc
  rw [decayWindow_one hL (by linarith [lt_of_not_ge ht] : cdist (x - t - q) ≤ 3 * L),
    mul_one]

private lemma window_conv_zero (s : ℕ) {L q x : ℝ} (hL : 0 < L)
    (hx : (7 / 2) * L + decayWidth s / 2 ≤ cdist (x - q)) :
    conv (decayRho s) (decayWindow L q) x = 0 := by
  rw [conv, ← mean_const 0]
  congr 1
  funext t
  by_cases ht : decayWidth s / 2 ≤ cdist t
  · rw [decayRho_zero s ht, zero_mul]
  have hc := cdist_add_le (x - t - q) t
  rw [show x - t - q + t = x - q by ring] at hc
  rw [decayWindow_zero hL (by linarith [lt_of_not_ge ht] :
    (7 / 2) * L ≤ cdist (x - t - q)), mul_zero]

private noncomputable def upperWindow (q : ℝ) (s : ℕ) : ℝ → ℝ :=
  conv (decayRho s) (decayWindow (decayWidth (s + 1)) q)

private noncomputable def lowerWindow (q : ℝ) (s : ℕ) : ℝ → ℝ :=
  conv (decayRho (s + 1)) (decayWindow (decayWidth (s + 1)) q)

/-- The unscaled weight for the interval centers at scale s and depth d. -/
noncomputable def decayWeight (q : ℝ) (d s : ℕ) (x : ℝ) : ℝ :=
  (match s with
    | 0 => 1
    | k + 1 => upperWindow q k x) -
  if s < d then lowerWindow q s x else 0

lemma decayWeight_continuous (q : ℝ) (d s : ℕ) : Continuous (decayWeight q d s) := by
  have hu (k : ℕ) : Continuous (upperWindow q k) :=
    conv_continuous (decayRho_continuous _) (decayWindow_continuous _ _)
  have hv (k : ℕ) : Continuous (lowerWindow q k) :=
    conv_continuous (decayRho_continuous _) (decayWindow_continuous _ _)
  unfold decayWeight
  split_ifs
  · cases s
    · exact continuous_const.sub (hv 0)
    · exact (hu _).sub (hv _)
  · cases s
    · exact (continuous_const : Continuous fun _ : ℝ => (1 : ℝ) - 0)
    · simpa only [sub_zero] using hu _

lemma decayWeight_periodic (q : ℝ) (d s : ℕ) : Periodic (decayWeight q d s) 1 := by
  have hu (k : ℕ) : Periodic (upperWindow q k) 1 :=
    conv_periodic _ (decayWindow_periodic _ _)
  have hv (k : ℕ) : Periodic (lowerWindow q k) 1 :=
    conv_periodic _ (decayWindow_periodic _ _)
  intro t
  unfold decayWeight
  split_ifs
  · cases s with
    | zero => rw [hv 0 t]
    | succ s =>
      change upperWindow q s (t + 1) - lowerWindow q (s + 1) (t + 1) = _
      rw [hu s t, hv (s + 1) t]
  · cases s with
    | zero => rfl
    | succ s =>
      change upperWindow q s (t + 1) - 0 = _
      rw [hu s t]

private lemma upperWindow_one (q x : ℝ) (s : ℕ)
    (hx : cdist (x - q) ≤ 2 * decayWidth (s + 1)) : upperWindow q s x = 1 := by
  apply window_conv_one s (decayWidth_pos _)
  linarith [decayWidth_succ s]

private lemma lowerWindow_zero (q x : ℝ) (s : ℕ)
    (hx : 2 * decayWidth s ≤ cdist (x - q)) : lowerWindow q s x = 0 := by
  apply window_conv_zero (s + 1) (decayWidth_pos _)
  linarith [decayWidth_succ s]

lemma decayWeight_bounds (q x : ℝ) (d s : ℕ) :
    0 ≤ decayWeight q d s x ∧ decayWeight q d s x ≤ 1 := by
  have hu (k : ℕ) : 0 ≤ upperWindow q k x ∧ upperWindow q k x ≤ 1 :=
    window_conv_bounds _ _ _ _
  have hv := window_conv_bounds (s + 1) (decayWidth (s + 1)) q x
  change 0 ≤ lowerWindow q s x ∧ lowerWindow q s x ≤ 1 at hv
  rcases s with _ | s
  · by_cases h : 0 < d
    · simp only [decayWeight, if_pos h]
      exact ⟨sub_nonneg.mpr hv.2, sub_le_self _ hv.1⟩
    · simp [decayWeight, h]
  · by_cases h : s + 1 < d
    · simp only [decayWeight, if_pos h]
      refine ⟨?_, (sub_le_self _ hv.1).trans (hu s).2⟩
      rcases le_total (cdist (x - q)) (2 * decayWidth (s + 1)) with hn | hn
      · rw [upperWindow_one q x s hn]
        exact sub_nonneg.mpr hv.2
      · rw [lowerWindow_zero q x (s + 1) hn, sub_zero]
        exact (hu s).1
    · simpa only [decayWeight, if_neg h, sub_zero] using hu s

lemma decayWeight_finest_one (q x : ℝ) (d : ℕ)
    (hx : cdist (x - q) ≤ 2 * decayWidth d) : decayWeight q d d x = 1 := by
  cases d with
  | zero => simp [decayWeight]
  | succ d =>
    simpa only [decayWeight, lt_irrefl, if_false, sub_zero] using upperWindow_one q x d hx

lemma decayWeight_zero (q x : ℝ) (d s : ℕ)
    (hx : (9 / 2) * decayWidth (s + 1) ≤ cdist (x - q)) :
    decayWeight q d (s + 1) x = 0 := by
  have hu : upperWindow q s x = 0 := by
    apply window_conv_zero s (decayWidth_pos _)
    linarith [decayWidth_succ s]
  have hv : lowerWindow q (s + 1) x = 0 :=
    lowerWindow_zero _ _ _ (by linarith [decayWidth_pos (s + 1)])
  simp [decayWeight, hu, hv]

private lemma windows_balance (q : ℝ) (s : ℕ) :
    conv (decayRho (s + 1)) (upperWindow q s) = conv (decayRho s) (lowerWindow q s) := by
  unfold upperWindow lowerWindow
  have hs := decayRho_continuous s
  have ht := decayRho_continuous (s + 1)
  have hw := decayWindow_continuous (decayWidth (s + 1)) q
  have ps := decayRho_periodic s
  have pt := decayRho_periodic (s + 1)
  have pw := decayWindow_periodic (decayWidth (s + 1)) q
  rw [← conv_assoc ht hs hw ps pw, conv_comm pt ps, conv_assoc hs ht hw pt pw]

private lemma conv_sub_right {a b c : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (x : ℝ) :
    conv a (fun t => b t - c t) x = conv a b x - conv a c x := by
  unfold conv
  simp_rw [mul_sub]
  exact mean_sub (ha.mul (hb.comp (continuous_const.sub continuous_id)))
    (ha.mul (hc.comp (continuous_const.sub continuous_id)))

/-- The normalized convolution of the interval quadratics and weights is constant. -/
theorem decayWeight_balance (q x : ℝ) (d : ℕ) :
    ∑ s ∈ Finset.range (d + 1), conv (decayRho s) (decayWeight q d s) x = 1 := by
  induction d with
  | zero =>
    simpa [decayWeight, conv] using decayRho_mean 0
  | succ d ih =>
    rw [Finset.sum_range_succ] at ih
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsame : ∑ s ∈ Finset.range d, conv (decayRho s) (decayWeight q (d + 1) s) x =
        ∑ s ∈ Finset.range d, conv (decayRho s) (decayWeight q d s) x := by
      apply Finset.sum_congr rfl
      intro s hs
      have h := Finset.mem_range.mp hs
      rw [show decayWeight q (d + 1) s = decayWeight q d s by
        funext t
        simp only [decayWeight, if_pos h, if_pos (h.trans (Nat.lt_succ_self d))]]
    have hd : decayWeight q (d + 1) d = fun t => decayWeight q d d t - lowerWindow q d t := by
      funext t
      simp only [decayWeight, lt_irrefl, if_false, if_pos (Nat.lt_succ_self d), sub_zero]
    have hdd : decayWeight q (d + 1) (d + 1) = upperWindow q d := by
      funext t
      simp only [decayWeight, lt_irrefl, if_false, sub_zero]
    have hc : Continuous (lowerWindow q d) :=
      conv_continuous (decayRho_continuous _) (decayWindow_continuous _ _)
    rw [hsame, hd, hdd, conv_sub_right (decayRho_continuous d) (decayWeight_continuous q d d)
      hc, windows_balance]
    linarith

end GreedyDiscrepancy.Torus
