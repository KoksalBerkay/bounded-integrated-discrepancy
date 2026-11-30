import GreedyDiscrepancy.EnergySharp
import GreedyDiscrepancy.NonConvexRecord
import GreedyDiscrepancy.ConstQ1bScaleRegret

set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GreedyDiscrepancy.Circle

open Finset Fourier MeasureTheory Real

private noncomputable def secondDiff (xs : List ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  (N : ℝ) * (Qp xs (t + 1 / N) + Qp xs (t - 1 / N) - 2 * Qp xs t)

private noncomputable def bandFactor (s : ℝ) (k : ℕ) : ℝ :=
  2 * s * sinc (π * ((k : ℝ) + 1) * s) ^ 2

private lemma bandFactor_eq (k : ℕ) {N : ℕ} (hN : 0 < N) :
      -(N : ℝ) * (2 * cB2 k) * (2 * cos (om k * (1 / N)) - 2) / 2 =
        bandFactor (1 / N) k := by
    let X := π * ((k : ℝ) + 1)
    have hX : 0 < X := by dsimp [X]; positivity
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    have hm : om k * (1 / N) = 2 * (X * (1 / N)) := by unfold om X; ring
    rw [hm, two_cos_sub_two, bandFactor, ← show X = π * ((k : ℝ) + 1) from rfl,
      sinc_of_ne_zero (mul_pos hX (one_div_pos.mpr hn)).ne']
    unfold cB2 X
    field_simp [hX.ne', Real.pi_ne_zero]
    ring

private lemma secondDiff_eq_tser (xs : List ℝ) {N : ℕ} (hN : 0 < N) (t : ℝ) :
    secondDiff xs N t =
      tser (fun k => bandFactor (1 / N) k * CS k xs)
        (fun k => bandFactor (1 / N) k * SN k xs) t := by
  have hg : B2 = kser cB2 := funext (fun u => (kser_B2 u).symm)
  calc
    secondDiff xs N t = -(1 / 2 : ℝ) *
       ((N : ℝ) * (pot (kser cB2) xs (t + 1 / N) + pot (kser cB2) xs (t - 1 / N) -
            2 * pot (kser cB2) xs t)) := by rw [← hg]; unfold secondDiff Qp; ring
    _ = _ := by
      rw [D2_pot_kser summable_cB2]
      unfold tser
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      dsimp only
      rw [← bandFactor_eq k hN]
      ring

private lemma bandFactor_summable {N : ℕ} (hN : 0 < N) :
    Summable fun k => |bandFactor (1 / (N : ℝ)) k| := by
  let f (k : ℕ) := -(N : ℝ) * (2 * cB2 k) / 2
  have hf : Summable fun k => |f k| := by
    have he (k : ℕ) : |f k| = |(N : ℝ)| * |cB2 k| := by
      dsimp [f]
      rw [show -(N : ℝ) * (2 * cB2 k) / 2 = -(N : ℝ) * cB2 k by ring, abs_mul, abs_neg]
    simp_rw [he]
    exact summable_cB2.mul_left _
  have hw (k : ℕ) : |2 * cos (om k * (1 / (N : ℝ))) - 2| ≤ (4 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [neg_one_le_cos (om k * (1 / (N : ℝ))),
      cos_le_one (om k * (1 / (N : ℝ)))]
  refine (summable_mul_bdd hf hw).congr (fun k => congrArg abs ?_)
  dsimp [f]
  rw [← bandFactor_eq k hN]
  ring

private lemma tser_sq_integral {A B : ℕ → ℝ} (hA : Summable fun k => |A k|)
    (hB : Summable fun k => |B k|) :
    (∫ t in (0 : ℝ)..1, tser A B t ^ 2) = ∑' k, (A k ^ 2 + B k ^ 2) / 2 := by
  let F := tser A B
  let C := ∑' k, (|A k| + |B k|)
  have hF : Continuous F := tser_continuous hA hB
  have hbound (t : ℝ) : |F t| ≤ C := by
    unfold F tser
    have hnorm := norm_tsum_le_tsum_norm (f:=fun k => A k * cos (om k * t) + B k * sin (om k * t))
      (by simpa only [Real.norm_eq_abs] using (summable_term hA hB t).abs)
    rw [Real.norm_eq_abs] at hnorm
    simp only [Real.norm_eq_abs] at hnorm
    exact hnorm.trans
      (Summable.tsum_le_tsum (fun k => abs_term_le A B k t) ((summable_term hA hB t).abs) (hA.add hB))
  have he (t : ℝ) : F t ^ 2 =
      ∑' k, (A k * cos (om k * t) + B k * sin (om k * t)) * F t := by
    rw [tsum_mul_right, pow_two]
    rfl
  change (∫ t in (0 : ℝ)..1, F t ^ 2) = _
  simp_rw [he]
  rw [integral_tsum_bound (u:=fun k t => (A k * cos (om k * t) + B k * sin (om k * t)) * F t) (M:=fun k => (|A k| + |B k|) * C)
    (fun k => (cont_term A B k).mul hF) (fun k t => by
      rw [abs_mul]
      exact mul_le_mul (abs_term_le A B k t) (hbound t) (abs_nonneg _) (by positivity))
    ((hA.add hB).mul_right C)]
  apply tsum_congr
  intro k
  have hex (t : ℝ) :
      (A k * cos (om k * t) + B k * sin (om k * t)) * F t =
      A k * (F t * cos (om k * t)) + B k * (F t * sin (om k * t)) := by ring
  simp_rw [hex]
  rw [intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show F = tser A B from rfl, tser_coef_cos hA hB, tser_coef_sin hA hB]
  · ring
  · exact (show Continuous (fun t => A k * (F t * cos (om k * t))) by fun_prop).intervalIntegrable _ _
  · exact (show Continuous (fun t => B k * (F t * sin (om k * t))) by fun_prop).intervalIntegrable _ _

private lemma hScale_eq_secondDiff (xs : List ℝ) {N : ℕ} (hN : 0 < N) :
    hScale (1 / (N : ℝ)) xs = (∫ t in (0 : ℝ)..1, secondDiff xs N t ^ 2) / 2 := by
  have hS := bandFactor_summable hN
  have hA := summable_mul_bdd hS (fun k => abs_CS_le k xs)
  have hB := summable_mul_bdd hS (fun k => abs_SN_le k xs)
  simp_rw [secondDiff_eq_tser xs hN]
  rw [tser_sq_integral hA hB, ← tsum_div_const]
  unfold hScale
  apply tsum_congr
  intro k
  unfold tentW bandFactor
  ring

/-- A bound on every origin of a slope-jump mesh bounds the matched tent band. -/
theorem q1b_hScale_le_mesh {xs : List ℝ} {N : ℕ} (hN : 1 ≤ N) {U : ℝ}
    (hU : ∀ α : ℝ,
      (∑ i ∈ range N, Cover.tx (fun u => Qp xs (α + u)) N i ^ 2) / (2 * N) ≤ U) :
    hScale (1 / (N : ℝ)) xs ≤ U := by
  have hN' : 0 < N := by omega
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN'
  have hQ : Continuous (Qp xs) := by
    unfold Qp
    exact (pot_continuous B2_continuous xs).neg.div_const _
  have hi := integral_D2_sq_le hQ hN (S := 2 * (N : ℝ) * U) (fun α => by
    have h := (div_le_iff₀ (mul_pos (by norm_num) hNp)).mp (hU α)
    simpa only [add_comm, mul_comm U] using h)
  change (∫ t in (0 : ℝ)..1, secondDiff xs N t ^ 2) ≤ _ at hi
  rw [hScale_eq_secondDiff xs hN']
  have he : 2 * (N : ℝ) * U / N = 2 * U := by field_simp
  rw [he] at hi
  linarith only [hi]


private lemma secondDiff_continuous (xs : List ℝ) (N : ℕ) :
    Continuous (secondDiff xs N) := by
  have hQ : Continuous (Qp xs) := by
    unfold Qp
    exact (pot_continuous B2_continuous xs).neg.div_const _
  unfold secondDiff
  fun_prop

private lemma secondDiff_mean_zero (xs : List ℝ) {N : ℕ} (hN : 0 < N) :
    (∫ t in (0 : ℝ)..1, secondDiff xs N t) = 0 := by
  simp_rw [secondDiff_eq_tser xs hN]
  have hS := bandFactor_summable hN
  exact integral_tser_zero (summable_mul_bdd hS (fun k => abs_CS_le k xs))
    (summable_mul_bdd hS (fun k => abs_SN_le k xs))

private lemma secondDiff_cons (xs : List ℝ) (y : ℝ) (N : ℕ) (t : ℝ) :
    secondDiff (y :: xs) N t = secondDiff xs N t + secondDiff [y] N t := by
  simp only [secondDiff, Qp, pot_cons, pot_nil, add_zero]
  ring

private lemma secondDiff_upper {init xs : List ℝ} (hg : GreedyFrom B2 init xs)
    {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    secondDiff xs N t ≤ 2 + (init.length : ℝ) := by
  let s : ℝ := 1 / (N : ℝ)
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₂ : s ≤ 1 / 2 := (one_div_le_one_div_of_le (by norm_num) hNr)
  have hc := Qp_chordGap_log_uniform hg (a:=t-s) (t:=t) (b:=t+s)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show t - (t-s) = s by ring, show t+s-t = s by ring] at hc
  have hprofile : logChordProfile s s = s := by
    unfold logChordProfile
    rw [min_self, if_pos hs, show s+s=2*s by ring, div_self (by positivity), Real.log_one,
      add_zero, mul_one]
  rw [hprofile] at hc
  have he : chordGap (Qp xs) (t-s) t (t+s) =
      (Qp xs (t+s) + Qp xs (t-s) - 2 * Qp xs t) / 2 := by
    unfold chordGap
    rw [show t+s-t=s by ring, show t-(t-s)=s by ring, show t+s-(t-s)=2*s by ring]
    field_simp [hs.ne']
    ring
  rw [he] at hc
  have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ (2 : ℝ) * N by positivity)
  have hns : (N : ℝ) * s = 1 := by dsimp [s]; field_simp
  unfold secondDiff
  change (N : ℝ) * (Qp xs (t+s) + Qp xs (t-s) - 2 * Qp xs t) ≤ _
  nlinarith only [hm, hns, congrArg (fun z : ℝ => z * (init.length : ℝ)) hns]

private lemma single_add_nonneg (y t : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    0 ≤ secondDiff [y] N t + 1 / (N : ℝ) := by
  let s : ℝ := 1 / (N : ℝ)
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hs : 0 < s := by dsimp [s]; positivity
  have h := term_d2_ge (t-y) s hs (one_div_le_one_div_of_le (by norm_num) hNr)
  have ht : 0 ≤ (if Int.fract (t-y) ≤ s / 2 ∨ 1-s/2 ≤ Int.fract (t-y)
      then s/2 else 0) := by split_ifs <;> positivity
  have hm := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ N by positivity)
  have hmt := mul_nonneg (show (0:ℝ) ≤ N by positivity) ht
  have hns : (N : ℝ) * s = 1 := by dsimp [s]; field_simp
  change 0 ≤ secondDiff [y] N t + s
  simp only [secondDiff, Qp, pot_cons, pot_nil, add_zero]
  change 0 ≤ (N : ℝ) * (-B2 (t+s-y)/2 + -B2 (t-s-y)/2 - 2 * (-B2 (t-y)/2)) + s
  rw [show t+s-y=t-y+s by ring, show t-s-y=t-y-s by ring]
  nlinarith only [hm, hmt, congrArg (fun z : ℝ => z * s) hns]

private lemma hScale_empty (s : ℝ) : hScale s [] = 0 := by
  simp [hScale, CS, SN]

private lemma hScale_singleton (y : ℝ) {s : ℝ} (hs : 0 < s) (hs₂ : s ≤ 1 / 2) :
    hScale s [y] = s/3-s^2/2 := by
  let ys (i : ℕ) := List.replicate i y
  have hy (i : ℕ) : ys (i+1) = y :: ys i := List.replicate_succ
  have h := q1b_hScale_contact_window ys (fun _ => y) hy 0 1 hs hs₂
  simpa [ys, hScale_empty, q1bTentContact, q1bTentAverage, q1bShiftRegret, pot_nil] using h

/-- A single addition to a greedy prefix can increase the tent-band energy
by at most its self term plus the upper chord bound times the tent mass. -/
theorem q1b_hScale_cons_upper {init xs : List ℝ} (hg : GreedyFrom B2 init xs)
    (y : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    let s := 1 / (N : ℝ)
    hScale s (y :: xs) - hScale s xs ≤ (7/3 + (init.length : ℝ)) * s - s^2/2 := by
  dsimp only
  let s : ℝ := 1 / (N : ℝ)
  let Z := secondDiff xs N
  let V := secondDiff [y] N
  let C : ℝ := 2 + (init.length : ℝ)
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN' : 0 < N := by omega
  have hs : 0<s := by dsimp [s]; positivity
  have hs₂ : s ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hNr
  have hZ : Continuous Z := secondDiff_continuous _ _
  have hV : Continuous V := secondDiff_continuous _ _
  have hZ₀ : (∫ t in (0:ℝ)..1, Z t) = 0 := secondDiff_mean_zero _ hN'
  have hV₀ : (∫ t in (0:ℝ)..1, V t) = 0 := secondDiff_mean_zero _ hN'
  have hmul : (∫ t in (0:ℝ)..1, Z t * (V t+s)) ≤ ∫ t in (0:ℝ)..1, C*(V t+s) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((hZ.mul (hV.add continuous_const)).intervalIntegrable _ _)
      ((continuous_const.mul (hV.add continuous_const)).intervalIntegrable _ _)
    intro t _
    exact mul_le_mul_of_nonneg_right (secondDiff_upper hg hN t) (single_add_nonneg y t hN)
  have he (t : ℝ) : Z t * (V t + s) = Z t * V t + s * Z t := by ring
  have hcross : (∫ t in (0:ℝ)..1, Z t * V t) ≤ C*s := by
    simp_rw [he] at hmul
    rw [intervalIntegral.integral_add (f:=fun t => Z t*V t) (g:=fun t => s*Z t)
      ((hZ.mul hV).intervalIntegrable _ _)
      ((continuous_const.mul hZ).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hZ₀, mul_zero, add_zero,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add (f:=V) (g:=fun _ => s)
      (hV.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), hV₀, zero_add, intervalIntegral.integral_const] at hmul
    simpa using hmul
  have hexp (t : ℝ) : secondDiff (y :: xs) N t ^ 2 = Z t ^ 2 + V t ^ 2 + 2*(Z t*V t) := by
    rw [secondDiff_cons]
    change (Z t + V t)^2 = _
    ring
  have hsum : hScale s (y :: xs) = hScale s xs + hScale s [y] + ∫ t in (0:ℝ)..1, Z t*V t := by
    dsimp only [s]
    rw [hScale_eq_secondDiff _ hN', hScale_eq_secondDiff xs hN',
      hScale_eq_secondDiff [y] hN']
    simp_rw [hexp]
    rw [intervalIntegral.integral_add (f:=fun t => Z t^2+V t^2) (g:=fun t => 2*(Z t*V t))
      (((hZ.pow 2).add (hV.pow 2)).intervalIntegrable _ _)
      ((continuous_const.mul (hZ.mul hV)).intervalIntegrable _ _),
      intervalIntegral.integral_add (f:=fun t => Z t^2) (g:=fun t => V t^2)
      ((hZ.pow 2).intervalIntegrable _ _) ((hV.pow 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    change _ = (∫ t in (0:ℝ)..1, Z t ^2)/2 + (∫ t in (0:ℝ)..1, V t ^2)/2 + _
    ring
  rw [hScale_singleton y hs hs₂] at hsum
  change hScale s (y :: xs) - hScale s xs ≤ _
  dsimp only [C] at hcross
  linarith only [hsum, hcross]

/-- The youngest block's matched loss is controlled by the block length in units
of the reciprocal smoothing width. The initial list and ties are arbitrary. -/
theorem q1b_hScale_window_upper (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i + 1) = x i :: xs i)
    {init : List ℝ} (hg : ∀ i, GreedyFrom B2 init (xs i))
    (a M : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    let s := 1 / (N : ℝ)
    hScale s (xs (a + M)) - hScale s (xs a) ≤
      (M : ℝ) * ((7/3 + (init.length : ℝ)) * s - s^2/2) := by
  dsimp only
  induction M with
  | zero => simp
  | succ M ih =>
    rw [← Nat.add_assoc, hx, Nat.cast_succ, add_mul, one_mul]
    have h := q1b_hScale_cons_upper (hg (a + M)) (x (a + M)) hN
    dsimp only at h
    linarith only [ih, h]

theorem q1b_matched_contact_youngest (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i + 1) = x i :: xs i)
    {init : List ℝ} (hg : ∀ i, GreedyFrom B2 init (xs i))
    (a M : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    let s := 1 / (N : ℝ)
    (M:ℝ) * (s/3-s^2/2) / 2 + ∑ i ∈ range M,
      (q1bTentContact s (xs (a+i)) (x (a+i)) -
        q1bTentContact (2*s) (xs (a+i)) (x (a+i))) ≤
      (M:ℝ) * ((7/3 + (init.length : ℝ)) * s - s^2/2) / 2 := by
  let s := 1 / (N : ℝ)
  have hs : 0<s := by dsimp [s]; positivity
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hs₂ : s ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hNr
  have h := q1b_hScale_contact_window xs x hx a M hs hs₂
  have hu := q1b_hScale_window_upper xs x hx hg a M hN
  change hScale s (xs (a + M)) - hScale s (xs a) ≤
    (M : ℝ) * ((7/3 + (init.length : ℝ)) * s - s^2/2) at hu
  change (M:ℝ) * (s/3-s^2/2) / 2 + _ ≤ _
  rw [sum_sub_distrib] at h ⊢
  linarith only [h, hu]

/-- Short backwards averages can control peaks, with an explicit loss from the width
of the time window. -/
theorem q1b_hScale_le_backward_average (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i + 1) = x i :: xs i)
    {init : List ℝ} (hg : ∀ i, GreedyFrom B2 init (xs i))
    (a M : ℕ) (hM : 0 < M) {N : ℕ} (hN : 2 ≤ N) :
    let s := 1 / (N : ℝ)
    hScale s (xs (a+M)) ≤
      (∑ i ∈ range M, hScale s (xs (a+i))) / M + (7/3 + (init.length : ℝ)) * (M * s) := by
  let s := 1 / (N : ℝ)
  let U : ℝ := (7/3 + (init.length : ℝ)) * s
  have hs : 0 < s := by dsimp [s]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hi (i : ℕ) (hi : i ∈ range M) :
      hScale s (xs (a+M)) ≤ hScale s (xs (a+i)) + M * U := by
    have he : a+i+(M-i) = a+M := by have := mem_range.mp hi; omega
    have hl := q1b_hScale_window_upper xs x hx hg (a+i) (M-i) hN
    change hScale s (xs (a+i+(M-i))) - hScale s (xs (a+i)) ≤
      ((M-i:ℕ):ℝ) * (U - s^2/2) at hl
    rw [he] at hl
    have hMi : ((M-i:ℕ):ℝ) ≤ M := by exact_mod_cast Nat.sub_le M i
    have hstep := mul_le_mul_of_nonneg_left (sub_le_self U (by positivity : 0 ≤ s^2/2))
      (show 0 ≤ ((M-i:ℕ):ℝ) by positivity)
    linarith only [hl, hstep, mul_le_mul_of_nonneg_right hMi hU]
  have hsum := sum_le_sum hi
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  change hScale s (xs (a+M)) ≤ _ / M + (7/3 + (init.length : ℝ)) * (M * s)
  rw [← show (∑ i ∈ range M, hScale s (xs (a+i))) / (M : ℝ) + M * U =
    _ / M + (7/3 + (init.length : ℝ)) * (M * s) by dsimp [U]; ring,
    ← sub_le_iff_le_add]
  apply (le_div_iff₀ hMr).mpr
  nlinarith only [hsum]

private lemma dyScale_sum_sq (J L : ℕ) :
    ∑ j ∈ range L, dyScale (J+j)^2 ≤ (4/3:ℝ) * dyScale J^2 := by
  have hpow (j : ℕ) : dyScale (J+j)^2 = dyScale J^2 * (1/4:ℝ)^j := by
    unfold dyScale
    rw [show J+j+1=(J+1)+j by omega, pow_add]
    rw [← one_div_mul_one_div, mul_pow]
    congr 1
    rw [show (1 / (2^j:ℝ)) = (1/2:ℝ)^j by rw [div_pow, one_pow]]
    rw [← pow_mul, Nat.mul_comm j 2, pow_mul]
    norm_num
  have hsum : ∀ l : ℕ, ∑ j ∈ range l, (1/4:ℝ)^j = (4/3:ℝ)*(1-(1/4:ℝ)^l) := by
    intro l
    induction l with
    | zero => simp
    | succ l ih => rw [sum_range_succ, ih, pow_succ]; ring
  simp_rw [hpow, ← mul_sum, hsum L]
  have hn : 0 ≤ dyScale J ^ 2 * (1/4:ℝ)^L := by positivity
  nlinarith only [hn]

/-- Even the positive parts of recent matched losses are summable over a fine
dyadic strip when each temporal window is at most a common multiple of its width. -/
theorem q1b_hScale_recent_positive_sum (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i + 1) = x i :: xs i)
    {init : List ℝ} (hg : ∀ i, GreedyFrom B2 init (xs i))
    (a M : ℕ → ℕ) (J L : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hM : ∀ j<L, (M j:ℝ) ≤ D * dyScale (J+j)) :
    ∑ j ∈ range L, max 0
      ((hScale (dyScale (J+j)) (xs (a j+M j)) - hScale (dyScale (J+j)) (xs (a j)))/2) ≤
      (2/3:ℝ) * (7/3 + (init.length : ℝ)) * D * dyScale J^2 := by
  let C : ℝ := 7/3 + (init.length : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpoint (j : ℕ) (hj : j ∈ range L) :
      max 0 ((hScale (dyScale (J+j)) (xs (a j+M j)) -
          hScale (dyScale (J+j)) (xs (a j)))/2) ≤
        (C*D/2) * dyScale (J+j)^2 := by
    let s := dyScale (J+j)
    have hs : 0 ≤ s := by dsimp [s, dyScale]; positivity
    let N := 2^(J+j+1)
    have hN : 2 ≤ N := by
      have hp : 0 < (2:ℕ)^(J+j) := by positivity
      have h : 1 ≤ (2:ℕ)^(J+j) := by omega
      simpa only [N, pow_succ, one_mul] using Nat.mul_le_mul_right 2 h
    have hu := q1b_hScale_window_upper xs x hx hg (a j) (M j) hN
    dsimp only at hu
    have he : (1 / (N:ℝ)) = s := by simp [N, s, dyScale]
    rw [he] at hu
    change _ ≤ (M j : ℝ)*(C*s-s^2/2) at hu
    have h₁ := mul_le_mul_of_nonneg_left (sub_le_self (C*s) (by positivity : 0 ≤ s^2/2))
      (show (0:ℝ) ≤ M j by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (hM j (mem_range.mp hj)) (mul_nonneg hC hs)
    change (M j : ℝ)*(C*s) ≤ (D*s)*(C*s) at h₂
    change max 0 ((hScale s _ - hScale s _)/2) ≤ (C*D/2)*s^2
    exact max_le (by positivity) (by nlinarith only [hu,h₁,h₂])
  have hsum := sum_le_sum hpoint
  rw [← mul_sum] at hsum
  have hgain := mul_le_mul_of_nonneg_left (dyScale_sum_sq J L)
    (show 0 ≤ C*D/2 by positivity)
  exact hsum.trans (hgain.trans_eq (by dsimp [C]; ring))

private lemma hScale_uniform {init xs : List ℝ} (hg : GreedyFrom B2 init xs)
    {N : ℕ} (hN : 2 ≤ N) :
    hScale (1 / (N : ℝ)) xs ≤ 3/4 * (2 + (init.length : ℝ))^2 := by
  apply q1b_hScale_le_mesh (by omega : 1 ≤ N)
  intro α
  let B : ℝ := 2 + (init.length : ℝ)
  have hper (u : ℝ) : Qp xs (α+(u+1)) = Qp xs (α+u) := by
    rw [← add_assoc, Qp_per]
  have hQ : Cover.LogChordBound (fun u => Qp xs (α+u)) (1 / (N : ℝ)) B := by
    intro u v w hu hv hw
    have hpos : 0 < (1 : ℝ) / N := by positivity
    have hc := Qp_chordGap_log_uniform hg (a := α + u) (t := α + v) (b := α + w)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have he : B / 2 = 1 + (init.length : ℝ) / 2 := by dsimp [B]; ring
    simpa only [he, chordGap, add_sub_add_left_eq_sub] using hc
  have h := Cover.sum_sq_le_log hper hQ (by dsimp [B]; positivity) hN
  apply (div_le_iff₀ (show 0 < (2 : ℝ) * N by positivity)).mpr
  linarith only [h, show 3/4 * B^2 * (2*N) = (N:ℝ)*(3/2*B^2) by ring]

/-- Matching the two widths cancels their logarithmic endpoint terms. -/
theorem q1b_matched_contact_uniform (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i + 1) = x i :: xs i)
    {init : List ℝ} (hg : ∀ i, GreedyFrom B2 init (xs i))
    (a M : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    let s := 1 / (N : ℝ)
    |(M:ℝ) * (s/3-s^2/2) / 2 + ∑ i ∈ range M,
      (q1bTentContact s (xs (a+i)) (x (a+i)) -
        q1bTentContact (2*s) (xs (a+i)) (x (a+i)))| ≤
      3/8 * (2 + (init.length : ℝ))^2 := by
  let s := 1 / (N : ℝ)
  have hs : 0<s := by dsimp [s]; positivity
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hs₂ : s ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hNr
  have h := q1b_hScale_contact_window xs x hx a M hs hs₂
  have hsnonneg (i : ℕ) : 0 ≤ hScale s (xs i) :=
    tsum_nonneg (fun k => mul_nonneg (tentW_nonneg _ k) (by positivity))
  have h₁ := hScale_uniform (hg a) hN
  have h₂ := hScale_uniform (hg (a+M)) hN
  change |(M:ℝ) * (s/3-s^2/2) / 2 + _| ≤ _
  rw [sum_sub_distrib] at h ⊢
  exact abs_le.mpr ⟨by linarith only [h, h₁, hsnonneg (a+M)], by linarith only [h, h₂, hsnonneg a]⟩

/-- At the start of the history the seed contributes only a term linear in
the width, regardless of its locations and multiplicities. -/
theorem q1b_hScale_seed_le (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1) = x i :: xs i) (hg : ∀ i, IsStep B2 (xs i) (x i))
    {s : ℝ} (hs : 0 < s) (hs₂ : s ≤ 1/2) :
    hScale s (xs 0) ≤ (2/3:ℝ) * ((xs 0).length:ℝ)^2 * s := by
  have h := q1b_tentRoughEnergy_greedy_prefix xs x hx hg 0
    (show 0<2*s by positivity) (show 2*s≤1 by linarith)
  simp only [Nat.cast_zero, zero_add] at h
  rw [q1b_hScale_eq_tentRough_diff hs]
  have h₁ := q1b_tentRoughEnergy_nonneg hs (xs 0)
  have h₂ := mul_nonneg (sq_nonneg ((xs 0).length:ℝ)) (sq_nonneg (2*s))
  nlinarith only [h,h₁,h₂]

private lemma hScale_perm (s : ℝ) {ys zs : List ℝ} (h : ys.Perm zs) :
    hScale s ys = hScale s zs := by
  unfold hScale
  apply tsum_congr
  intro k
  have hc : CS k ys = CS k zs := (h.map _).sum_eq
  have hn : SN k ys = SN k zs := (h.map _).sum_eq
  rw [hc, hn]

/-- Reversing or otherwise permuting the block preserves the cumulative matched
loss whenever the two histories have the same initial and final lists up to permutation. -/
theorem q1b_matched_contact_perm (ys zs : ℕ → List ℝ) (y z : ℕ → ℝ)
    (hy : ∀ i, ys (i+1) = y i :: ys i) (hz : ∀ i, zs (i+1) = z i :: zs i)
    (a b M : ℕ) (h₁ : (ys a).Perm (zs b)) (h₂ : (ys (a+M)).Perm (zs (b+M)))
    {s : ℝ} (hs : 0 < s) (hs₂ : s ≤ 1/2) :
    (∑ i ∈ range M, (q1bTentContact s (ys (a+i)) (y (a+i)) -
        q1bTentContact (2*s) (ys (a+i)) (y (a+i)))) =
    ∑ i ∈ range M, (q1bTentContact s (zs (b+i)) (z (b+i)) -
        q1bTentContact (2*s) (zs (b+i)) (z (b+i))) := by
  have ha := q1b_hScale_contact_window ys y hy a M hs hs₂
  have hb := q1b_hScale_contact_window zs z hz b M hs hs₂
  rw [hScale_perm s h₁, hScale_perm s h₂] at ha
  simp only [sum_sub_distrib] at ha hb ⊢
  linarith only [ha,hb]

end GreedyDiscrepancy.Circle

#print axioms GreedyDiscrepancy.Circle.q1b_hScale_le_mesh
#print axioms GreedyDiscrepancy.Circle.q1b_matched_contact_youngest
#print axioms GreedyDiscrepancy.Circle.q1b_hScale_le_backward_average

#print axioms GreedyDiscrepancy.Circle.q1b_hScale_recent_positive_sum
#print axioms GreedyDiscrepancy.Circle.q1b_matched_contact_uniform
#print axioms GreedyDiscrepancy.Circle.q1b_hScale_seed_le
#print axioms GreedyDiscrepancy.Circle.q1b_matched_contact_perm
