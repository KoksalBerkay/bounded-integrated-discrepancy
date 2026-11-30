import GreedyDiscrepancy.EnergyDecayGrid

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open MeasureTheory Finset

/-- Squared discrepancy distance in the same units as the Bernoulli energy. -/
noncomputable def couplingEnergy (xs ys : List ℝ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..1, (Kp xs t - Kp ys t) ^ 2

private lemma integral_saw_Kp_eq_pot (a : ℝ) (xs : List ℝ) :
    (∫ t in (0 : ℝ)..1, saw (t - a) * Kp xs t) = pot B2 xs a / 2 := by
  rw [integral_saw_Kp, sum_map_half]
  rfl

private lemma coupling_ii (xs ys : List ℝ) :
    IntervalIntegrable (fun t => (Kp xs t - Kp ys t) ^ 2) volume 0 1 := by
  refine ii_of_bound (((Kp_meas xs).sub (Kp_meas ys)).pow_const 2)
    ((xs.length / 2 + ys.length / 2 : ℝ) ^ 2) (fun t => ?_) 0 1
  simp only [abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  exact (abs_sub _ _).trans (add_le_add (abs_Kp_le xs t) (abs_Kp_le ys t))

private lemma saw_Kp_ii (a : ℝ) (xs : List ℝ) :
    IntervalIntegrable (fun t => saw (t - a) * Kp xs t) volume 0 1 := by
  refine ii_of_bound ((saw_meas.comp (measurable_id.sub_const a)).mul (Kp_meas xs))
    ((xs.length : ℝ) / 4) (fun t => ?_) 0 1
  change |saw (t - a) * Kp xs t| ≤ (xs.length : ℝ) / 4
  rw [abs_mul]
  calc
    _ ≤ (1 / 2) * ((xs.length : ℝ) / 2) :=
      mul_le_mul (abs_saw_le _) (abs_Kp_le xs t) (abs_nonneg _) (by norm_num)
    _ = _ := by ring

private lemma saw_diff_sq_ii (a b : ℝ) :
    IntervalIntegrable (fun t => (saw (t - a) - saw (t - b)) ^ 2) volume 0 1 := by
  refine ii_of_bound (((saw_meas.comp (measurable_id.sub_const a)).sub
    (saw_meas.comp (measurable_id.sub_const b))).pow_const 2) 1 (fun t => ?_) 0 1
  change |(saw (t - a) - saw (t - b)) ^ 2| ≤ 1
  rw [abs_pow]
  have h := (abs_sub (saw (t - a)) (saw (t - b))).trans
    (add_le_add (abs_saw_le (t - a)) (abs_saw_le (t - b)))
  nlinarith [abs_nonneg (saw (t - a) - saw (t - b))]

private lemma integral_saw_diff_sq (a b : ℝ) :
    (∫ t in (0 : ℝ)..1, (saw (t - a) - saw (t - b)) ^ 2) = 1 / 6 - B2 (a - b) := by
  have heq : (fun t => (saw (t - a) - saw (t - b)) ^ 2) =
      fun t => saw (t - a) * saw (t - a) + saw (t - b) * saw (t - b)
            - 2 * (saw (t - a) * saw (t - b)) := by
    funext t
    ring
  rw [heq, intervalIntegral.integral_sub ((ii_saw_prod a a 0 1).add (ii_saw_prod b b 0 1))
    ((ii_saw_prod a b 0 1).const_mul _),
    intervalIntegral.integral_add (ii_saw_prod a a 0 1) (ii_saw_prod b b 0 1),
    intervalIntegral.integral_const_mul, integral_saw_pair, integral_saw_pair, integral_saw_pair]
  norm_num [B2, sub_self]
  ring

/-- Exact squared discrepancy update, retaining both crossed potential comparisons. -/
theorem couplingEnergy_step_eq (xs ys : List ℝ) (a b : ℝ) :
    couplingEnergy (a :: xs) (b :: ys) = couplingEnergy xs ys +
      2 * Int.fract (a - b) * (1 - Int.fract (a - b)) -
      2 * ((pot B2 xs b - pot B2 xs a) + (pot B2 ys a - pot B2 ys b)) := by
  have hmul : IntervalIntegrable
      (fun t => (saw (t - a) - saw (t - b)) * (Kp xs t - Kp ys t)) volume 0 1 := by
    convert (((saw_Kp_ii a xs).sub (saw_Kp_ii a ys)).sub
      ((saw_Kp_ii b xs).sub (saw_Kp_ii b ys))) using 2
    ring
  have hcross :
      (∫ t in (0 : ℝ)..1, (saw (t - a) - saw (t - b)) * (Kp xs t - Kp ys t)) =
        - ((pot B2 xs b - pot B2 xs a) + (pot B2 ys a - pot B2 ys b)) / 2 := by
    have heq : (fun t => (saw (t - a) - saw (t - b)) * (Kp xs t - Kp ys t)) =
        fun t => (saw (t - a) * Kp xs t - saw (t - a) * Kp ys t) -
                 (saw (t - b) * Kp xs t - saw (t - b) * Kp ys t) := by
      funext t
      ring
    rw [heq, intervalIntegral.integral_sub ((saw_Kp_ii a xs).sub (saw_Kp_ii a ys))
      ((saw_Kp_ii b xs).sub (saw_Kp_ii b ys)),
      intervalIntegral.integral_sub (saw_Kp_ii a xs) (saw_Kp_ii a ys),
      intervalIntegral.integral_sub (saw_Kp_ii b xs) (saw_Kp_ii b ys),
      integral_saw_Kp_eq_pot, integral_saw_Kp_eq_pot, integral_saw_Kp_eq_pot, integral_saw_Kp_eq_pot]
    ring
  have heq : (fun t => (Kp (a :: xs) t - Kp (b :: ys) t) ^ 2) =
      fun t => ((Kp xs t - Kp ys t) ^ 2 +
        2 * ((saw (t - a) - saw (t - b)) * (Kp xs t - Kp ys t))) +
        (saw (t - a) - saw (t - b)) ^ 2 := by
    funext t
    change ((saw (t - a) + Kp xs t) - (saw (t - b) + Kp ys t)) ^ 2 = _
    ring
  unfold couplingEnergy
  rw [heq, intervalIntegral.integral_add ((coupling_ii xs ys).add (hmul.const_mul _))
    (saw_diff_sq_ii a b), intervalIntegral.integral_add (coupling_ii xs ys) (hmul.const_mul _),
    intervalIntegral.integral_const_mul, integral_saw_diff_sq, hcross]
  unfold B2
  ring

/-- Comparing the two greedy minimizers makes the mixed term nonpositive. -/
theorem couplingEnergy_step_le {xs ys : List ℝ} {a b : ℝ}
    (ha : IsStep B2 xs a) (hb : IsStep B2 ys b) :
    couplingEnergy (a :: xs) (b :: ys) ≤ couplingEnergy xs ys +
      2 * Int.fract (a - b) * (1 - Int.fract (a - b)) := by
  rw [couplingEnergy_step_eq]
  linarith only [ha b, hb a]

/-- Cumulative cost for a chronological coupling of two greedy continuations. -/
theorem couplingEnergy_le_sum
    (xs ys : ℕ → List ℝ) (a b : ℕ → ℝ)
    (hxs : ∀ i, xs (i + 1) = a i :: xs i) (hys : ∀ i, ys (i + 1) = b i :: ys i)
    (ha : ∀ i, IsStep B2 (xs i) (a i)) (hb : ∀ i, IsStep B2 (ys i) (b i)) (n : ℕ) :
    couplingEnergy (xs n) (ys n) ≤ couplingEnergy (xs 0) (ys 0) +
      ∑ i ∈ range n, 2 * Int.fract (a i - b i) * (1 - Int.fract (a i - b i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hxs, hys, sum_range_succ, ← add_assoc]
    exact (couplingEnergy_step_le (ha n) (hb n)).trans (add_le_add_left ih _)

/-- A weighted comparison between the energy of a list and the energy of a reference list. -/
theorem energy_le_couplingEnergy (xs ys : List ℝ) {eta : ℝ} (heta : 0 < eta) :
    energy xs ≤ (1 + eta) * energy ys + (1 + 1 / eta) * couplingEnergy xs ys := by
  have hpoint (t : ℝ) : Kp xs t ^ 2 ≤ (1 + eta) * Kp ys t ^ 2 +
        (1 + 1 / eta) * (Kp xs t - Kp ys t) ^ 2 := by
    apply (mul_le_mul_iff_right₀ heta).mp
    have he : ((1 + 1 / eta) * (Kp xs t - Kp ys t) ^ 2) * eta =
        (eta + 1) * (Kp xs t - Kp ys t) ^ 2 := by
      field_simp
    rw [mul_add, mul_comm eta ((1 + 1 / eta) * (Kp xs t - Kp ys t) ^ 2), he]
    nlinarith only [sq_nonneg (eta * Kp ys t - (Kp xs t - Kp ys t))]
  rw [b2_energy_eq xs, b2_energy_eq ys, couplingEnergy]
  have hsquare (zs : List ℝ) :
      IntervalIntegrable (fun t => Kp zs t ^ 2) volume 0 1 := by
    refine ii_of_bound ((Kp_meas zs).pow_const 2) (((zs.length : ℝ) / 2) ^ 2) (fun t => ?_) 0 1
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_Kp_le zs t) _
  have hm := intervalIntegral.integral_mono_on zero_le_one (hsquare xs)
    (((hsquare ys).const_mul (1 + eta)).add ((coupling_ii xs ys).const_mul (1 + 1 / eta)))
    (fun t _ => hpoint t)
  rw [intervalIntegral.integral_add ((hsquare ys).const_mul (1 + eta))
    ((coupling_ii xs ys).const_mul (1 + 1 / eta)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
  linarith only [hm]

/-- A finite comparison to any one-start reference with one subsequent move per step. -/
theorem energy_le_binary_of_coupled
    (xs ys : ℕ → List ℝ) (a b : ℕ → ℝ)
    (hxs : ∀ i, xs (i + 1) = a i :: xs i) (hys : ∀ i, ys (i + 1) = b i :: ys i)
    (ha : ∀ i, IsStep B2 (xs i) (a i)) (hb : ∀ i, IsStep B2 (ys i) (b i))
    (hy0 : GreedyFrom B2 [] (ys 0)) (n : ℕ) {eta : ℝ} (heta : 0 < eta) :
    energy (xs n) ≤ (1 + eta) * e ((ys 0).length + n) +
      (1 + 1 / eta) * (couplingEnergy (xs 0) (ys 0) +
        ∑ i ∈ range n, 2 * Int.fract (a i - b i) * (1 - Int.fract (a i - b i))) := by
  have hy (i : ℕ) : GreedyFrom B2 [] (ys i) := by
    induction i with
    | zero => exact hy0
    | succ i ih => rw [hys]; exact ih.step (hb i)
  have hlen (i : ℕ) : (ys i).length = (ys 0).length + i := by
    induction i with
    | zero => simp
    | succ i ih => rw [hys, List.length_cons, ih, Nat.add_assoc]
  have h := energy_le_couplingEnergy (xs n) (ys n) heta
  rw [oneSeed_energy (hy n), hlen] at h
  refine h.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (couplingEnergy_le_sum xs ys a b hxs hys ha hb n) ?_) _)
  exact (by positivity : 0 ≤ 1 + 1 / eta)

open Filter in
/-- Sublogarithmic chronological coupling cost transfers the sharp binary upper
coefficient. The two paths are compared at equal prefix lengths. -/
theorem energy_limsup_le_of_binary_coupled
    (xs ys : ℕ → List ℝ) (a b : ℕ → ℝ)
    (hxs : ∀ i, xs (i+1) = a i :: xs i) (hys : ∀ i, ys (i+1) = b i :: ys i)
    (ha : ∀ i, IsStep B2 (xs i) (a i)) (hb : ∀ i, IsStep B2 (ys i) (b i))
    (hlen : (xs 0).length = (ys 0).length) (hy0 : GreedyFrom B2 [] (ys 0))
    (hbudget : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ range n, 2 * Int.fract (a i-b i) * (1-Int.fract (a i-b i))) ≤
        δ * Real.logb 2 (↑((ys 0).length+n) : ℝ)) :
    Filter.limsup (fun n : ℕ => energy (xs n) / Real.logb 2 ((xs n).length : ℝ)) atTop
      ≤ 1/18 := by
  let L (n : ℕ) := Real.logb 2 (↑((ys 0).length+n) : ℝ)
  have hl (i : ℕ) : (xs i).length = (ys 0).length+i := by
    induction i with
    | zero => simpa using hlen
    | succ i ih => rw [hxs, List.length_cons, ih]; omega
  have hL (n : ℕ) : Real.logb 2 ((xs n).length : ℝ) = L n := by rw [hl]
  have hLinf : Tendsto L atTop atTop := by
    apply (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
    have hidx : Tendsto (fun n : ℕ => (ys 0).length+n) atTop atTop :=
      (tendsto_add_atTop_nat (ys 0).length).congr fun n => Nat.add_comm n (ys 0).length
    exact tendsto_natCast_atTop_atTop.comp hidx
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let c := 1+1/ε
  let C := (1+ε)*(2/9) + c*couplingEnergy (xs 0) (ys 0)
  have hc : 0 < c := by dsimp [c]; positivity
  have hδε : 0 < ε/(4*c) := by positivity
  apply limsup_le_of_le
  · refine isCoboundedUnder_le_of_le atTop (x := 0) fun n => ?_
    apply div_nonneg
    · rw [b2_energy_eq]
      exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one
        (fun t _ => sq_nonneg (Kp (xs n) t)))
    · by_cases hn : (xs n).length = 0
      · simp [hn]
      · exact Real.logb_nonneg (by norm_num) (by
          exact_mod_cast (show 1 ≤ (xs n).length by omega))
  · filter_upwards [hbudget _ hδε, tendsto_atTop.1 hLinf (max 1 (4*C/ε)),
      (eventually_ge_atTop 1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n)] with n hcost hlarge hn
    have hpos : 0 < L n := zero_lt_one.trans_le ((le_max_left _ _).trans hlarge)
    have hC : C ≤ (ε/4)*L n := by
      have hh := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hlarge)
      nlinarith only [hh]
    have hcoef : c*(ε/(4*c)) = ε/4 := by field_simp
    have hcost' := mul_le_mul_of_nonneg_left hcost hc.le
    change _ ≤ c*((ε/(4*c))*L n) at hcost'
    rw [← mul_assoc, hcoef] at hcost'
    have he := energy_le_binary_of_coupled xs ys a b hxs hys ha hb hy0 n hε
    have he' := mul_le_mul_of_nonneg_left (e_upper ((ys 0).length+n) (by omega))
      (show 0 ≤ 1+ε by positivity)
    change (1+ε)*e ((ys 0).length+n) ≤ (1+ε)*(L n / 18 + 2/9) at he'
    rw [hL, div_le_iff₀ hpos]
    have hεL : 0 ≤ ε*L n := mul_nonneg hε.le hpos.le
    dsimp only [C, c] at hC hcost'
    nlinarith only [he, he', hC, hcost', hεL]

private lemma exists_lift_le_coupling_cost (t : ℝ) :
    ∃ k : ℤ, |t - k| ≤ 2*Int.fract t*(1-Int.fract t) := by
  have hz := Int.fract_add_floor t
  have h0 := Int.fract_nonneg t
  have h1 := (Int.fract_lt_one t).le
  by_cases h : Int.fract t ≤ 1/2
  · refine ⟨⌊t⌋, ?_⟩
    rw [show t - (⌊t⌋ : ℝ) = Int.fract t by linarith, abs_of_nonneg h0]
    nlinarith only [mul_nonneg h0 (show 0 ≤ 1-2*Int.fract t by linarith)]
  · refine ⟨⌊t⌋+1, ?_⟩
    rw [Int.cast_add, Int.cast_one,
      show t - ((⌊t⌋ : ℝ)+1) = Int.fract t-1 by linarith,
      abs_of_nonpos (by linarith)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1)
      (show 0 ≤ 2*Int.fract t-1 by linarith)]

private lemma centered_fract_le_lift (t : ℝ) (k : ℤ) :
    |Int.fract t-1/2| ≤ |t-1/2-k| := by
  have h0 := Int.fract_nonneg t
  have h1 := (Int.fract_lt_one t).le
  have hbound : |Int.fract t-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hf := Int.fract_add_floor t
  rcases lt_trichotomy k ⌊t⌋ with h | h | h
  · have hj : (k : ℝ)+1 ≤ (⌊t⌋ : ℝ) := by
      exact_mod_cast (show k+1 ≤ ⌊t⌋ by omega)
    exact hbound.trans ((show (1/2 : ℝ) ≤ t-1/2-k by linarith).trans (le_abs_self _))
  · subst k
    rw [show t-1/2-(⌊t⌋ : ℝ) = Int.fract t-1/2 by linarith]
  · have hj : (⌊t⌋ : ℝ)+1 ≤ (k : ℝ) := by
      exact_mod_cast (show ⌊t⌋+1 ≤ k by omega)
    exact hbound.trans ((show (1/2 : ℝ) ≤ -(t-1/2-k) by linarith).trans (neg_le_abs _))

/-- Any chronological match to an antipodal reference pair pays at least the
actual pair's deviation from the antipode in total coupling cost. -/
theorem antipode_error_le_coupling_cost (a a' b b' : ℝ)
    (hb : Int.fract (b'-b)=1/2) :
    |Int.fract (a'-a)-1/2| ≤
      2*Int.fract (a-b)*(1-Int.fract (a-b)) +
      2*Int.fract (a'-b')*(1-Int.fract (a'-b')) := by
  obtain ⟨k,hk⟩ := exists_lift_le_coupling_cost (a-b)
  obtain ⟨j,hj⟩ := exists_lift_le_coupling_cost (a'-b')
  have h := Int.fract_add_floor (b'-b)
  rw [hb] at h
  refine (centered_fract_le_lift (a'-a) (j-k+⌊b'-b⌋)).trans ?_
  push_cast
  rw [show a'-a-1/2-((j:ℝ)-k+(⌊b'-b⌋:ℝ)) =
      (a'-b'-(j:ℝ))-(a-b-(k:ℝ)) by linarith]
  exact (abs_sub _ _).trans (by linarith only [hk,hj])

/-- Two exact greedy moves cannot be too close to an antipodal pair without
being antipodal.  The comparison is with the antipode of the first move. -/
theorem halfTurn_lock_of_small_potential_gap {xs : List ℝ} {a b : ℝ}
    (ha : IsStep B2 xs a) (hb : IsStep B2 (a :: xs) b)
    (he : Even xs.length)
    (hgap : pot B2 xs (a + 1 / 2) - pot B2 xs a <
      1 / ((xs.length : ℝ) + 1) ^ 2) :
    Int.fract (b - a) = 1 / 2 := by
  let N : ℝ := (xs.length : ℝ) + 1
  let d := Int.fract (b - a) - 1 / 2
  have hN : 0 < N := by dsimp [N]; positivity
  have hmin := hb (a + 1 / 2)
  rw [pot_cons, pot_cons, show a + 1 / 2 - a = 1 / 2 by ring] at hmin
  have hhalf : B2 (1 / 2) = -1 / 12 := by
    rw [B2_eq_on (by norm_num) (by norm_num)]
    norm_num
  rw [hhalf, show B2 (b - a) = d ^ 2 - 1 / 12 by unfold B2 d; ring] at hmin
  have hd : d ^ 2 < 1 / N ^ 2 := by linarith [ha b]
  have hn : Int.fract (N * (b - a)) = 1 / 2 := b2_consecutive_stationarity ha hb
  obtain ⟨k, hk⟩ := he
  have hk' : (xs.length : ℝ) = 2 * (k : ℝ) := by
    exact_mod_cast (show xs.length = 2 * k by omega)
  have hNd : N * d =
      (((⌊N * (b - a)⌋ - (xs.length + 1 : ℕ) * ⌊b - a⌋ - (k : ℤ)) : ℤ) : ℝ) := by
    have h₁ := Int.fract_add_floor (b - a)
    have h₂ := Int.fract_add_floor (N * (b - a))
    rw [hn] at h₂
    push_cast
    dsimp [d]
    change N * (Int.fract (b - a) - 1 / 2) = _
    rw [show (xs.length : ℝ) + 1 = N by rfl]
    have hN2 : N / 2 = k + (1 / 2 : ℝ) := by dsimp [N]; linarith
    nlinarith only [h₁, h₂, hN2, congrArg (fun u : ℝ => N * u) h₁]
  have habs : (N * d) ^ 2 < 1 := by
    have hh := (lt_div_iff₀ (show 0 < N ^ 2 by positivity)).mp hd
    nlinarith only [hh]
  set z : ℤ := ⌊N * (b - a)⌋ - (xs.length + 1 : ℕ) * ⌊b - a⌋ - (k : ℤ) with hz
  rw [hNd] at habs
  have hzp : (z : ℝ) < 1 := by nlinarith
  have hzn : (-1 : ℝ) < z := by nlinarith
  have hzp' : z < 1 := by exact_mod_cast hzp
  have hzn' : -1 < z := by exact_mod_cast hzn
  have hz0 : z = 0 := by omega
  rw [hz0, Int.cast_zero] at hNd
  have hd0 : d = 0 := (mul_eq_zero.mp hNd).resolve_left hN.ne'
  dsimp [d] at hd0
  linarith only [hd0]

/-- The half-turn defect of a finite potential. -/
noncomputable def halfTurnGap (xs : List ℝ) (t : ℝ) : ℝ :=
  pot B2 xs (t + 1/2) - pot B2 xs t

private lemma halfTurnGap_cons_antipodes {xs : List ℝ} {a b : ℝ}
    (hab : Int.fract (b-a) = 1/2) (t : ℝ) :
    halfTurnGap (b :: a :: xs) t = halfTurnGap xs t := by
  have hab' := Int.fract_add_floor (b-a)
  rw [hab] at hab'
  have he (u : ℝ) : B2 (u-b) = B2 (u-a+1/2) := by
    rw [show u-b = (u-a+1/2)+((-⌊b-a⌋-1 : ℤ) : ℝ) by push_cast; linarith,
      B2_kernel.int_shift]
  simp only [halfTurnGap, pot_cons, he]
  rw [show t+1/2-a+1/2 = (t-a)+1 by ring, B2_add_one, show t+1/2-a=t-a+1/2 by ring]
  ring

/-- A small uniform half-turn defect forces an entire block of exact pairs.
The threshold is valid throughout the block because each pair preserves the defect. -/
theorem halfTurn_lock_block
    (xs : ℕ → List ℝ) (a b : ℕ → ℝ)
    (hxs : ∀ i, xs (i+1) = b i :: a i :: xs i)
    (ha : ∀ i, IsStep B2 (xs i) (a i)) (hb : ∀ i, IsStep B2 (a i :: xs i) (b i))
    (he : Even (xs 0).length) {delta : ℝ}
    (hgap : ∀ t, halfTurnGap (xs 0) t ≤ delta)
    (L : ℕ) (hsmall : delta < 1 / ((xs 0).length + 2*(L : ℝ) + 1)^2) :
    (∀ i < L, Int.fract (b i - a i) = 1/2) ∧
    (∀ t, halfTurnGap (xs L) t = halfTurnGap (xs 0) t) := by
  have hlen (i : ℕ) : (xs i).length = (xs 0).length + 2*i := by
    induction i with
    | zero => simp
    | succ i ih => rw [hxs, List.length_cons, List.length_cons, ih]; omega
  induction L with
  | zero => simp
  | succ L ih =>
    have hden : 0 < ((xs 0).length : ℝ) + 2*(L : ℝ) + 1 := by positivity
    have hden' : ((xs 0).length : ℝ) + 2*(L : ℝ) + 1 ≤
        (xs 0).length + 2*((L+1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    have hsmall' := hsmall.trans_le (one_div_le_one_div_of_le
      (by positivity : 0 < (((xs 0).length : ℝ) + 2*(L : ℝ) + 1)^2)
      (pow_le_pow_left₀ hden.le hden' 2))
    obtain ⟨hpairs,hgapL⟩ := ih hsmall'
    have heven : Even (xs L).length := by
      obtain ⟨k, hk⟩ := he
      exact ⟨k+L, by rw [hlen, hk]; omega⟩
    have hactual : halfTurnGap (xs L) (a L) < 1 / ((xs L).length + (1 : ℝ))^2 := by
      rw [hgapL, hlen]
      push_cast
      exact (hgap _).trans_lt hsmall'
    have hp := halfTurn_lock_of_small_potential_gap (ha L) (hb L) heven hactual
    refine ⟨?_, ?_⟩
    · intro i hi
      rcases lt_or_eq_of_le (show i ≤ L by omega) with h | rfl
      · exact hpairs i h
      · exact hp
    · intro t
      rw [hxs, halfTurnGap_cons_antipodes hp, hgapL]

private lemma folded_potential (xs : List ℝ) (t : ℝ) :
    pot B2 (xs.map (fun x => 2*x)) (2*t) =
      2*(pot B2 xs t + pot B2 xs (t+1/2)) := by
  induction xs with
  | nil => simp [pot_nil]
  | cons a xs ih =>
    simp only [List.map_cons, pot_cons, ih]
    have hd := B2_duplication (t-a)
    rw [show 2*t-2*a=2*(t-a) by ring, show t+1/2-a=t-a+1/2 by ring]
    linarith only [hd]

/-- Folding at an exact greedy move incurs only the current half-turn defect in
the quotient potential with half weights. -/
theorem folded_step_le_of_halfTurnGap {xs : List ℝ} {a : ℝ} (ha : IsStep B2 xs a)
    {delta : ℝ} (hgap : halfTurnGap xs a ≤ delta) (u : ℝ) :
    pot B2 (xs.map (fun x => 2*x)) (2*a) / 2 ≤
      pot B2 (xs.map (fun x => 2*x)) u / 2 + delta := by
  rw [folded_potential, show u=2*(u/2) by ring, folded_potential]
  linarith [ha (u/2), ha (u/2+1/2), (show pot B2 xs (a+1/2) - pot B2 xs a ≤ delta from hgap)]

/-- Moving synchronously by less than one rank spacing between two successive
offsets forces the offset itself to be constant. The signed real offsets can
be any lifts of the two circular displacements. -/
theorem synchronized_offset_lock {xs ys : List ℝ} (hlen : xs.length = ys.length)
    {a b a' b' d d' : ℝ}
    (ha : IsStep B2 xs a) (hb : IsStep B2 ys b)
    (ha' : IsStep B2 (a :: xs) a') (hb' : IsStep B2 (b :: ys) b')
    (hd : ∃ j : ℤ, a-b = d+j) (hd' : ∃ j : ℤ, a'-b' = d'+j)
    (hsmall : |d| + |d'| < 1 / ((xs.length : ℝ)+1)) :
    d' = d := by
  let N : ℝ := (xs.length : ℝ)+1
  have hN : 0 < N := by dsimp [N]; positivity
  have h1 : Int.fract (N * (a'-a)) = 1/2 := b2_consecutive_stationarity ha ha'
  have h2 : Int.fract (N * (b'-b)) = 1/2 := by
    have := b2_consecutive_stationarity hb hb'
    simpa [N, hlen] using this
  obtain ⟨l, hl⟩ := Int.fract_eq_fract.mp (h1.trans h2.symm)
  obtain ⟨j,hj⟩ := hd
  obtain ⟨k,hk⟩ := hd'
  let r : ℤ := l + (xs.length+1 : ℕ)*(j-k)
  have hmul : N*(d'-d) = (r : ℝ) := by
    dsimp [r]
    push_cast
    change N*(d'-d) = (l:ℝ)+N*((j:ℝ)-(k:ℝ))
    nlinarith only [hl, congrArg (fun t : ℝ => N*t) hj, congrArg (fun t : ℝ => N*t) hk]
  have habs : |N*(d'-d)| < 1 := by
    rw [abs_mul, abs_of_pos hN]
    apply (lt_div_iff₀ hN).mp at hsmall
    have he := mul_le_mul_of_nonneg_left (abs_sub d' d) hN.le
    linarith only [he, hsmall,
      show N*(|d'|+|d|)=(|d|+|d'|)*N by ring]
  rw [hmul, abs_lt] at habs
  have hrl : (-1 : ℤ) < r := by exact_mod_cast habs.1
  have hru : r < 1 := by exact_mod_cast habs.2
  have hr : r=0 := by omega
  rw [hr, Int.cast_zero] at hmul
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hN.ne')

/-- Uniform agreement below a quarter of a rank spacing across a finite block
forces all the signed offsets in that block to agree. -/
theorem synchronized_offset_constant
    (xs ys : ℕ → List ℝ) (a b d : ℕ → ℝ) (L : ℕ)
    (hxs : ∀ i, xs (i+1) = a i :: xs i) (hys : ∀ i, ys (i+1) = b i :: ys i)
    (ha : ∀ i, IsStep B2 (xs i) (a i)) (hb : ∀ i, IsStep B2 (ys i) (b i))
    (hlen : ∀ i, (xs i).length = (ys i).length)
    (hd : ∀ i, ∃ j : ℤ, a i-b i=d i+j)
    (hs : ∀ i ≤ L, |d i| ≤ 1/(4*((xs i).length+1 : ℝ))) :
    ∀ i ≤ L, d i = d 0 := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have hp := hs i (by omega)
    have hq := hs (i+1) hi
    rw [hxs, List.length_cons, Nat.cast_add, Nat.cast_one] at hq
    have ht : 0 < ((xs i).length : ℝ)+1 := by positivity
    have ht' : 4*(((xs i).length : ℝ)+1) ≤ 4*(((xs i).length : ℝ)+1+1) := by linarith
    have hqq := hq.trans (one_div_le_one_div_of_le (by positivity) ht')
    have hsmall : |d i| + |d (i+1)| < 1 / (((xs i).length : ℝ)+1) := by
      have heq : 1 / (4 * ((xs i).length + 1 : ℝ)) = (1 / (((xs i).length : ℝ)+1))/4 := by
        field_simp
      rw [heq] at hp hqq
      linarith only [hp, hqq, one_div_pos.mpr ht]
    have ha' := ha (i+1)
    have hb' := hb (i+1)
    rw [hxs] at ha'
    rw [hys] at hb'
    exact (synchronized_offset_lock (hlen i) (ha i) (hb i) ha' hb'
      (hd i) (hd (i+1)) hsmall).trans (ih (by omega))

/-- Infinite chronological shadowing below a quarter of the rank spacing
forces the actual insertion sites to agree on the circle. -/
theorem synchronized_offset_zero
    (xs ys : ℕ → List ℝ) (a b d : ℕ → ℝ)
    (hxs : ∀ i, xs (i+1) = a i :: xs i) (hys : ∀ i, ys (i+1) = b i :: ys i)
    (ha : ∀ i, IsStep B2 (xs i) (a i)) (hb : ∀ i, IsStep B2 (ys i) (b i))
    (hlen : ∀ i, (xs i).length = (ys i).length)
    (hd : ∀ i, ∃ j : ℤ, a i-b i=d i+j)
    (hs : ∀ i, |d i| ≤ 1/(4*((xs i).length+1 : ℝ))) :
    ∀ i, d i = 0 := by
  have hdconst (i : ℕ) : d i = d 0 :=
    synchronized_offset_constant xs ys a b d i hxs hys ha hb hlen hd (fun j _ => hs j) i le_rfl
  have hl (i : ℕ) : (xs i).length = (xs 0).length + i := by
    induction i with
    | zero => simp
    | succ i ih => rw [hxs, List.length_cons, ih]; omega
  suffices hz : d 0 = 0 by intro i; exact (hdconst i).trans hz
  by_contra hne
  have hpos : 0 < |d 0| := abs_pos.mpr hne
  obtain ⟨i, hi⟩ := exists_nat_gt (1 / |d 0|)
  have hbig : 1 / |d 0| < 4 * (((xs i).length : ℝ) + 1) := by
    have hlen' : (i : ℝ) ≤ ((xs i).length : ℝ) := by
      exact_mod_cast (show i ≤ (xs i).length by rw [hl]; omega)
    have hi' : 0 ≤ (i : ℝ) := by positivity
    linarith only [hi, hlen', hi']
  have hlt := (div_lt_iff₀ hpos).mp hbig
  have hle := hs i
  rw [hdconst i] at hle
  have hc := (le_div_iff₀ (by positivity : 0 < 4 * (((xs i).length : ℝ) + 1))).mp hle
  linarith only [hlt, mul_comm |d 0| (4 * (((xs i).length : ℝ) + 1)) ▸ hc]

#print axioms energy_le_binary_of_coupled
#print axioms energy_limsup_le_of_binary_coupled
#print axioms antipode_error_le_coupling_cost
#print axioms halfTurn_lock_block
#print axioms folded_step_le_of_halfTurnGap
#print axioms synchronized_offset_zero

end GreedyDiscrepancy.Circle
