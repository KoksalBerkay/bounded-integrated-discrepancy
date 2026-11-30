import GreedyDiscrepancy.ScaleIdentity

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Finset MeasureTheory Filter Topology
open Fourier

/-- The Bernoulli kernel after subtracting its symmetric two-point average. -/
noncomputable def q1bShiftKernel (u t : ℝ) : ℝ :=
  B2 t-(B2 (t+u)+B2 (t-u))/2

/-- The nonnegative contact gap for the symmetric pair of competitors. -/
noncomputable def q1bShiftRegret (xs : List ℝ) (x u : ℝ) : ℝ :=
  (pot B2 xs (x+u)+pot B2 xs (x-u))/2-pot B2 xs x

private noncomputable def shiftCoeff (u : ℝ) (k : ℕ) : ℝ :=
  cB2 k*(1-Real.cos (om k*u))

private lemma shiftCoeff_nonneg (u : ℝ) (k : ℕ) : 0≤shiftCoeff u k := by
  unfold shiftCoeff cB2
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))

private lemma shiftCoeff_summable (u : ℝ) : Summable fun k => |shiftCoeff u k| := by
  refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) (summable_cB2.mul_left 2)
  rw [abs_of_nonneg (shiftCoeff_nonneg u k),abs_of_nonneg (show 0≤cB2 k by unfold cB2; positivity)]
  unfold shiftCoeff
  calc
    _ ≤ cB2 k*2 := mul_le_mul_of_nonneg_left
      (by linarith only [Real.neg_one_le_cos (om k*u)]) (by unfold cB2; positivity)
    _ = _ := by ring

private lemma shiftKernel_kser (u : ℝ) : q1bShiftKernel u = kser (shiftCoeff u) := by
  funext t
  unfold q1bShiftKernel
  simp only [← kser_B2,kser,tser,zero_mul,add_zero]
  have hs (a : ℝ) : Summable fun k => 2*cB2 k*Real.cos (om k*a) := by
    refine Summable.of_norm_bounded (summable_cB2.mul_left 2) (fun k => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (abs_nonneg _)) (Real.abs_cos_le_one _)
  rw [← (hs _).tsum_add (hs _), div_eq_mul_inv, ← tsum_mul_right,
    ← (hs t).tsum_sub (((hs _).add (hs _)).mul_right _)]
  congr 1
  funext k
  simp only [shiftCoeff,mul_add,mul_sub,Real.cos_add,Real.cos_sub]
  ring

theorem q1b_shiftEnergy_range (xs : List ℝ) (u : ℝ) :
    0≤energyF (q1bShiftKernel u) xs ∧
      energyF (q1bShiftKernel u) xs≤(xs.length:ℝ)^2*q1bShiftKernel u 0 := by
  rw [shiftKernel_kser,energy_eq_tsum_term (shiftCoeff_summable u)]
  refine ⟨tsum_nonneg (fun k => term_nonneg (shiftCoeff_nonneg u) k xs), ?_⟩
  have hCS (k : ℕ) : CS k xs ^ 2+SN k xs ^ 2≤(xs.length:ℝ)^2 := by
    induction xs with
    | nil => simp [CS,SN]
    | cons x xs ih =>
      set a := CS k xs
      set b := SN k xs
      set c := Real.cos (om k*x)
      set d := Real.sin (om k*x)
      have hcd : c^2+d^2=1 := by dsimp [c,d]; rw [add_comm]; exact Real.sin_sq_add_cos_sq _
      have hlen : (0:ℝ)≤xs.length := by positivity
      have hdot := sq_nonneg (a*d-b*c)
      have hid : (a*c+b*d)^2+(a*d-b*c)^2=a^2+b^2 := by
        calc
          _ = (a^2+b^2)*(c^2+d^2) := by ring
          _ = _ := by rw [hcd,mul_one]
      have hb : a*c+b*d≤xs.length := by
        by_contra! h
        have hm := mul_pos (sub_pos.mpr h) (show 0<a*c+b*d+(xs.length:ℝ) by linarith only [h,hlen])
        nlinarith only [ih,hid,hdot,hm]
      rw [CS_cons,SN_cons,List.length_cons,Nat.cast_succ]
      change (c+a)^2+(d+b)^2 ≤ ((xs.length:ℝ)+1)^2
      nlinarith only [hcd,hb,ih]
  have hc : Summable fun k => 2*shiftCoeff u k := (summable_two_mul (shiftCoeff_summable u)).of_abs
  have hle := Summable.tsum_le_tsum (fun k => by
    unfold term
    nlinarith only [mul_le_mul_of_nonneg_left (hCS k)
      (mul_nonneg (by norm_num : (0:ℝ)≤2) (shiftCoeff_nonneg u k))])
    (summable_termE (shiftCoeff_summable u) (shiftCoeff_nonneg u) xs) (hc.mul_left ((xs.length:ℝ)^2))
  simpa only [kser,tser,mul_zero,Real.cos_zero,mul_one,zero_mul,add_zero,tsum_mul_left] using hle

private lemma shiftKernel_zero {u : ℝ} (h₀ : 0≤u) (h₁ : u≤1) :
    q1bShiftKernel u 0=u-u^2 := by
  rw [q1bShiftKernel,zero_add,zero_sub,B2_neg,B2_eq_on h₀ h₁]
  norm_num [B2]

private lemma shiftKernel_pot (xs : List ℝ) (x u : ℝ) :
    pot (q1bShiftKernel u) xs x = -q1bShiftRegret xs x u := by
  induction xs with
  | nil => simp [q1bShiftRegret,pot_nil]
  | cons y xs ih =>
    simp only [pot_cons] at ⊢
    rw [ih]
    unfold q1bShiftRegret q1bShiftKernel
    simp only [pot_cons]
    rw [show x-y+u=x+u-y by ring,show x-y-u=x-u-y by ring]
    ring

theorem q1b_shift_regret_nonneg {xs : List ℝ} {x : ℝ} (hx : IsStep B2 xs x) (u : ℝ) :
    0≤q1bShiftRegret xs x u := by
  unfold q1bShiftRegret
  linarith only [hx (x+u),hx (x-u)]

theorem q1b_shift_energy_step (xs : List ℝ) (x u : ℝ) :
    energyF (q1bShiftKernel u) (x::xs)-energyF (q1bShiftKernel u) xs =
      q1bShiftKernel u 0-2*q1bShiftRegret xs x u := by
  have hp := shiftKernel_pot xs x u
  rw [shiftKernel_kser] at hp ⊢
  rw [Fourier.energy_cons (shiftCoeff_summable u) (shiftCoeff_nonneg u),hp]
  simp only [kser,tser,mul_zero,Real.cos_zero,mul_one,zero_mul,add_zero]
  ring

/-- The exact contact balance over a finite chronological window. -/
theorem q1b_shift_regret_window (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (a M : ℕ) (u : ℝ) :
    2*(∑ i ∈ range M, q1bShiftRegret (xs (a+i)) (x (a+i)) u) =
      (M:ℝ)*q1bShiftKernel u 0 +
        energyF (q1bShiftKernel u) (xs a)-energyF (q1bShiftKernel u) (xs (a+M)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h := q1b_shift_energy_step (xs (a+M)) (x (a+M)) u
    rw [← hx (a+M)] at h
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ,Nat.add_succ]
    linarith only [h]

/-- One budget controls every symmetric translation, at every terminal time. -/
theorem q1b_shift_regret_window_le (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (a M : ℕ) {u : ℝ} (h₀ : 0≤u) (h₁ : u≤1) :
    (∑ i ∈ range M, q1bShiftRegret (xs (a+i)) (x (a+i)) u) ≤
      ((M:ℝ)+(xs a).length^2)*(u-u^2)/2 := by
  have h := q1b_shift_regret_window xs x hx a M u
  have hlo := (q1b_shiftEnergy_range (xs (a+M)) u).1
  have hhi := (q1b_shiftEnergy_range (xs a) u).2
  rw [shiftKernel_zero h₀ h₁] at h hhi
  nlinarith only [h,hlo,hhi]

/-- Integral against the positive half of a tent, with total mass one.
The integrands below already average the positive and negative shifts. -/
noncomputable def q1bTentAverage (s : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ u in 0..s, (2*(s-u)/s^2)*f u

private lemma tentAverage_mono {f g : ℝ → ℝ} {s : ℝ} (hs : 0<s)
    (hf : Continuous f) (hg : Continuous g) (h : ∀ u∈Set.Icc 0 s, f u≤g u) :
    q1bTentAverage s f≤q1bTentAverage s g := by
  unfold q1bTentAverage
  have hw : Continuous (fun u : ℝ => 2*(s-u)/s^2) := by fun_prop
  exact intervalIntegral.integral_mono_on hs.le ((hw.mul hf).intervalIntegrable _ _)
    ((hw.mul hg).intervalIntegrable _ _) fun u hu =>
      mul_le_mul_of_nonneg_left (h u hu) (div_nonneg (by linarith only [hu.2]) (sq_nonneg s))

private lemma tentAverage_const {s : ℝ} (hs : 0<s) (c : ℝ) :
    q1bTentAverage s (fun _ => c)=c := by
  unfold q1bTentAverage
  simp_rw [show ∀ u : ℝ, 2*(s-u)/s^2*c=(2*c/s^2)*(s-u) by intro u; ring]
  have hi : IntervalIntegrable (fun u : ℝ => u) volume 0 s := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const,integral_id]
  simp only [sub_zero,smul_eq_mul,zero_pow (by decide : (2:ℕ)≠0)]
  field_simp
  ring

private lemma tentAverage_sub {s : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    q1bTentAverage s (fun u => f u-g u)=q1bTentAverage s f-q1bTentAverage s g := by
  unfold q1bTentAverage
  change (∫ u in 0..s, 2*(s-u)/s^2*(f u-g u)) = _
  have he : (fun u : ℝ => 2*(s-u)/s^2*(f u-g u)) =
      fun u => 2*(s-u)/s^2*f u-2*(s-u)/s^2*g u := funext fun u => mul_sub _ _ _
  rw [he]
  have hw : Continuous (fun u : ℝ => 2*(s-u)/s^2) := by fun_prop
  exact intervalIntegral.integral_sub
    (show IntervalIntegrable (fun u => 2*(s-u)/s^2*f u) volume 0 s from (hw.mul hf).intervalIntegrable _ _)
    (show IntervalIntegrable (fun u => 2*(s-u)/s^2*g u) volume 0 s from (hw.mul hg).intervalIntegrable _ _)

private lemma tentAverage_mul (s c : ℝ) (f : ℝ → ℝ) :
    q1bTentAverage s (fun u => c*f u)=c*q1bTentAverage s f := by
  unfold q1bTentAverage
  simp_rw [show ∀ u : ℝ, 2*(s-u)/s^2*(c*f u)=c*(2*(s-u)/s^2*f u) by intro u; ring]
  exact intervalIntegral.integral_const_mul _ _

private lemma tentAverage_sum {α : Type*} (s : ℝ) (S : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ i∈S, Continuous (f i)) :
    q1bTentAverage s (fun u => ∑ i ∈ S, f i u)=∑ i ∈ S, q1bTentAverage s (f i) := by
  unfold q1bTentAverage
  simp only [mul_sum]
  have hw : Continuous (fun u : ℝ => 2*(s-u)/s^2) := by fun_prop
  exact intervalIntegral.integral_finsetSum fun i hi => (hw.mul (hf i hi)).intervalIntegrable _ _

set_option maxHeartbeats 600000 in
private lemma tentAverage_tsum {s : ℝ} (hs : 0<s) {f : ℕ → ℝ → ℝ} {M : ℕ → ℝ}
    (hf : ∀ k, Continuous (f k)) (hM : Summable M) (hb : ∀ k u, |f k u|≤M k) :
    q1bTentAverage s (fun u => ∑' k, f k u)=∑' k, q1bTentAverage s (f k) := by
  let w (u : ℝ) := 2*(s-u)/s^2
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hc (k : ℕ) (u : ℝ) (hu : u∈Set.uIoc 0 s) : ‖w u*f k u‖≤(2/s)*M k := by
    rw [Set.uIoc_of_le hs.le] at hu
    have hpos : 0≤w u := div_nonneg (by linarith only [hu.2]) (sq_nonneg s)
    have htop : w u≤2/s := by
      dsimp [w]
      apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
      rw [show (2/s)*s^2=2*s by field_simp]
      linarith only [hu.1]
    rw [Real.norm_eq_abs, abs_mul,abs_of_nonneg hpos]
    exact mul_le_mul htop (hb k u) (abs_nonneg _) (by positivity)
  have hcomp (u : ℝ) : HasSum (fun k => w u*f k u) (w u*∑' k, f k u) := by
    have hsu : Summable (fun k => f k u) := hM.of_norm_bounded fun k => by
      simpa only [Real.norm_eq_abs] using hb k u
    exact hsu.hasSum.mul_left (w u)
  unfold q1bTentAverage
  refine (intervalIntegral.hasSum_integral_of_dominated_convergence (a:=0) (b:=s) (μ:=volume)
    (F:=fun k u => w u*f k u) (f:=fun u => w u*∑' k, f k u) (fun k _ => (2/s)*M k)
    (fun k => (hw.mul (hf k)).aestronglyMeasurable)
    (fun k => Filter.Eventually.of_forall fun u hu => hc k u hu)
    (Filter.Eventually.of_forall fun _ _ => hM.mul_left (2/s)) intervalIntegrable_const
    (Filter.Eventually.of_forall fun u _ => hcomp u)).tsum_eq.symm

private lemma tentAverage_self {s : ℝ} (hs : 0<s) :
    q1bTentAverage s (fun u => u-u^2)=s/3-s^2/6 := by
  unfold q1bTentAverage
  simp_rw [show ∀ u : ℝ, 2*(s-u)/s^2*(u-u^2) =
    (2/s^2)*(s*u-(s+1)*u^2+u^3) by intro u; ring]
  have h₁ : Continuous (fun u : ℝ => s*u) := by fun_prop
  have h₂ : Continuous (fun u : ℝ => (s+1)*u^2) := by fun_prop
  have h₃ : Continuous (fun u : ℝ => u^3) := by fun_prop
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((h₁.sub h₂).intervalIntegrable _ _) (h₃.intervalIntegrable _ _),
    intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_id,integral_pow,integral_pow]
  norm_num
  field_simp
  ring

private lemma tentAverage_cos {s a : ℝ} (hs : 0<s) (ha : a≠0) :
    q1bTentAverage s (fun u => Real.cos (a*u))=Real.sinc (a*s/2)^2 := by
  let F := fun u : ℝ => (s-u)*Real.sin (a*u)/a-Real.cos (a*u)/a^2
  have hp (u : ℝ) : HasDerivAt F ((s-u)*Real.cos (a*u)) u := by
    have h₀ := (hasDerivAt_id u).const_sub s
    have h₁ := (hasDerivAt_id u).const_mul a
    have h₂ := ((Real.hasDerivAt_sin (a*u)).comp u h₁)
    have h₃ := ((Real.hasDerivAt_cos (a*u)).comp u h₁)
    have hh := ((h₀.mul h₂).div_const a).sub (h₃.div_const (a^2))
    change HasDerivAt F ((-1*Real.sin (a*u)+(s-u)*(Real.cos (a*u)*(a*1)))/a-
      (-Real.sin (a*u)*(a*1))/a^2) u at hh
    have he : (-1*Real.sin (a*u)+(s-u)*(Real.cos (a*u)*(a*1)))/a-
        (-Real.sin (a*u)*(a*1))/a^2=(s-u)*Real.cos (a*u) := by
      field_simp
      ring
    rwa [he] at hh
  have hi : Continuous (fun u : ℝ => (s-u)*Real.cos (a*u)) := by fun_prop
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le hF.continuousOn
    (fun u _ => hp u) (hi.intervalIntegrable _ _)
  unfold q1bTentAverage
  simp_rw [show ∀ u : ℝ, 2*(s-u)/s^2*Real.cos (a*u)=(2/s^2)*((s-u)*Real.cos (a*u)) by
    intro u; ring]
  rw [intervalIntegral.integral_const_mul,hI,
    Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero ha hs.ne') (by norm_num))]
  have hc : Real.cos (a*s)=1-2*Real.sin (a*s/2)^2 := by
    conv_lhs => rw [show a*s=2*(a*s/2) by ring,Real.cos_two_mul]
    nlinarith only [Real.sin_sq_add_cos_sq (a*s/2)]
  simp only [F,sub_self,zero_mul,zero_div,sub_zero,mul_zero,Real.sin_zero,Real.cos_zero,hc]
  field_simp
  ring

private lemma shiftRegret_continuous (xs : List ℝ) (x : ℝ) : Continuous (q1bShiftRegret xs x) := by
  have h := pot_continuous B2_continuous xs
  exact (((h.comp (continuous_const.add continuous_id)).add
    (h.comp (continuous_const.sub continuous_id))).div_const _).sub continuous_const

/-- The smoothed potential is the tent average of the two shifted potentials. -/
noncomputable def q1bSmoothedPot (s : ℝ) (xs : List ℝ) (x : ℝ) : ℝ :=
  q1bTentAverage s (fun u => (pot B2 xs (x+u)+pot B2 xs (x-u))/2)

noncomputable def q1bSmoothedRegret (s : ℝ) (xs : List ℝ) (x : ℝ) : ℝ :=
  q1bSmoothedPot s xs x - sInf (Set.range (q1bSmoothedPot s xs))

private lemma smoothedPot_bddBelow {s : ℝ} (hs : 0<s) (xs : List ℝ) :
    BddBelow (Set.range (q1bSmoothedPot s xs)) := by
  have hP (t : ℝ) : -(xs.length:ℝ)/12 ≤ pot B2 xs t := by
    induction xs with
    | nil => simp [pot_nil]
    | cons y ys ih =>
      rw [List.length_cons,Nat.cast_succ,pot_cons]
      have h : -1/12≤B2 (t-y) := by unfold B2; nlinarith only [sq_nonneg (Int.fract (t-y)-1/2)]
      linarith only [h,ih]
  refine ⟨-(xs.length:ℝ)/12, ?_⟩
  rintro _ ⟨x,rfl⟩
  have hc := pot_continuous B2_continuous xs
  unfold q1bSmoothedPot
  rw [← tentAverage_const hs (-(xs.length:ℝ)/12)]
  apply tentAverage_mono hs continuous_const (((hc.comp (continuous_const.add continuous_id)).add
    (hc.comp (continuous_const.sub continuous_id))).div_const _)
  intro u _
  change -(xs.length:ℝ)/12≤(pot B2 xs (x+u)+pot B2 xs (x-u))/2
  linarith only [hP (x+u),hP (x-u)]

theorem q1b_smoothed_regret_le_average {s : ℝ} (hs : 0<s) {xs : List ℝ} {x : ℝ}
    (hx : IsStep B2 xs x) :
    0≤q1bSmoothedRegret s xs x ∧
      q1bSmoothedRegret s xs x≤q1bTentAverage s (q1bShiftRegret xs x) := by
  have hc := pot_continuous B2_continuous xs
  have ht (y : ℝ) : Continuous (fun u => (pot B2 xs (y+u)+pot B2 xs (y-u))/2) :=
    ((hc.comp (continuous_const.add continuous_id)).add (hc.comp (continuous_const.sub continuous_id))).div_const _
  have hmin : pot B2 xs x≤sInf (Set.range (q1bSmoothedPot s xs)) := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨y,rfl⟩
    unfold q1bSmoothedPot
    rw [← tentAverage_const hs (pot B2 xs x)]
    exact tentAverage_mono hs continuous_const (ht y) (fun u _ => by linarith only [hx (y+u),hx (y-u)])
  have hi := tentAverage_sub (s:=s) (ht x) (g:=fun _ => pot B2 xs x) continuous_const
  rw [tentAverage_const hs] at hi
  change q1bTentAverage s (q1bShiftRegret xs x) = q1bSmoothedPot s xs x-pot B2 xs x at hi
  unfold q1bSmoothedRegret
  exact ⟨sub_nonneg.mpr (csInf_le (smoothedPot_bddBelow hs xs) (Set.mem_range_self x)),
    by rw [hi]; exact sub_le_sub_left hmin _⟩

/-- Globally greedy insertions are correct for tent-smoothed potentials of any
width up to the indicated cumulative tolerance. No tie rule is required. -/
theorem q1b_smoothed_regret_window (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (hg : ∀ i, IsStep B2 (xs i) (x i))
    (a M : ℕ) {s : ℝ} (hs : 0<s) (hs₁ : s≤1) :
    (∑ i ∈ range M, q1bSmoothedRegret s (xs (a+i)) (x (a+i))) ≤
      ((M:ℝ)+(xs a).length^2)*(s/6-s^2/12) := by
  calc
    _ ≤ ∑ i ∈ range M, q1bTentAverage s (q1bShiftRegret (xs (a+i)) (x (a+i))) :=
      sum_le_sum fun i _ => (q1b_smoothed_regret_le_average hs (hg (a+i))).2
    _ = q1bTentAverage s (fun u => ∑ i ∈ range M, q1bShiftRegret (xs (a+i)) (x (a+i)) u) :=
      (tentAverage_sum s _ _ (fun i _ => shiftRegret_continuous _ _)).symm
    _ ≤ q1bTentAverage s (fun u => (((M:ℝ)+(xs a).length^2)/2)*(u-u^2)) := by
      apply tentAverage_mono hs (continuous_finsetSum _ fun _ _ => shiftRegret_continuous _ _)
        (by fun_prop)
      intro u hu
      have h := q1b_shift_regret_window_le xs x hx a M hu.1 (hu.2.trans hs₁)
      linarith only [h]
    _ = _ := by rw [tentAverage_mul,tentAverage_self hs]; ring

/-- The energy removed by smoothing the potential with a tent. -/
noncomputable def q1bTentRoughEnergy (s : ℝ) (ys : List ℝ) : ℝ :=
  q1bTentAverage s (fun u => energyF (q1bShiftKernel u) ys)

/-- Lift of the original minimum's value when the potential is smoothed,
measured at the actual selected site. -/
noncomputable def q1bTentContact (s : ℝ) (ys : List ℝ) (x : ℝ) : ℝ :=
  q1bTentAverage s (q1bShiftRegret ys x)

private lemma shiftEnergy_continuous (ys : List ℝ) :
    Continuous fun u => energyF (q1bShiftKernel u) ys := by
  have hh (xs : List ℝ) (x : ℝ) : Continuous fun u => pot (q1bShiftKernel u) xs x := by
    simp_rw [shiftKernel_pot]
    exact (shiftRegret_continuous xs x).neg
  have h (zs : List ℝ) : Continuous fun u => (zs.map fun x => pot (q1bShiftKernel u) ys x).sum := by
    induction zs with
    | nil => exact continuous_const
    | cons x zs ih => exact (hh ys x).add ih
  exact h ys

theorem q1b_tentRoughEnergy_nonneg {s : ℝ} (hs : 0<s) (ys : List ℝ) :
    0≤q1bTentRoughEnergy s ys := by
  change 0≤q1bTentAverage s (fun u => energyF (q1bShiftKernel u) ys)
  rw [← tentAverage_const hs (0:ℝ)]
  exact tentAverage_mono hs continuous_const (shiftEnergy_continuous ys)
    (fun u _ => (q1b_shiftEnergy_range ys u).1)

private noncomputable def tentRoughTerm (s : ℝ) (ys : List ℝ) (k : ℕ) : ℝ :=
  term cB2 k ys * (1-Real.sinc (om k*s/2)^2)

private lemma tentRoughTerm_summable (s : ℝ) (ys : List ℝ) : Summable (tentRoughTerm s ys) := by
  have hc := summable_termE summable_cB2 (fun k => by unfold cB2; positivity) ys
  apply Summable.of_nonneg_of_le _ _ hc
  · intro k
    unfold tentRoughTerm
    have h := Real.abs_sinc_le_one (om k*s/2)
    rw [abs_le] at h
    have hpos := mul_nonneg (by linarith only [h.1] : 0≤1+Real.sinc (om k*s/2))
      (by linarith only [h.2] : 0≤1-Real.sinc (om k*s/2))
    exact mul_nonneg (term_nonneg (fun k => by unfold cB2; positivity) k ys) (by nlinarith only [hpos])
  · intro k
    unfold tentRoughTerm
    exact mul_le_of_le_one_right (term_nonneg (fun k => by unfold cB2; positivity) k ys)
      (by linarith only [sq_nonneg (Real.sinc (om k*s/2))])

theorem q1b_tentRoughEnergy_fourier {s : ℝ} (hs : 0<s) (ys : List ℝ) :
    q1bTentRoughEnergy s ys = ∑' k, tentRoughTerm s ys k := by
  let A (k : ℕ) := term cB2 k ys
  let f (k : ℕ) (u : ℝ) := A k * (1-Real.cos (om k*u))
  have hA : Summable A := summable_termE summable_cB2 (fun k => by unfold cB2; positivity) ys
  have hA₀ (k : ℕ) : 0≤A k := term_nonneg (fun k => by unfold cB2; positivity) k ys
  have hE (u : ℝ) : energyF (q1bShiftKernel u) ys=∑' k, f k u := by
    rw [shiftKernel_kser,energy_eq_tsum_term (shiftCoeff_summable u)]
    congr 1
    funext k
    unfold f A term shiftCoeff
    ring
  unfold q1bTentRoughEnergy
  simp_rw [hE]
  rw [tentAverage_tsum hs (M:=fun k => 2*A k) (by intro k; dsimp [f]; fun_prop) (hA.mul_left 2)]
  · congr 1
    funext k
    unfold f tentRoughTerm
    rw [tentAverage_mul,tentAverage_sub continuous_const (by fun_prop),tentAverage_const hs,
      tentAverage_cos hs (by unfold om; positivity)]
  · intro k u
    unfold f
    have hcos := Real.cos_le_one (om k*u)
    rw [abs_mul,abs_of_nonneg (hA₀ k),abs_of_nonneg (sub_nonneg.mpr hcos)]
    calc
      _ ≤ A k*2 := mul_le_mul_of_nonneg_left (by linarith only [Real.neg_one_le_cos (om k*u)]) (hA₀ k)
      _ = _ := by ring

theorem q1b_tentRoughEnergy_le_energy {s : ℝ} (hs : 0<s) (ys : List ℝ) :
    q1bTentRoughEnergy s ys≤energy ys := by
  rw [q1b_tentRoughEnergy_fourier hs,←energyF_B2,
    show B2=kser cB2 by funext t; exact (kser_B2 t).symm,energy_eq_tsum_term summable_cB2]
  exact (tentRoughTerm_summable s ys).tsum_le_tsum (fun k =>
    mul_le_of_le_one_right (term_nonneg (fun k => by unfold cB2; positivity) k ys)
      (by linarith only [sq_nonneg (Real.sinc (om k*s/2))]))
    (summable_termE summable_cB2 (fun k => by unfold cB2; positivity) ys)

/-- A difference of two cumulative coarse-selection potentials is exactly
the scale energy in `ScaleIdentity`. -/
theorem q1b_hScale_eq_tentRough_diff {s : ℝ} (hs : 0<s) (ys : List ℝ) :
    hScale s ys=q1bTentRoughEnergy (2*s) ys-q1bTentRoughEnergy s ys := by
  rw [q1b_tentRoughEnergy_fourier (by positivity : 0<2*s),q1b_tentRoughEnergy_fourier hs,
    ← (tentRoughTerm_summable (2*s) ys).tsum_sub (tentRoughTerm_summable s ys)]
  unfold hScale
  congr 1
  funext k
  let a : ℝ := Real.pi*((k:ℝ)+1)*s
  have ha : a≠0 := by dsimp [a]; positivity
  have hd : Real.sinc (2*a)=Real.sinc a*Real.cos a := by
    rw [Real.sinc_of_ne_zero (mul_ne_zero (by norm_num) ha),Real.sinc_of_ne_zero ha,Real.sin_two_mul]
    field_simp
  have hx : Real.sin a = a*Real.sinc a := Fourier.sin_eq_mul_sinc a
  have hS : Real.sinc a^2-Real.sinc (2*a)^2=a^2*Real.sinc a^4 := by
    rw [hd,show Real.sinc a^2-(Real.sinc a*Real.cos a)^2 =
      Real.sinc a^2*(1-Real.cos a^2) by ring,←Real.sin_sq_add_cos_sq a]
    rw [add_sub_cancel_right,hx]
    ring
  have h₀ : om k*s/2=a := by unfold om a; ring
  have h₁ : om k*(2*s)/2=2*a := by unfold om a; ring
  simp only [tentW,tentRoughTerm,term,h₀,h₁]
  change s^2*Real.sinc a^4*(CS k ys^2+SN k ys^2) = _
  have hk : 2*cB2 k*a^2=s^2 := by
    have hp : Real.pi≠0 := Real.pi_ne_zero
    have hk : (k:ℝ)+1≠0 := by positivity
    unfold cB2 a
    field_simp
  calc
    _ = 2*cB2 k*(CS k ys^2+SN k ys^2)*(a^2*Real.sinc a^4) := by rw [←hk]; ring
    _ = _ := by rw [←hS]; ring

theorem q1b_tent_contact_window (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (a M : ℕ) {s : ℝ} (hs : 0<s) (hs₁ : s≤1) :
    2*(∑ i ∈ range M, q1bTentContact s (xs (a+i)) (x (a+i))) =
      (M:ℝ)*(s/3-s^2/6) + q1bTentRoughEnergy s (xs a)-q1bTentRoughEnergy s (xs (a+M)) := by
  have he (u : ℝ) := q1b_shift_regret_window xs x hx a M u
  have hc (u : ℝ) (hu : u∈Set.Icc 0 s) := shiftKernel_zero hu.1 (hu.2.trans hs₁)
  have hh :
      q1bTentAverage s (fun u => 2*(∑ i ∈ range M,q1bShiftRegret (xs (a+i)) (x (a+i)) u)) =
      q1bTentAverage s (fun u => (M:ℝ)*(u-u^2)+energyF (q1bShiftKernel u) (xs a)-
        energyF (q1bShiftKernel u) (xs (a+M))) := by
    unfold q1bTentAverage
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hs.le] at hu
    dsimp only
    rw [he u,hc u hu]
  rw [tentAverage_mul,tentAverage_sum s _ _ (fun i _ => shiftRegret_continuous _ _)] at hh
  have hab : ∀ u : ℝ, (M:ℝ)*(u-u^2)+energyF (q1bShiftKernel u) (xs a)-
      energyF (q1bShiftKernel u) (xs (a+M)) =
      (M:ℝ)*(u-u^2)-(energyF (q1bShiftKernel u) (xs (a+M))-energyF (q1bShiftKernel u) (xs a)) :=
    fun u => by ring
  simp_rw [hab] at hh
  rw [tentAverage_sub (by fun_prop) ((shiftEnergy_continuous _).sub (shiftEnergy_continuous _)),
    tentAverage_sub (shiftEnergy_continuous _) (shiftEnergy_continuous _),tentAverage_mul,tentAverage_self hs] at hh
  unfold q1bTentContact q1bTentRoughEnergy
  linarith only [hh]

/-- For a window begun late, the cost of its initial state is an endpoint
energy at the chosen width. -/
theorem q1b_smoothed_regret_window_endpoint (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (hg : ∀ i, IsStep B2 (xs i) (x i)) (a M : ℕ)
    {s : ℝ} (hs : 0<s) (hs₁ : s≤1) :
    2*(∑ i ∈ range M, q1bSmoothedRegret s (xs (a+i)) (x (a+i))) ≤
      (M:ℝ)*(s/3-s^2/6)+q1bTentRoughEnergy s (xs a)-q1bTentRoughEnergy s (xs (a+M)) := by
  rw [←q1b_tent_contact_window xs x hx a M hs hs₁]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact sum_le_sum fun i _ => (q1b_smoothed_regret_le_average hs (hg (a+i))).2

theorem q1b_tentRoughEnergy_greedy_prefix (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (hg : ∀ i, IsStep B2 (xs i) (x i))
    (M : ℕ) {s : ℝ} (hs : 0<s) (hs₁ : s≤1) :
    q1bTentRoughEnergy s (xs M) ≤ ((M:ℝ)+(xs 0).length^2)*(s/3-s^2/6) := by
  have hi : q1bTentRoughEnergy s (xs 0) ≤ ((xs 0).length:ℝ)^2*(s/3-s^2/6) := by
    unfold q1bTentRoughEnergy
    rw [←tentAverage_self hs,←tentAverage_mul]
    apply tentAverage_mono hs (shiftEnergy_continuous _) (by fun_prop)
    intro u hu
    have hh := (q1b_shiftEnergy_range (xs 0) u).2
    rwa [shiftKernel_zero hu.1 (hu.2.trans hs₁)] at hh
  have hc (i : ℕ) : 0≤q1bTentContact s (xs i) (x i) := by
    unfold q1bTentContact
    rw [←tentAverage_const hs (0:ℝ)]
    exact tentAverage_mono hs continuous_const (shiftRegret_continuous _ _)
      (fun u _ => q1b_shift_regret_nonneg (hg i) u)
  have ht := q1b_tent_contact_window xs x hx 0 M hs hs₁
  simp only [zero_add] at ht
  nlinarith only [hi,ht,sum_nonneg (s:=range M) (fun i _ => hc i)]

/-- Bound the energy above the given smoothing radius using just the scales
between that radius and a fine endpoint. -/
theorem q1b_tentRoughEnergy_le_halving (ys : List ℝ) {s U : ℝ} (hs : 0<s)
    (L : ℕ) (hU : ∀ i<L, hScale (s/2^(i+1)) ys≤U) :
    q1bTentRoughEnergy s ys ≤ q1bTentRoughEnergy (s/2^L) ys+(L:ℝ)*U := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h₀ := ih (fun i hi => hU i (hi.trans (Nat.lt_succ_self L)))
    have hp : (0:ℝ) < s/2^(L+1) := by positivity
    have h₁ := hU L (Nat.lt_succ_self L)
    rw [q1b_hScale_eq_tentRough_diff hp,show 2*(s/2^(L+1))=s/2^L by
      rw [pow_succ]; ring] at h₁
    rw [Nat.cast_succ]
    linarith only [h₀,h₁]

/-- Only the intervening octave count contributes to the endpoint error
once the finest width is at most the reciprocal prefix size. -/
theorem q1b_tentRoughEnergy_logBand (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (hg : ∀ i, IsStep B2 (xs i) (x i))
    (M L : ℕ) {s U : ℝ} (hs : 0<s) (hs₁ : s≤1)
    (hfine : (xs M).length*(s/2^L)≤1) (hU : ∀ i<L, hScale (s/2^(i+1)) (xs M)≤U) :
    q1bTentRoughEnergy s (xs M)≤(L:ℝ)*U+(1+((xs 0).length:ℝ)^2)/3 := by
  let r := s/2^L
  have hr : 0<r := by dsimp [r]; positivity
  have hr₁ : r≤1 := by
    exact ((div_le_self hs.le (one_le_pow₀ (by norm_num : (1:ℝ)≤2)))).trans hs₁
  have hlen (i : ℕ) : (xs i).length = i+(xs 0).length := by
    induction i with
    | zero => simp
    | succ i ih => rw [hx,List.length_cons,ih]; omega
  have hM : (M:ℝ)≤(xs M).length := by exact_mod_cast (by rw [hlen]; omega : M≤(xs M).length)
  have hn : (M:ℝ)*r≤1 := (mul_le_mul_of_nonneg_right hM hr.le).trans hfine
  have hseed := mul_le_mul_of_nonneg_left hr₁ (sq_nonneg ((xs 0).length:ℝ))
  have hbase := q1b_tentRoughEnergy_greedy_prefix xs x hx hg M hr hr₁
  have hstep := mul_le_mul_of_nonneg_left (show r/3-r^2/6≤r/3 from sub_le_self _ (by positivity))
    (show 0≤(M:ℝ)+((xs 0).length:ℝ)^2 by positivity)
  have h := q1b_tentRoughEnergy_le_halving (xs M) hs L hU
  change q1bTentRoughEnergy s (xs M)≤q1bTentRoughEnergy r (xs M)+(L:ℝ)*U at h
  nlinarith only [h,hbase,hstep,hn,hseed]

theorem q1b_hScale_contact_window (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (a M : ℕ) {s : ℝ} (hs : 0<s) (hs₁ : s≤1/2) :
    hScale s (xs (a+M)) = hScale s (xs a) + (M:ℝ)*(s/3-s^2/2) -
      2*∑ i ∈ range M, (q1bTentContact (2*s) (xs (a+i)) (x (a+i))-
        q1bTentContact s (xs (a+i)) (x (a+i))) := by
  rw [q1b_hScale_eq_tentRough_diff hs,q1b_hScale_eq_tentRough_diff hs,sum_sub_distrib]
  have h₁ := q1b_tent_contact_window xs x hx a M hs (by linarith)
  have h₂ := q1b_tent_contact_window xs x hx a M (show 0<2*s by positivity) (by linarith)
  linarith only [h₁,h₂,show (M:ℝ)*(2*s/3-(2*s)^2/6)-(M:ℝ)*(s/3-s^2/6) =
    (M:ℝ)*(s/3-s^2/2) by ring]

/-- The mean normalized contact in a window has a two-sided endpoint error.
This applies at every width and to any chronological window of positive length. -/
theorem q1b_tent_contact_mean_error (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (a M : ℕ) (hM : 0<M)
    {s : ℝ} (hs : 0<s) (hs₁ : s≤1) :
    |(∑ i ∈ range M, q1bTentContact s (xs (a+i)) (x (a+i)))/((M:ℝ)*s)-(1/6-s/12)| ≤
      max (energy (xs a)) (energy (xs (a+M)))/(2*(M:ℝ)*s) := by
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  have hh := q1b_tent_contact_window xs x hx a M hs hs₁
  have he : (∑ i ∈ range M, q1bTentContact s (xs (a+i)) (x (a+i)))/((M:ℝ)*s)-(1/6-s/12) =
      (q1bTentRoughEnergy s (xs a)-q1bTentRoughEnergy s (xs (a+M)))/(2*(M:ℝ)*s) := by
    field_simp [hM'.ne',hs.ne']
    linarith only [hh]
  rw [he,abs_div,abs_of_pos (by positivity : (0:ℝ)<2*(M:ℝ)*s)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply abs_le.mpr
  constructor
  · linarith only [q1b_tentRoughEnergy_nonneg hs (xs a),q1b_tentRoughEnergy_le_energy hs (xs (a+M)),
      le_max_right (energy (xs a)) (energy (xs (a+M)))]
  · linarith only [q1b_tentRoughEnergy_nonneg hs (xs (a+M)),q1b_tentRoughEnergy_le_energy hs (xs a),
      le_max_left (energy (xs a)) (energy (xs (a+M)))]

/-- The scale potential tested by an insertion, in the normalization of `hScale_cons`. -/
noncomputable def q1bScaleForce (j : ℕ) (xs : List ℝ) (x : ℝ) : ℝ :=
  ∑' k, tentW (dyScale j) k * (CS k xs*Real.cos (om k*x)+SN k xs*Real.sin (om k*x))

/-- The signed scale potentials sum to the original Bernoulli potential at
every point. At a greedy contact this is the value of the minimum. -/
theorem q1b_scale_potential_hasSum (xs : List ℝ) (x : ℝ) :
    HasSum (fun j => q1bScaleForce j xs x) (pot B2 xs x) := by
  let a (k : ℕ) := CS k xs*Real.cos (om k*x)+SN k xs*Real.sin (om k*x)
  let f (p : ℕ×ℕ) := tentW (dyScale p.1) p.2*a p.2
  let g (p : ℕ×ℕ) := f (p.2,p.1)
  let C : ℝ := 2*xs.length
  let majorant (p : ℕ×ℕ) := tentW (dyScale p.2) p.1*C
  have hC : 0≤C := by dsimp [C]; positivity
  have ha (k : ℕ) : |a k|≤C := by
    dsimp only [a,C]
    calc
      _ ≤ |CS k xs| * |Real.cos (om k*x)| + |SN k xs| * |Real.sin (om k*x)| := by
        simpa only [abs_mul] using abs_add_le (CS k xs*Real.cos (om k*x)) (SN k xs*Real.sin (om k*x))
      _ ≤ |CS k xs| + |SN k xs| := add_le_add
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
      _ ≤ _ := by linarith only [abs_CS_le k xs,abs_SN_le k xs]
  have hmajor (k : ℕ) : HasSum (fun j => majorant (k,j)) (2*cB2 k*C) := (hasSum_tentW k).mul_right C
  have hsum_major : Summable majorant := by
    rw [summable_prod_of_nonneg (fun p => mul_nonneg (tentW_nonneg _ _) hC)]
    refine ⟨fun k => (hmajor k).summable, ?_⟩
    exact ((summable_two_mul summable_cB2).of_abs.mul_right C).congr fun k => (hmajor k).tsum_eq.symm
  have hgs : Summable g := hsum_major.of_norm_bounded fun p => by
    dsimp only [g,f,majorant]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (tentW_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (ha _) (tentW_nonneg _ _)
  have hgcol (k : ℕ) : HasSum (fun j => g (k,j)) (2*cB2 k*a k) := (hasSum_tentW k).mul_right _
  have hpot : (∑' p, g p)=pot B2 xs x := by
    rw [← (hgs.hasSum.prod_fiberwise hgcol).tsum_eq,
      show B2=kser cB2 by funext t; exact (kser_B2 t).symm,pot_kser summable_cB2]
    unfold tser
    congr 1
    funext k
    dsimp [a]
    ring
  have hf : HasSum f (pot B2 xs x) := by
    rw [←hpot]
    exact (Equiv.prodComm ℕ ℕ).hasSum_iff.mp hgs.hasSum
  exact hf.prod_fiberwise (fun j => (hf.summable.prod_factor j).hasSum)

private lemma tentContact_eq_smoothed_sub {s : ℝ} (hs : 0<s) (ys : List ℝ) (x : ℝ) :
    q1bTentContact s ys x=q1bSmoothedPot s ys x-pot B2 ys x := by
  have h := pot_continuous B2_continuous ys
  have hc : Continuous (fun u => (pot B2 ys (x+u)+pot B2 ys (x-u))/2) :=
    ((h.comp (continuous_const.add continuous_id)).add (h.comp (continuous_const.sub continuous_id))).div_const _
  unfold q1bTentContact q1bShiftRegret q1bSmoothedPot
  rw [tentAverage_sub hc (g:=fun _ => pot B2 ys x) continuous_const,tentAverage_const hs]

private lemma scale_cons_contact {s : ℝ} (hs : 0<s) (hs₁ : s≤1/2) (ys : List ℝ) (x : ℝ) :
    hScale s (x::ys)=hScale s ys+(s/3-s^2/2)+
      2*(q1bSmoothedPot s ys x-q1bSmoothedPot (2*s) ys x) := by
  let zs (i : ℕ) := List.replicate i x++ys
  have hz (i : ℕ) : zs (i+1)=x::zs i := by simp [zs,List.replicate_succ]
  have h := q1b_hScale_contact_window zs (fun _ => x) hz 0 1 hs hs₁
  simp only [zero_add,zs,List.replicate_one,List.replicate_zero,List.nil_append,List.cons_append,
    Nat.cast_one,one_mul,range_one,sum_singleton] at h
  rw [tentContact_eq_smoothed_sub hs,tentContact_eq_smoothed_sub (by positivity : 0<2*s)] at h
  linarith only [h]

/-- The smoothed potential difference is exactly the scale potential in the
existing Fourier insertion identity. -/
theorem q1b_scale_force_eq_smoothed_diff (j : ℕ) (ys : List ℝ) (x : ℝ) :
    q1bScaleForce j ys x=q1bSmoothedPot (dyScale j) ys x-q1bSmoothedPot (2*dyScale j) ys x := by
  have hs : 0<dyScale j := by unfold dyScale; positivity
  have hs₁ : dyScale j≤1/2 := by
    unfold dyScale
    apply one_div_le_one_div_of_le (by norm_num)
    simpa only [pow_one] using pow_le_pow_right₀ (a:=(2:ℝ)) (by norm_num) (show 1≤j+1 by omega)
  have h₀ := scale_cons_contact hs hs₁ [] x
  have h₁ := hScale_cons j x []
  have hZ (r : ℝ) : q1bSmoothedPot r [] x=0 := by simp [q1bSmoothedPot,q1bTentAverage,pot_nil]
  simp only [hZ,sub_self,mul_zero,add_zero] at h₀
  simp only [CS,SN,List.map_nil,List.sum_nil,zero_mul,add_zero,mul_zero,tsum_zero] at h₁
  have hself : (∑' k, tentW (dyScale j) k)=dyScale j/3-(dyScale j)^2/2 := by linarith only [h₀,h₁]
  have hf := hScale_cons j x ys
  rw [hself] at hf
  change hScale (dyScale j) (x::ys)=_+2*q1bScaleForce j ys x at hf
  linarith only [hf,scale_cons_contact hs hs₁ ys x]

#print axioms q1b_shiftEnergy_range
#print axioms q1b_shift_regret_window
#print axioms q1b_shift_regret_window_le
#print axioms q1b_smoothed_regret_window
#print axioms q1b_scale_potential_hasSum
#print axioms q1b_scale_force_eq_smoothed_diff
#print axioms q1b_tent_contact_window
#print axioms q1b_smoothed_regret_window_endpoint
#print axioms q1b_hScale_contact_window
#print axioms q1b_tent_contact_mean_error
#print axioms q1b_tentRoughEnergy_greedy_prefix
#print axioms q1b_tentRoughEnergy_le_halving
#print axioms q1b_tentRoughEnergy_logBand

end GreedyDiscrepancy.Circle
