import GreedyDiscrepancy.ConstQ1bLift
import GreedyDiscrepancy.ConstQ1bScaleRegret
import GreedyDiscrepancy.OneSeedClosed

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Fourier Real MeasureTheory Finset

private lemma shiftPot_formula (xs : List ℝ) (u t : ℝ) :
    pot (q1bShiftKernel u) xs t =
      pot B2 xs t-(pot B2 xs (t+u)+pot B2 xs (t-u))/2 := by
  induction xs with
  | nil => simp [pot_nil]
  | cons a xs ih =>
    simp only [pot_cons, ih, q1bShiftKernel]
    rw [show t-a+u=t+u-a by ring, show t-a-u=t-u-a by ring]
    ring

private lemma shiftPot_int (xs : List ℝ) (u t : ℝ) (k : ℤ) :
    pot (q1bShiftKernel u) xs (t+k) = pot (q1bShiftKernel u) xs t := by
  rw [shiftPot_formula, shiftPot_formula, show t+k+u=(t+u)+k by ring,
    show t+k-u=(t-u)+k by ring]
  simp only [pot_int_shift B2_kernel]

private lemma shiftPot_lift {xs ys : List ℝ} (h : Q1bLift xs ys) (u t : ℝ) :
    pot (q1bShiftKernel u) xs t = pot (q1bShiftKernel (2*u)) ys (2*t)/2 := by
  rw [shiftPot_formula, shiftPot_formula, h.pot_eq, h.pot_eq, h.pot_eq,
    show 2*(t+u)=2*t+2*u by ring, show 2*(t-u)=2*t-2*u by ring]
  ring

private lemma lift_eval_sum {xs ys : List ℝ} (h : Q1bLift xs ys)
    (f : ℝ → ℝ) (hf : ∀ t : ℝ, ∀ k : ℤ, f (t+k)=f t) :
    (xs.map (fun t => f (2*t)/2)).sum=(ys.map f).sum := by
  induction h with
  | nil => simp
  | @pair xs ys a b h hab ih =>
    have hba := Int.fract_add_floor (b-a)
    rw [hab] at hba
    have he : 2*b=2*a+((2*⌊b-a⌋+1:ℤ):ℝ) := by push_cast; linarith only [hba]
    simp only [List.map_cons, List.sum_cons, ih, he, hf]
    ring

private lemma shiftEnergy_lift {xs ys : List ℝ} (h : Q1bLift xs ys) (u : ℝ) :
    energyF (q1bShiftKernel u) xs=energyF (q1bShiftKernel (2*u)) ys := by
  unfold energyF
  simp_rw [shiftPot_lift h]
  exact lift_eval_sum h _ fun t k => shiftPot_int ys (2*u) t k

private lemma shiftEnergy_cons (xs : List ℝ) (u a : ℝ) :
    energyF (q1bShiftKernel u) (a::xs) =
     energyF (q1bShiftKernel u) xs + q1bShiftKernel u 0 + 2*pot (q1bShiftKernel u) xs a := by
  have he (b : ℝ) : q1bShiftKernel u (b-a)=q1bShiftKernel u (a-b) := by
    unfold q1bShiftKernel
    rw [show b-a= -(a-b) by ring, B2_neg,
      show -(a-b)+u= -((a-b)-u) by ring, show -(a-b)-u= -((a-b)+u) by ring,
      B2_neg, B2_neg, add_comm (B2 (a-b-u))]
  unfold energyF pot
  simp only [List.map_cons, List.sum_cons, sub_self, he]
  rw [List.sum_map_add]
  ring

private lemma shiftKernel_diagonal {u : ℝ} (hu : 0≤u) (hu₁ : u≤1) :
    q1bShiftKernel u 0=u-u^2 := by
  rw [q1bShiftKernel, zero_add, zero_sub, B2_neg, B2_eq_on hu hu₁]
  norm_num [B2]

private lemma shiftEnergy_mid {xs ys : List ℝ} (h : Q1bLift xs ys)
    (a : ℝ) {u : ℝ} (hu : 0≤u) (hu₂ : u≤1/2) :
    energyF (q1bShiftKernel u) (a::xs) =
      (energyF (q1bShiftKernel (2*u)) ys + energyF (q1bShiftKernel (2*u)) (2*a::ys))/2 + u^2 := by
  rw [shiftEnergy_cons, shiftEnergy_cons, shiftEnergy_lift h, shiftPot_lift h,
    shiftKernel_diagonal hu (by linarith), shiftKernel_diagonal (by linarith) (by linarith)]
  ring

private lemma tentAverage_double (s : ℝ) (f : ℝ → ℝ) :
    q1bTentAverage s (fun u => f (2*u)) = q1bTentAverage (2*s) f := by
  unfold q1bTentAverage
  let F (u : ℝ) := 2*(2*s-u)/(2*s)^2*f u
  have he (u : ℝ) : 2*(s-u)/s^2*f (2*u) = 2*F (2*u) := by
    dsimp [F]
    by_cases hs : s=0
    · simp [hs]
    field_simp
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left F (by norm_num)]
  simp [F, smul_eq_mul]

private lemma shiftEnergy_cont (xs : List ℝ) :
    Continuous (fun u => energyF (q1bShiftKernel u) xs) := by
  have hp (x : ℝ) : Continuous (fun u => pot (q1bShiftKernel u) xs x) := by
    simp_rw [shiftPot_formula]
    have hc := pot_continuous B2_continuous xs
    fun_prop
  have hs (ys : List ℝ) : Continuous (fun u => (ys.map (fun y => pot (q1bShiftKernel u) xs y)).sum) := by
    induction ys with
    | nil => exact continuous_const
    | cons y ys ih => exact (hp y).add ih
  exact hs xs

private lemma tentAverage_add_div_square (s : ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hs : 0<s) :
    q1bTentAverage s (fun u => (f u+g u)/2+u^2) =
      (q1bTentAverage s f+q1bTentAverage s g)/2+s^2/6 := by
  unfold q1bTentAverage
  let w (u : ℝ) := 2*(s-u)/s^2
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hpoly (u : ℝ) : w u*u^2=(2/s^2)*(s*u^2-u^3) := by dsimp [w]; ring
  have hq : (∫ u in 0..s, w u*u^2)=s^2/6 := by
    simp_rw [hpoly]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (f:=fun u => s*u^2) (g:=fun u => u^3)
        ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _)
        ((continuous_id.pow 3).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    norm_num
    field_simp [hs.ne']
    ring
  have he (u : ℝ) : w u*((f u+g u)/2+u^2)=
      (1/2:ℝ)*(w u*f u+w u*g u)+w u*u^2 := by ring
  change (∫ u in 0..s, w u*((f u+g u)/2+u^2)) =
    ((∫ u in 0..s, w u*f u)+(∫ u in 0..s, w u*g u))/2+s^2/6
  simp_rw [he]
  rw [intervalIntegral.integral_add
      (f:=fun u => (1/2:ℝ)*(w u*f u+w u*g u)) (g:=fun u => w u*u^2)
      ((continuous_const.mul ((hw.mul hf).add (hw.mul hg))).intervalIntegrable _ _)
      ((hw.mul (continuous_id.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (f:=fun u => w u*f u) (g:=fun u => w u*g u)
      ((hw.mul hf).intervalIntegrable _ _) ((hw.mul hg).intervalIntegrable _ _), hq]
  ring

theorem q1b_tentRoughEnergy_lift {xs ys : List ℝ} (h : Q1bLift xs ys) (s : ℝ) :
    q1bTentRoughEnergy s xs=q1bTentRoughEnergy (2*s) ys := by
  unfold q1bTentRoughEnergy
  simp_rw [shiftEnergy_lift h]
  exact tentAverage_double s (fun u => energyF (q1bShiftKernel u) ys)

theorem q1b_tentRoughEnergy_lift_mid {xs ys : List ℝ} (h : Q1bLift xs ys) (a : ℝ)
    {s : ℝ} (hs : 0<s) (hs₂ : s≤1/2) :
    q1bTentRoughEnergy s (a::xs)=
      (q1bTentRoughEnergy (2*s) ys + q1bTentRoughEnergy (2*s) (2*a::ys))/2+s^2/6 := by
  unfold q1bTentRoughEnergy
  calc
    _ = q1bTentAverage s (fun u => (energyF (q1bShiftKernel (2*u)) ys+
          energyF (q1bShiftKernel (2*u)) (2*a::ys))/2+u^2) := by
        unfold q1bTentAverage
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le hs.le] at hu
        dsimp only
        rw [shiftEnergy_mid h a hu.1 (hu.2.trans hs₂)]
    _ = _ := by
      have hcont (zs : List ℝ) : Continuous (fun u : ℝ => energyF (q1bShiftKernel (2*u)) zs) :=
        (shiftEnergy_cont zs).comp (show Continuous (fun u : ℝ => 2*u) by fun_prop)
      rw [tentAverage_add_div_square s _ _ (hcont ys) (hcont (2*a::ys)) hs,
        tentAverage_double s (fun u => energyF (q1bShiftKernel u) ys),
        tentAverage_double s (fun u => energyF (q1bShiftKernel u) (2*a::ys))]

theorem q1b_tentRoughEnergy_one (ys : List ℝ) : q1bTentRoughEnergy 1 ys=energy ys := by
  rw [q1b_tentRoughEnergy_fourier (by norm_num), ← energyF_B2,
    show B2=kser cB2 by funext t; exact (kser_B2 t).symm, energy_eq_tsum_term summable_cB2]
  change (∑' k, term cB2 k ys * (1-sinc (om k*1/2)^2))=_
  apply tsum_congr
  intro k
  have hp : om k*1/2=((k+1:ℕ):ℝ)*π := by unfold om; push_cast; ring
  have ht : sinc (((k+1:ℕ):ℝ)*π)=0 := by
    rw [sinc_of_ne_zero (by positivity), sin_nat_mul_pi, zero_div]
  rw [hp,ht]
  ring

theorem q1b_hScale_lift {xs ys : List ℝ} (h : Q1bLift xs ys) {s : ℝ} (hs : 0<s) :
    hScale s xs=hScale (2*s) ys := by
  rw [q1b_hScale_eq_tentRough_diff hs, q1b_hScale_eq_tentRough_diff (by positivity : 0<2*s),
    q1b_tentRoughEnergy_lift h, q1b_tentRoughEnergy_lift h]

theorem q1b_hScale_lift_mid {xs ys : List ℝ} (h : Q1bLift xs ys) (a : ℝ)
    {s : ℝ} (hs : 0<s) (hs₄ : s≤1/4) :
    hScale s (a::xs)=(hScale (2*s) ys+hScale (2*s) (2*a::ys))/2+s^2/2 := by
  rw [q1b_hScale_eq_tentRough_diff hs, q1b_tentRoughEnergy_lift_mid h a (by positivity : 0<2*s)
    (by linarith), q1b_tentRoughEnergy_lift_mid h a hs (by linarith),
    q1b_hScale_eq_tentRough_diff (by positivity : 0<2*s),
    q1b_hScale_eq_tentRough_diff (by positivity : 0<2*s)]
  ring

theorem q1b_hScale_half_lift {xs ys : List ℝ} (h : Q1bLift xs ys) :
    hScale (1/2) xs=0 := by
  rw [q1b_hScale_eq_tentRough_diff (by norm_num), show 2*(1/2:ℝ)=1 by norm_num,
    q1b_tentRoughEnergy_one, q1b_tentRoughEnergy_lift h,
    show 2*(1/2:ℝ)=1 by norm_num, q1b_tentRoughEnergy_one, h.energy_eq, sub_self]

theorem q1b_hScale_half_lift_mid {xs ys : List ℝ} (h : Q1bLift xs ys) (a : ℝ) :
    hScale (1/2) (a::xs)=1/24 := by
  rw [q1b_hScale_eq_tentRough_diff (by norm_num), show 2*(1/2:ℝ)=1 by norm_num,
    q1b_tentRoughEnergy_one, q1b_tentRoughEnergy_lift_mid h a (by norm_num) le_rfl,
    show 2*(1/2:ℝ)=1 by norm_num, q1b_tentRoughEnergy_one, q1b_tentRoughEnergy_one,
    h.mid_energy]
  norm_num

private lemma binary_lift_cases {xs : List ℝ} (hx : GreedyFrom B2 [] xs) :
    (∃ ys, GreedyFrom B2 [] ys ∧ Q1bLift xs ys) ∨
    (∃ a zs ys, xs = a :: zs ∧ GreedyFrom B2 [] ys ∧ Q1bLift zs ys ∧ IsStep B2 zs a) := by
  induction hx with
  | base => exact Or.inl ⟨[], .base, .nil⟩
  | @step xs a _ ha ih =>
    rcases ih with ⟨ys,hy,hp⟩ | ⟨b,zs,ys,rfl,hy,hp,hb⟩
    · exact Or.inr ⟨a,xs,ys,rfl,hy,hp,ha⟩
    · exact Or.inl ⟨_,hy.step ((hp.step_iff _).1 hb),hp.next_pair hb ha⟩

private lemma dyScale_pos (j : ℕ) : 0<dyScale j := by unfold dyScale; positivity

private lemma dyScale_double (j : ℕ) : 2*dyScale (j+1)=dyScale j := by
  unfold dyScale
  rw [pow_succ]
  ring

private lemma dyScale_le_half (j : ℕ) : dyScale j≤1/2 := by
  unfold dyScale
  apply one_div_le_one_div_of_le (by norm_num)
  simpa only [pow_one] using pow_le_pow_right₀ (a:=(2:ℝ)) (by norm_num) (show 1≤j+1 by omega)

private lemma dyScale_mid_correction (j : ℕ) : dyScale (j+1)^2/2 = 1/(8*(4:ℝ)^(j+1)) := by
  unfold dyScale
  rw [pow_succ (2:ℝ) (j+1)]
  have he : (4:ℝ)^(j+1) = ((2:ℝ)^(j+1))^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [he]
  field_simp
  ring

/-- The term in the one-seed phase formula is the actual Fourier tent-band energy.
This statement is independent of all greedy ties. -/
theorem q1b_hScale_binary_phase (j : ℕ) {xs : List ℝ} (hx : GreedyFrom B2 [] xs) :
    hScale (dyScale j) xs=gS (phase xs.length j) := by
  induction j generalizing xs with
  | zero =>
    rw [show dyScale 0 = (1/2:ℝ) by norm_num [dyScale]]
    rcases binary_lift_cases hx with ⟨ys,_,hp⟩ | ⟨a,zs,ys,rfl,_,hp,_⟩
    · rw [q1b_hScale_half_lift hp, hp.length_eq, phase_zero_even]
      norm_num [gS]
    · rw [q1b_hScale_half_lift_mid hp, List.length_cons, hp.length_eq, phase_zero_odd]
      norm_num [gS]
  | succ j ih =>
    rcases binary_lift_cases hx with ⟨ys,hy,hp⟩ | ⟨a,zs,ys,rfl,hy,hp,ha⟩
    · rw [q1b_hScale_lift hp (dyScale_pos _), dyScale_double, hp.length_eq, phase_succ_even]
      exact ih hy
    · rw [q1b_hScale_lift_mid hp a (dyScale_pos _) (by
        linarith only [dyScale_double j, dyScale_le_half j]),
        dyScale_double, ih hy, ih (hy.step ((hp.step_iff _).1 ha)),
        List.length_cons (a:=a), hp.length_eq, gS_phase_odd,
        List.length_cons (a:=2*a), dyScale_mid_correction]

theorem q1b_binary_backward_average_le (xs : ℕ → List ℝ)
    (hg : ∀ t, GreedyFrom B2 [] (xs t)) (a M j : ℕ) (hM : 0<M) :
    (∑ i ∈ Finset.range M, hScale (dyScale j) (xs (a+i)))/M ≤ 1/18 := by
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  apply (div_le_iff₀ hm).mpr
  have h := Finset.sum_le_sum (s:=Finset.range M)
    (f:=fun i => hScale (dyScale j) (xs (a+i))) (g:=fun _ => (1/18:ℝ)) (fun i _ => by
      rw [q1b_hScale_binary_phase j (hg (a+i))]
      exact gS_le (phase (xs (a+i)).length j))
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (M:ℝ)] using h

/-- The alternating-bit phases approach the maximizing value at all widths
whose denominator divides the given clock residue. -/
theorem q1b_phase_lower_of_dvd {n j : ℕ} (hd : 2^(j+1) ∣ 3*n+1) :
    1/18 - dyScale j^2/18 ≤ gS (phase n j) := by
  let N := 2^(j+1)
  let r := n%N
  have hN : 0<N := by dsimp [N]; positivity
  have hNr : 0<(N:ℝ) := by exact_mod_cast hN
  have hr : r<N := Nat.mod_lt _ hN
  have hm := ((Nat.mod_modEq n N).mul_left 3).add_right 1
  obtain ⟨k,hk⟩ := Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  change 3*r+1=N*k at hk
  have hk₀ : 0<k := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at hk; omega
  have hk₃ : k<3 := by
    by_contra! hh
    have hle := Nat.mul_le_mul_left N hh
    omega
  have hNcast : (N:ℝ)=(2:ℝ)^(j+1) := by simp [N]
  have hph : phase n j=min ((r:ℝ)/N) (1-(r:ℝ)/N) := by unfold phase; rw [hNcast]
  have hr₁ : ((r:ℝ)/N) ≤ (1:ℝ) := (div_le_one hNr).mpr (by exact_mod_cast hr.le)
  have hne : (N:ℝ) ≠ 0 := hNr.ne'
  have hp : |phase n j - 1/3| ≤ (1:ℝ)/(3*N) := by
    rw [hph]
    have hkCases : k=1 ∨ k=2 := by omega
    have hkreal : 3*(r:ℝ)+1=(N:ℝ)*(k:ℝ) := by exact_mod_cast hk
    rcases hkCases with h₁ | h₂
    · simp only [h₁,Nat.cast_one,mul_one] at hkreal
      have hhalf : (r:ℝ)/N ≤ 1/2 := (div_le_iff₀ hNr).mpr (by linarith only [hkreal,hNr])
      rw [min_eq_left (by linarith only [hhalf]),abs_le]
      constructor
      · field_simp [hne]
        linarith only [hkreal]
      · field_simp [hne]
        linarith only [hkreal,hNr]
    · simp only [h₂,Nat.cast_ofNat] at hkreal
      have hN₂ : (2:ℝ)≤N := by
        have hNat : 2≤N := by
          have hpow : 0<(2:ℕ)^j := by positivity
          dsimp [N]
          rw [pow_succ]
          omega
        exact_mod_cast hNat
      have hhalf : 1/2≤(r:ℝ)/N := (le_div_iff₀ hNr).mpr (by linarith only [hkreal,hN₂])
      rw [min_eq_right (by linarith only [hhalf]),abs_le]
      constructor
      · field_simp [hne]
        linarith only [hkreal]
      · field_simp [hne]
        linarith only [hkreal]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at hsq
  unfold gS dyScale
  rw [←hNcast]
  have ht : ((1:ℝ)/(3*N))^2=((1:ℝ)/N)^2/9 := by ring
  nlinarith only [hsq,ht]

theorem q1b_coarse_binary_band_lower {L j : ℕ} (hj : j+1≤2*L)
    {xs : List ℝ} (hx : GreedyFrom B2 [] xs) (hn : 3*xs.length+1=2^(2*L)) :
    1/18-dyScale j^2/18 ≤ hScale (dyScale j) xs := by
  rw [q1b_hScale_binary_phase j hx]
  apply q1b_phase_lower_of_dvd
  rw [hn]
  exact pow_dvd_pow _ hj

private lemma phase_clock_periodic (j n : ℕ) :
    phase (n+2^(j+1)) j = phase n j := by
  unfold phase
  rw [Nat.add_mod_right]

private lemma sum_over_full_period (f : ℕ → ℝ) (N a : ℕ)
    (hf : ∀ i, f (i+N)=f i) :
    (∑ i ∈ range N, f (a+i)) = ∑ i ∈ range N, f i := by
  have h₁ := sum_range_add f N a
  have h₂ := sum_range_add f a N
  rw [Nat.add_comm a N] at h₂
  have h₃ : (∑ i ∈ range a, f (N+i)) = ∑ i ∈ range a, f i := by
    apply sum_congr rfl
    intro i _
    rw [Nat.add_comm, hf]
  rw [h₃] at h₁
  linarith only [h₁,h₂]

private lemma sum_unfolded_phase (N : ℝ) (k : ℕ) :
    (∑ i ∈ range k, gS ((i:ℝ)/N)) =
      (k:ℝ)*(k-1)/(6*N)-(k:ℝ)*(k-1)*(2*k-1)/(12*N^2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    by_cases hN : N=0
    · simp [hN,gS]
    unfold gS
    field_simp
    ring

/-- The temporal mean of the binary phase is independent of the starting time
when the window is a whole period of the phase clock. -/
theorem q1b_phase_full_period_mean (a j : ℕ) :
    let N : ℕ := 2^(j+1)
    (∑ i ∈ range N, gS (phase (a+i) j))/(N:ℝ) =
      1/24-1/(12*(N:ℝ)^2) := by
  let Q : ℕ := 2^j
  have hQ : 0 < Q := by dsimp [Q]; positivity
  let N : ℕ := 2^(j+1)
  have hQN : N=Q+Q := by dsimp [N,Q]; rw [pow_succ]; omega
  have hNc : (N:ℝ)=(2:ℝ)^(j+1) := by simp [N]
  have hNr : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have he (k : ℕ) (hk : k<N) :
      phase k j=min ((k:ℝ)/N) (1-(k:ℝ)/N) := by
    unfold phase
    rw [←hNc, show (2:ℕ)^(j+1)=N from rfl, Nat.mod_eq_of_lt hk]
  have hl (i : ℕ) (hi : i ∈ range Q) :
      gS (phase i j)=gS ((i:ℝ)/N) := by
    have hir : (i:ℝ)≤Q := by exact_mod_cast (mem_range.mp hi).le
    have hn : (N:ℝ)=(Q:ℝ)+(Q:ℝ) := by exact_mod_cast hQN
    have hu : (i:ℝ)/N≤1/2 := (div_le_iff₀ hNr).mpr (by linarith only [hir,hn])
    rw [he i (by have := mem_range.mp hi; omega), min_eq_left (by linarith only [hu])]
  have hr (i : ℕ) (hi : i ∈ range Q) :
      gS (phase (Q+i) j)=gS (((Q-1-i+1:ℕ):ℝ)/N) := by
    have hiQ := mem_range.mp hi
    have hn : (N:ℝ)=(Q:ℝ)+(Q:ℝ) := by exact_mod_cast hQN
    have hk : (Q:ℝ)≤(Q:ℝ)+i := le_add_of_nonneg_right (by positivity)
    have hu : 1/2≤((Q:ℝ)+i)/N := (le_div_iff₀ hNr).mpr (by linarith only [hk,hn])
    rw [he (Q+i) (by omega),Nat.cast_add, min_eq_right (by linarith only [hu])]
    have ht : ((Q-1-i+1:ℕ):ℝ)=(Q:ℝ)-i := by
      rw [show Q-1-i+1=Q-i by omega, Nat.cast_sub hiQ.le]
    congr 1
    rw [ht]
    field_simp
    linarith only [hn]
  have hshift : (∑ i ∈ range Q, gS (((i+1:ℕ):ℝ)/N)) =
      (∑ i ∈ range Q, gS ((i:ℝ)/N)) + gS ((Q:ℝ)/N) := by
    have h₁ := sum_range_succ (fun i : ℕ => gS ((i:ℝ)/N)) Q
    have h₂ := sum_range_add (fun i : ℕ => gS ((i:ℝ)/N)) 1 Q
    rw [show 1+Q=Q+1 by omega] at h₂
    simp only [range_one, sum_singleton, Nat.cast_zero, zero_div, gS] at h₁ h₂ ⊢
    simp_rw [Nat.add_comm 1] at h₂
    norm_num at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  change (∑ i ∈ range N, gS (phase (a+i) j))/(N:ℝ)=_
  rw [sum_over_full_period (fun i => gS (phase i j)) N a
    (fun i => congrArg gS (phase_clock_periodic j i)),hQN,sum_range_add,
    sum_congr rfl hl,sum_congr rfl hr,
    sum_range_reflect (fun i : ℕ => gS (((i+1:ℕ):ℝ)/N)) Q,hshift,sum_unfolded_phase]
  have hn : (N:ℝ)=(Q:ℝ)+(Q:ℝ) := by exact_mod_cast hQN
  have hn' : ((Q+Q:ℕ):ℝ)=(Q:ℝ)+(Q:ℝ) := Nat.cast_add _ _
  have hqr : (0:ℝ)<Q := by exact_mod_cast hQ
  rw [hn,hn']
  unfold gS
  field_simp
  ring

theorem q1b_hScale_binary_period_mean (xs : ℕ → List ℝ)
    (hg : ∀ i, GreedyFrom B2 [] (xs i)) (hLen : ∀ i, (xs i).length=i) (a j : ℕ) :
    let N : ℕ := 2^(j+1)
    (∑ i ∈ range N, hScale (dyScale j) (xs (a+i)))/(N:ℝ) =
      1/24-1/(12*(N:ℝ)^2) := by
  simp_rw [q1b_hScale_binary_phase j (hg _), hLen]
  exact q1b_phase_full_period_mean a j

private lemma dyScale_sq_eq (j : ℕ) : dyScale j^2 = (1/4:ℝ)^(j+1) := by
  have hpow : ((2:ℝ)^(j+1))^2=(4:ℝ)^(j+1) := by
    rw [←pow_mul, Nat.mul_comm (j+1) 2, pow_mul]
    norm_num
  unfold dyScale
  rw [div_pow, one_pow, hpow]
  simpa only [one_pow] using (div_pow (1:ℝ) 4 (j+1)).symm

private lemma dyScale_sq_sum_le (M : ℕ) :
    (∑ j ∈ range M, dyScale j^2) ≤ (1/3:ℝ) := by
  have he : ∑ j ∈ range M, (1/4:ℝ)^(j+1) = (1-(1/4:ℝ)^M)/3 := by
    induction M with
    | zero => simp
    | succ M ih => rw [sum_range_succ, ih, pow_succ]; ring
  simp_rw [dyScale_sq_eq,he]
  linarith only [show 0≤(1/4:ℝ)^M by positivity]

/-- At alternating-bit times the coarse half of the bands already carries a
logarithmic amount of energy. -/
theorem q1b_binary_coarse_sum {L : ℕ} {xs : List ℝ}
    (hx : GreedyFrom B2 [] xs) (hn : 3*xs.length+1=2^(2*L)) :
    ((L-1:ℕ):ℝ)/18-1/54 ≤ ∑ j ∈ range (L-1), hScale (dyScale j) xs := by
  have h := sum_le_sum (s:=range (L-1))
    (fun j hj => q1b_coarse_binary_band_lower (j:=j) (by have := mem_range.mp hj; omega) hx hn)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,←sum_div] at h
  linarith only [h,dyScale_sq_sum_le (L-1)]

/-- A complete binary phase period has zero unweighted matched contact loss. -/
theorem q1b_binary_period_contact (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (hg : ∀ i, GreedyFrom B2 [] (xs i))
    (hLen : ∀ i, (xs i).length=i) (a j : ℕ) :
    let s := dyScale j
    let N := 2^(j+1)
    ∑ i ∈ range N, (q1bTentContact (2*s) (xs (a+i)) (x (a+i)) -
        q1bTentContact s (xs (a+i)) (x (a+i))) = (N:ℝ)*(s/3-s^2/2)/2 := by
  have hh := q1b_hScale_contact_window xs x hx a (2^(j+1))
    (dyScale_pos j) (dyScale_le_half j)
  rw [q1b_hScale_binary_phase j (hg _), q1b_hScale_binary_phase j (hg a),hLen,hLen,
    phase_clock_periodic] at hh
  dsimp only
  linarith only [hh]

/-- The binary phase excursion above the full-period average uses up to a
phase-independent part of the gap between the binary mean and the sharp cap. -/
theorem q1b_binary_period_endpoint_excess (xs : ℕ → List ℝ)
    (hg : ∀ i, GreedyFrom B2 [] (xs i)) (hLen : ∀ i, (xs i).length=i) (a j : ℕ) :
    let N := 2^(j+1)
    hScale (dyScale j) (xs (a+N)) -
       (∑ i ∈ range N, hScale (dyScale j) (xs (a+i)))/(N:ℝ) ≤
      1/72+1/(12*(N:ℝ)^2) := by
  dsimp only
  have h := q1b_hScale_binary_period_mean xs hg hLen a j
  dsimp only at h
  rw [h,q1b_hScale_binary_phase j (hg _)]
  linarith only [gS_le (phase (xs (a+2^(j+1))).length j)]

/-- At the near-maximizing phases the endpoint excess uses asymptotically
all of the slack between the binary period mean and the sharp cap. -/
theorem q1b_binary_period_endpoint_excess_lower (xs : ℕ → List ℝ)
    (hg : ∀ i, GreedyFrom B2 [] (xs i)) (hLen : ∀ i, (xs i).length=i) (a j : ℕ)
    (hclock : 2^(j+1) ∣ 3*(a+2^(j+1))+1) :
    let N : ℕ := 2^(j+1)
    1/72+1/(36*(N:ℝ)^2) ≤
      hScale (dyScale j) (xs (a+N)) -
       (∑ i ∈ range N, hScale (dyScale j) (xs (a+i)))/(N:ℝ) := by
  let N : ℕ := 2^(j+1)
  have hmean := q1b_hScale_binary_period_mean xs hg hLen a j
  have hlow := q1b_phase_lower_of_dvd (n:=a+N) (j:=j) hclock
  have hband := q1b_hScale_binary_phase j (hg (a+N))
  rw [hLen] at hband
  have hwidth : dyScale j=1/(N:ℝ) := by simp [dyScale,N]
  change _ ≤ hScale (dyScale j) (xs (a+N)) -
    (∑ i ∈ range N, hScale (dyScale j) (xs (a+i)))/(N:ℝ)
  rw [hmean,hband]
  rw [hwidth,div_pow,one_pow] at hlow
  have he : (1:ℝ)/(36*(N:ℝ)^2)=(1/(N:ℝ)^2)/36 := by ring
  have he' : (1:ℝ)/(12*(N:ℝ)^2)=(1/(N:ℝ)^2)/12 := by ring
  rw [he,he']
  linarith only [hlow]

end GreedyDiscrepancy.Circle

#print axioms GreedyDiscrepancy.Circle.q1b_hScale_binary_phase
#print axioms GreedyDiscrepancy.Circle.q1b_binary_backward_average_le
#print axioms GreedyDiscrepancy.Circle.q1b_hScale_binary_period_mean
#print axioms GreedyDiscrepancy.Circle.q1b_binary_coarse_sum
#print axioms GreedyDiscrepancy.Circle.q1b_binary_period_contact
#print axioms GreedyDiscrepancy.Circle.q1b_binary_period_endpoint_excess
#print axioms GreedyDiscrepancy.Circle.q1b_binary_period_endpoint_excess_lower
