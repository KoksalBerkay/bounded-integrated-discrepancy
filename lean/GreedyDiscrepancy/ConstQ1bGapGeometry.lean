import GreedyDiscrepancy.EnergyDecayAge
import GreedyDiscrepancy.EnergyDecayRanks
import GreedyDiscrepancy.EnergySharpCells

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open MeasureTheory Set Filter Finset

private lemma gap_Kp_linear {xs : List ℝ} {a g t : ℝ}
    (hgap : ∀ y∈xs, ¬ InGap a (a+g) y) (ht : t∈Ico (0:ℝ) g) :
    Kp xs (a+t)=Kp xs a-(xs.length:ℝ)*t := by
  have ht₀ : 0≤t := ht.1
  have ht₁ : t<g := ht.2
  induction xs with
  | nil => simp [Kp]
  | cons y ys ih =>
    obtain ⟨k,hk₀,hk₁⟩ := (lift_or_cell a (a+g) y (by linarith)).resolve_left
      (hgap y (List.mem_cons_self ..))
    have hf₀ : Int.fract (a-y)=a-y-k := by
      calc
        Int.fract (a-y) = Int.fract ((a-y-k)+(k:ℝ)) := congrArg Int.fract (by ring)
        _ = a-y-k := by
          rw [Int.fract_add_intCast]
          exact Int.fract_eq_self.mpr ⟨by linarith only [hk₀],by linarith only [hk₁,ht₀,ht₁]⟩
    have hf : Int.fract (a+t-y)=a+t-y-k := by
      calc
        Int.fract (a+t-y) = Int.fract ((a+t-y-k)+(k:ℝ)) := congrArg Int.fract (by ring)
        _ = a+t-y-k := by
          rw [Int.fract_add_intCast]
          exact Int.fract_eq_self.mpr ⟨by linarith only [hk₀,ht₀],by linarith only [hk₁,ht₁]⟩
    have h := ih fun u hu => hgap u (List.mem_cons_of_mem _ hu)
    change (1/2-Int.fract (a+t-y))+Kp ys (a+t) =
      (1/2-Int.fract (a-y))+Kp ys a-((y::ys).length:ℝ)*t
    simp only [hf₀,hf,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [h]

private lemma Kp_gap_comp {xs : List ℝ} {a g : ℝ} (hg : 0<g)
    (hgap : ∀ y∈xs, ¬ InGap a (a+g) y) :
    (∀ t∈Icc (0:ℝ) g, Qp xs (a+t) - Qp xs a = Kp xs a*t-(xs.length:ℝ)*t^2/2) ∧
    (∫ x in a..a+g, Kp xs x^2) = ∫ t in (0:ℝ)..g, (Kp xs a-(xs.length:ℝ)*t)^2 := by
  constructor
  · intro t ht
    have he : (∫ u in (0:ℝ)..t, Kp xs (a+u)) =
        ∫ u in (0:ℝ)..t, Kp xs a-(xs.length:ℝ)*u := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [(Set.countable_singleton g).ae_notMem volume] with u hu hmem
      rw [uIoc_of_le ht.1] at hmem
      exact gap_Kp_linear hgap ⟨hmem.1.le,lt_of_le_of_ne (hmem.2.trans ht.2) hu⟩
    have hlin : IntervalIntegrable (fun u : ℝ => (xs.length:ℝ)*u) volume 0 t :=
      (by fun_prop : Continuous fun u : ℝ => (xs.length:ℝ)*u).intervalIntegrable _ _
    rw [intervalIntegral.integral_comp_add_left,add_zero,integral_Kp_eq_Qp_sub,
      intervalIntegral.integral_sub intervalIntegrable_const hlin,
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id] at he
    simp only [sub_zero,smul_eq_mul,zero_pow (by decide : (2:ℕ)≠0)] at he
    linear_combination he
  · rw [← show (∫ t in (0:ℝ)..g, Kp xs (a+t)^2) = ∫ x in a..a+g, Kp xs x^2 by
      simpa only [zero_add,add_zero] using
        (intervalIntegral.integral_comp_add_left (f:=fun x => Kp xs x^2) (a:=0) (b:=g) a)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_singleton g).ae_notMem volume] with t ht hmem
    rw [uIoc_of_le hg.le] at hmem
    rw [gap_Kp_linear hgap ⟨hmem.1.le,lt_of_le_of_ne hmem.2 ht⟩]

/-- Exact potential parabola on an empty gap, including both endpoints. -/
theorem q1b_gap_potential_parabola {xs : List ℝ} {a g t : ℝ} (hg : 0<g)
    (hgap : ∀ y∈xs, ¬ InGap a (a+g) y) (ht : t∈Icc (0:ℝ) g) :
    pot B2 xs (a+t) =
      (1-t/g)*pot B2 xs a+(t/g)*pot B2 xs (a+g)-(xs.length:ℝ)*t*(g-t) := by
  have hform := (Kp_gap_comp hg hgap).1
  have hg' := congrArg (fun x : ℝ => t*x) (hform g ⟨hg.le,le_rfl⟩)
  have ht' := congrArg (fun x : ℝ => g*x) (hform t ht)
  simp only [Qp] at hg' ht'
  field_simp [hg.ne']
  linear_combination -2*ht'+2*hg'

/-- At a greedy point in a gap, the tilt fixes the offset from the midpoint
and contributes an exact square to the depth. -/
theorem q1b_gap_greedy_vertex {xs : List ℝ} {a g t : ℝ}
    (hgap : ∀ y∈xs, ¬ InGap a (a+g) y) (ht : 0<t) (htg : t<g)
    (hn : 0<xs.length) (hx : IsStep B2 xs (a+t)) :
    let n : ℝ := xs.length
    let A := pot B2 xs a
    let B := pot B2 xs (a+g)
    t=g/2-(B-A)/(2*n*g) ∧
      pot B2 xs (a+t)=(A+B)/2-n*g^2/4-(B-A)^2/(4*n*g^2) := by
  let n : ℝ := xs.length
  let A := pot B2 xs a
  let B := pot B2 xs (a+g)
  have hnr : 0<n := by
    dsimp only [n]
    exact_mod_cast hn
  have hg := ht.trans htg
  have hK := gap_Kp_linear hgap ⟨ht.le,htg⟩
  rw [Kp_eq_zero_of_isStep hx] at hK
  have hgQ := (Kp_gap_comp hg hgap).1 g ⟨hg.le,le_rfl⟩
  change -B/2- -A/2=Kp xs a*g-n*g^2/2 at hgQ
  have hD : 0<2*n*g := by positivity
  have hv : t=g/2-(B-A)/(2*n*g) := by
    have hh : (B-A)/(2*n*g)=g/2-t := by
      apply (div_eq_iff hD.ne').2
      linear_combination -2*hgQ+2*g*hK
    linarith only [hh]
  refine ⟨hv,?_⟩
  have hp := q1b_gap_potential_parabola hg hgap ⟨ht.le,htg.le⟩
  change pot B2 xs (a+t)=(1-t/g)*A+(t/g)*B-n*t*(g-t) at hp
  change pot B2 xs (a+t)=(A+B)/2-n*g^2/4-(B-A)^2/(4*n*g^2)
  rw [hp,hv]
  field_simp [hg.ne',hnr.ne']
  ring

private lemma squared_linear_integral (c n g : ℝ) :
    (∫ t in (0:ℝ)..g, (c-n*t)^2) = c^2*g-c*n*g^2+n^2*g^3/3 := by
  let F : ℝ → ℝ := fun t => c^2*t-c*n*t^2+n^2*t^3/3
  have hd (t : ℝ) : HasDerivAt F ((c-n*t)^2) t := by
    refine (((((hasDerivAt_id t).const_mul (c^2)).sub
      ((hasDerivAt_pow 2 t).const_mul (c*n))).add
      (((hasDerivAt_pow 3 t).const_mul (n^2)).div_const 3))).congr_deriv ?_
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous fun t : ℝ => (c-n*t)^2).intervalIntegrable 0 g)]
  simp only [F]
  ring

/-- The gap energy is the sum of its squared mean slope and a cubic term
depending only on its length. -/
theorem q1b_gap_energy_formula {xs : List ℝ} {a g : ℝ} (hg : 0<g)
    (hgap : ∀ y∈xs, ¬ InGap a (a+g) y) :
    2*(∫ x in a..a+g, Kp xs x^2) =
      2*g*((Qp xs (a+g)-Qp xs a)/g)^2+(xs.length:ℝ)^2*g^3/6 := by
  obtain ⟨hQ,hI⟩ := Kp_gap_comp hg hgap
  have h := hQ g ⟨hg.le,le_rfl⟩
  have hsec : (Qp xs (a+g)-Qp xs a)/g=Kp xs a-(xs.length:ℝ)*g/2 := by
    apply (div_eq_iff hg.ne').2
    linear_combination h
  rw [hI,squared_linear_integral,hsec]
  ring

private lemma arc_ranked_step (D : ℤ) (as : List ℤ) (j : ℕ) {x : ℝ}
    (hD : 0<D) (hN : 0<as.length) (ho : as.Pairwise (·≤·))
    (hnorm : ∀ a∈as, 0≤a ∧ a<D) (hj : j≤as.length)
    (hmax : ∀ k≤as.length, rationalRankScore D as k ≤ rationalRankScore D as j)
    (hx : x=((rationalStepNum D as j % rationalStepDen D as : ℤ):ℝ)/rationalStepDen D as) :
    IsStep B2 (rationalSites D as) x := by
  apply (b2_rational_rank_step_iff hD hN ho hnorm x).2
  exact ⟨j,mem_range.mpr (by omega),by rw [hx,sub_self,Int.fract_zero],
    fun k hk => hmax k (by have hh := mem_range.mp hk; omega)⟩

private lemma arc_transfer_step {xs ys : List ℝ} {a : ℝ} (hp : ∀ t, pot B2 xs t=pot B2 ys t)
    (hs : IsStep B2 ys a) : IsStep B2 xs a := by
  intro t
  simp only [hp]
  exact hs t

private noncomputable def thirdsCert : ℕ → List ℝ
  | 2 => [1/3,0]
  | 3 => [2/3,1/3,0]
  | 4 => [5/6,2/3,1/3,0]
  | 5 => [5/24,5/6,2/3,1/3,0]
  | 6 => [61/120,5/24,5/6,2/3,1/3,0]
  | 7 => [11/120,61/120,5/24,5/6,2/3,1/3,0]
  | _ => []

private lemma thirds_step_2 : IsStep B2 (thirdsCert 2) (2/3) := by
  apply arc_transfer_step (ys:=rationalSites 3 [0,1])
  · intro t; norm_num [thirdsCert,rationalSites,pot]; ring
  apply arc_ranked_step 3 [0,1] 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro k hk; change k≤2 at hk; interval_cases k <;> decide
  · norm_num [rationalStepNum,rationalStepDen]

private lemma thirds_step_3 : IsStep B2 (thirdsCert 3) (5/6) := by
  apply arc_transfer_step (ys:=rationalSites 3 [0,1,2])
  · intro t; norm_num [thirdsCert,rationalSites,pot]; ring
  apply arc_ranked_step 3 [0,1,2] 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro k hk; change k≤3 at hk; interval_cases k <;> decide
  · norm_num [rationalStepNum,rationalStepDen]

private lemma thirds_step_4 : IsStep B2 (thirdsCert 4) (5/24) := by
  apply arc_transfer_step (ys:=rationalSites 6 [0,2,4,5])
  · intro t; norm_num [thirdsCert,rationalSites,pot]; ring
  apply arc_ranked_step 6 [0,2,4,5] 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro k hk; change k≤4 at hk; interval_cases k <;> decide
  · norm_num [rationalStepNum,rationalStepDen]

private lemma thirds_step_5 : IsStep B2 (thirdsCert 5) (61/120) := by
  apply arc_transfer_step (ys:=rationalSites 24 [0,5,8,16,20])
  · intro t; norm_num [thirdsCert,rationalSites,pot]; ring
  apply arc_ranked_step 24 [0,5,8,16,20] 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro k hk; change k≤5 at hk; interval_cases k <;> decide
  · norm_num [rationalStepNum,rationalStepDen]

private lemma thirds_step_6 : IsStep B2 (thirdsCert 6) (11/120) := by
  apply arc_transfer_step (ys:=rationalSites 120 [0,25,40,61,80,100])
  · intro t; norm_num [thirdsCert,rationalSites,pot]; ring
  apply arc_ranked_step 120 [0,25,40,61,80,100] 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro k hk; change k≤6 at hk; interval_cases k <;> decide
  · norm_num [rationalStepNum,rationalStepDen]

private lemma thirds_step_7 : IsStep B2 (thirdsCert 7) (71/120) := by
  apply arc_transfer_step (ys:=rationalSites 120 [0,11,25,40,61,80,100])
  · intro t; norm_num [thirdsCert,rationalSites,pot]; ring
  apply arc_ranked_step 120 [0,11,25,40,61,80,100] 5 (by decide) (by decide) (by decide)
    (by decide) (by decide)
  · intro k hk; change k≤7 at hk; interval_cases k <;> decide
  · norm_num [rationalStepNum,rationalStepDen]

/-- From the two-point seed `{0, 1/3}`, a greedy step splits an arc of
length `19/120` while an empty arc of length `21/120` is available. -/
theorem q1b_greedy_shorter_gap :
    let xs : List ℝ := [11/120,61/120,5/24,5/6,2/3,1/3,0]
    GreedyFrom B2 [1/3,0] xs ∧ IsStep B2 xs (71/120) ∧
    (∀ y ∈ xs, ¬ ((61:ℝ)/120<y ∧ y<80/120)) ∧
    (∀ y ∈ xs, ¬ ((40:ℝ)/120<y ∧ y<61/120)) ∧
    (61:ℝ)/120 < 71/120 ∧ (71:ℝ)/120 < 80/120 ∧ (80:ℝ)/120-61/120 < 61/120-40/120 := by
  have hG : GreedyFrom B2 [1/3,0] (thirdsCert 7) := by
    exact ((((GreedyFrom.base.step thirds_step_2).step thirds_step_3).step thirds_step_4).step
      thirds_step_5).step thirds_step_6
  refine ⟨hG,thirds_step_7,?_,?_,by norm_num,by norm_num,by norm_num⟩
  all_goals
    intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma arc_B2_abs_diff (x y : ℝ) (hx₀ : 0≤x) (hx₁ : x≤1)
    (hy₀ : 0≤y) (hy₁ : y≤1) : B2 (x-y)=(x-y)^2-|x-y|+1/6 := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),B2_eq_on (by linarith) (by linarith)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h),show x-y= -(y-x) by ring,B2_neg,
      B2_eq_on (by linarith) (by linarith)]
    ring

/-- Two circular orders of the gap multiset `[1/6,1/6,1/3,1/3]` have distinct energies. -/
theorem q1b_same_gap_lengths_energy_difference :
    energy [0,1/6,1/3,2/3]-energy [0,1/6,1/2,2/3]=1/18 := by
  simp (disch := norm_num) only [energy,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    arc_B2_abs_diff]
  norm_num

#print axioms q1b_gap_potential_parabola
#print axioms q1b_gap_greedy_vertex
#print axioms q1b_gap_energy_formula
#print axioms q1b_greedy_shorter_gap
#print axioms q1b_same_gap_lengths_energy_difference

end GreedyDiscrepancy.Circle
