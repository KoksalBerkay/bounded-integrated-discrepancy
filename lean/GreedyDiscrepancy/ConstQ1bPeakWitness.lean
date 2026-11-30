import GreedyDiscrepancy.ConstQ1bPeak
import GreedyDiscrepancy.ConstQ1bReverse
import GreedyDiscrepancy.EnergyDecayRanks

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Finset

private noncomputable def certificate (n : ℕ) : List ℝ :=
  match n with
  | 2 => [7/17,0]
  | 3 => [12/17,7/17,0]
  | 4 => [7/34,12/17,7/17,0]
  | 5 => [113/136,7/34,12/17,7/17,0]
  | 6 => [361/680,113/136,7/34,12/17,7/17,0]
  | 7 => [233/2040,361/680,113/136,7/34,12/17,7/17,0]
  | 8 => [1253/2040,233/2040,361/680,113/136,7/34,12/17,7/17,0]
  | _ => []

private lemma transfer_step {xs ys : List ℝ} {a : ℝ} (hp : ∀ t, pot B2 xs t=pot B2 ys t)
    (hs : IsStep B2 ys a) : IsStep B2 xs a := by
  intro t
  simp only [hp]
  exact hs t

private lemma ranked_step (D : ℤ) (as : List ℤ) (j : ℕ) {x : ℝ}
    (hD : 0<D) (hN : 0<as.length) (ho : as.Pairwise (·≤·))
    (hnorm : ∀ a∈as, 0≤a ∧ a<D) (hj : j≤as.length)
    (hmax : ∀ k≤as.length, rationalRankScore D as k ≤ rationalRankScore D as j)
    (hx : x=((rationalStepNum D as j % rationalStepDen D as : ℤ):ℝ)/rationalStepDen D as) :
    IsStep B2 (rationalSites D as) x := by
  apply (b2_rational_rank_step_iff hD hN ho hnorm x).2
  exact ⟨j,mem_range.mpr (by omega),by rw [hx,sub_self,Int.fract_zero],
    fun k hk => hmax k (by have hh := mem_range.mp hk; omega)⟩

private lemma cert_step_2 : IsStep B2 (certificate 2) (12/17) := by
  apply transfer_step (ys := rationalSites 17 [0,7])
  · intro t; norm_num [certificate,rationalSites,pot]; ring
  · apply ranked_step 17 [0,7] 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) ?_ ?_
    · intro k hk; change k≤2 at hk; interval_cases k <;> decide
    · norm_num [rationalStepNum,rationalStepDen]

private lemma cert_step_3 : IsStep B2 (certificate 3) (7/34) := by
  apply transfer_step (ys := rationalSites 17 [0,7,12])
  · intro t; norm_num [certificate,rationalSites,pot]; ring
  · apply ranked_step 17 [0,7,12] 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) ?_ ?_
    · intro k hk; change k≤3 at hk; interval_cases k <;> decide
    · norm_num [rationalStepNum,rationalStepDen]

private lemma cert_step_4 : IsStep B2 (certificate 4) (113/136) := by
  apply transfer_step (ys := rationalSites 34 [0,7,14,24])
  · intro t; norm_num [certificate,rationalSites,pot]; ring
  · apply ranked_step 34 [0,7,14,24] 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) ?_ ?_
    · intro k hk; change k≤4 at hk; interval_cases k <;> decide
    · norm_num [rationalStepNum,rationalStepDen]

private lemma cert_step_5 : IsStep B2 (certificate 5) (361/680) := by
  apply transfer_step (ys := rationalSites 136 [0,28,56,96,113])
  · intro t; norm_num [certificate,rationalSites,pot]; ring
  · apply ranked_step 136 [0,28,56,96,113] 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) ?_ ?_
    · intro k hk; change k≤5 at hk; interval_cases k <;> decide
    · norm_num [rationalStepNum,rationalStepDen]

private lemma cert_step_6 : IsStep B2 (certificate 6) (233/2040) := by
  apply transfer_step (ys := rationalSites 680 [0,140,280,361,480,565])
  · intro t; norm_num [certificate,rationalSites,pot]; ring
  · apply ranked_step 680 [0,140,280,361,480,565] 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) ?_ ?_
    · intro k hk; change k≤6 at hk; interval_cases k <;> decide
    · norm_num [rationalStepNum,rationalStepDen]

private lemma cert_step_7 : IsStep B2 (certificate 7) (1253/2040) := by
  apply transfer_step (ys := rationalSites 2040 [0,233,420,840,1083,1440,1695])
  · intro t; norm_num [certificate,rationalSites,pot]; ring
  · apply ranked_step 2040 [0,233,420,840,1083,1440,1695] 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) ?_ ?_
    · intro k hk; change k≤7 at hk; interval_cases k <;> decide
    · norm_num [rationalStepNum,rationalStepDen]

private lemma unit_B2_diff (x y : ℝ) (hx₀ : 0≤x) (hx₁ : x≤1)
    (hy₀ : 0≤y) (hy₁ : y≤1) : B2 (x-y)=(x-y)^2-|x-y|+1/6 := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),B2_eq_on (by linarith) (by linarith)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h),show x-y= -(y-x) by ring,B2_neg,
      B2_eq_on (by linarith) (by linarith)]
    ring

local macro "cert_energy" : tactic => `(tactic|
  (simp (disch := norm_num) only [certificate,energy,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,unit_B2_diff] <;> norm_num))

private lemma e_cert_2 : energy (certificate 2)=158/867 := by cert_energy
private lemma e_cert_3 : energy (certificate 3)=107/578 := by cert_energy
private lemma e_cert_4 : energy (certificate 4)=343/1734 := by cert_energy
private lemma e_cert_7 : energy (certificate 7)=7789/34680 := by cert_energy
private lemma e_cert_8 : energy (certificate 8)=413/1445 := by cert_energy

/-- For the two-point seed `{0,7/17}` the record jump between sizes four and eight
can exceed `1/18` by a fixed amount. -/
theorem q1b_record_counterexample :
    ∃ xs : ℕ → List ℝ,
      xs 2 = [7/17,0] ∧
      (∀ n, 2≤n → n<8 → ∃ a, xs (n+1)=a::xs n ∧ IsStep B2 (xs n) a) ∧
      (∀ n, 2≤n → n≤4 → energy (xs n) ≤ 343/1734) ∧
      energy (xs 8)-343/1734=763/8670 ∧ (1:ℝ)/18<763/8670 := by
  refine ⟨certificate,rfl,?_,?_,?_,by norm_num⟩
  · intro n h₁ h₂
    interval_cases n
    · exact ⟨_,rfl,cert_step_2⟩
    · exact ⟨_,rfl,cert_step_3⟩
    · exact ⟨_,rfl,cert_step_4⟩
    · exact ⟨_,rfl,cert_step_5⟩
    · exact ⟨_,rfl,cert_step_6⟩
    · exact ⟨_,rfl,cert_step_7⟩
  · intro n h₁ h₂
    interval_cases n
    · rw [e_cert_2]; norm_num
    · rw [e_cert_3]; norm_num
    · rw [e_cert_4]
  · rw [e_cert_8]; norm_num

private lemma cert_step (n : ℕ) (h₁ : 2≤n) (h₂ : n<8) :
    ∃ a, certificate (n+1)=a::certificate n ∧ IsStep B2 (certificate n) a := by
  interval_cases n
  · exact ⟨_,rfl,cert_step_2⟩
  · exact ⟨_,rfl,cert_step_3⟩
  · exact ⟨_,rfl,cert_step_4⟩
  · exact ⟨_,rfl,cert_step_5⟩
  · exact ⟨_,rfl,cert_step_6⟩
  · exact ⟨_,rfl,cert_step_7⟩

private lemma half_pow_lower (d : ℕ) : (-1/2:ℝ) ≤ (-1/2:ℝ)^d := by
  cases d with
  | zero => norm_num
  | succ d =>
    have h : |(-1/2:ℝ)^(d+1)| ≤ 1/2 := by
      rw [abs_pow,show |(-1/2:ℝ)|=1/2 by norm_num,pow_succ]
      have hb : (1/2:ℝ)^d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith only [mul_le_mul_of_nonneg_right hb (by norm_num : (0:ℝ)≤1/2)]
    linarith only [neg_le_abs ((-1/2:ℝ)^(d+1)),h]

private lemma binary_jump_late (d : ℕ) : q1bBinaryRecord (d+3)-q1bBinaryRecord (d+2) ≤ 1/16 := by
  change q1bBinaryRecord (d+2+1)-q1bBinaryRecord (d+2) ≤ _
  rw [q1b_binary_record_increment,pow_add]
  norm_num
  linarith only [half_pow_lower d]

private lemma lifted_peak_gap (d : ℕ) :
    q1bRefinedPeak d (energy (certificate 3)) (energy (certificate 4)) + 4421/69360 ≤
      q1bRefinedPeak d (energy (certificate 7)) (energy (certificate 8)) := by
  rw [e_cert_3,e_cert_4,e_cert_7,e_cert_8,q1b_refined_peak_formula,q1b_refined_peak_formula]
  · norm_num [max_eq_right,abs_of_nonpos]
    linarith only [half_pow_lower d]
  all_goals norm_num [abs_of_nonpos]

private lemma half_member {xs : List ℝ} {a : ℝ} (h : a∈xs) : a/2 ∈ q1bLiftList xs := by
  unfold q1bLiftList
  exact List.mem_flatMap.mpr ⟨a,h,by simp⟩

private lemma nondyadic_seventeenth (J : ℕ) : ¬ ∃ z : ℤ, (2:ℝ)^J*(7/17)=z := by
  rintro ⟨z,hz⟩
  have hcop : IsCoprime (17:ℤ) ((2:ℤ)^J) := (show IsCoprime (17:ℤ) 2 from ⟨1,-8,by decide⟩).pow_right
  obtain ⟨a,b,hab⟩ := hcop
  have hb := congrArg (fun w : ℤ => (w:ℝ)) hab
  push_cast at hb
  have he : (7/17:ℝ)=((a*7+b*z:ℤ):ℝ) := by
    push_cast
    calc
      _ = ((a:ℝ)*17+(b:ℝ)*2^J)*(7/17:ℝ) := by rw [hb,one_mul]
      _ = _ := by rw [add_mul,mul_assoc,mul_assoc,hz]; ring
  have hl : (0:ℤ)<a*7+b*z := by exact_mod_cast (show (0:ℝ)<((a*7+b*z:ℤ):ℝ) by linarith only [he])
  have hu : a*7+b*z<(1:ℤ) := by exact_mod_cast (show ((a*7+b*z:ℤ):ℝ)<(1:ℝ) by linarith only [he])
  omega

private lemma lifted_seed_nonaligned (d : ℕ) : ¬ Q1bBinaryAligned ((q1bLiftList^[d]) [7/17,0]) := by
  let zs := (q1bLiftList^[d]) ([7/17,0] : List ℝ)
  intro h
  have hmem (d : ℕ) : (0:ℝ)∈(q1bLiftList^[d]) [7/17,0] ∧
      (7/17:ℝ)/(2:ℝ)^d∈(q1bLiftList^[d]) [7/17,0] := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Function.iterate_succ',Function.comp_apply,pow_succ,← div_div]
      exact ⟨by simpa only [zero_div] using half_member ih.1,half_member ih.2⟩
  obtain ⟨z,hz⟩ := q1b_aligned_pair_dyadic h (hmem d).2 (hmem d).1
  change (2:ℝ)^zs.length*((7/17:ℝ)/(2:ℝ)^d-0)=z at hz
  rw [sub_zero] at hz
  apply nondyadic_seventeenth zs.length
  refine ⟨z*(2:ℤ)^d,?_⟩
  push_cast
  rw [← hz,mul_assoc,div_mul_cancel₀ _ (by positivity : ((2:ℝ)^d)≠0)]

/-- The finite deficit decrease survives lifting to arbitrarily late octave
indices in the class of nonaligned seeds. The seed size grows with the lift depth. -/
theorem q1b_record_lifted_counterexample (d : ℕ) :
    let H := (2:ℕ)^d
    ∃ ys : ℕ → List ℝ, ¬ Q1bBinaryAligned (ys (2*H)) ∧
      (∀ n, 2*H≤n → n≤8*H → (ys n).length=n) ∧
      (∀ n, 2*H≤n → n<8*H → ∃ a, ys (n+1)=a::ys n ∧ IsStep B2 (ys n) a) ∧
      ∃ t, 4*H<t ∧ t≤8*H ∧ ∀ s, 2*H≤s → s≤4*H →
        energy (ys s)+4421/69360 ≤ energy (ys t) ∧
        q1bBinaryRecord (d+3)-energy (ys t) < q1bBinaryRecord (d+2)-energy (ys s) := by
  let H := (2:ℕ)^d
  let f (n : ℕ) := energy (certificate n)
  have hH : 0<H := by dsimp [H]; positivity
  obtain ⟨ys,hseed,hvals,hsteps⟩ := q1b_repeated_lift_finite_trace certificate 2 8 cert_step d
  change ys (H*2) = (q1bLiftList^[d]) [7/17,0] at hseed
  have hvals' (n : ℕ) (hl : 2*H≤n) (hu : n≤8*H) :
      energy (ys n)=q1bRepeatedLift f d n := hvals n (by omega) (by omega)
  have hm : ¬ Q1bBinaryAligned (ys (2*H)) := by
    rw [show 2*H=H*2 by omega,hseed]
    exact lifted_seed_nonaligned d
  have hslen (k : ℕ) : ((q1bLiftList^[k]) ([7/17,0] : List ℝ)).length = 2^k*2 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ',Function.comp_apply,(q1bLiftList_rel _).length_eq,ih,pow_succ']
      ring
  have hbase : (ys (2*H)).length=2*H := by
    rw [show 2*H=H*2 by omega,hseed,hslen]
  have htrace (n : ℕ) (hn : 2*H≤n) : n≤8*H → (ys n).length=n := by
    induction n, hn using Nat.le_induction with
    | base => intro _; exact hbase
    | succ n hn ih =>
      intro hN
      obtain ⟨a,ha,_⟩ := hsteps n (by omega) (by omega)
      rw [ha,List.length_cons,ih (by omega)]
  refine ⟨ys,hm,htrace,fun n hl hu => hsteps n (by omega) (by omega),?_⟩
  obtain ⟨i,hi,he⟩ := (q1b_refined_peak_spec d f 7).2
  have hti : 4*H<H*7+i := by omega
  have htu : H*7+i≤8*H := by change i≤H at hi; omega
  refine ⟨H*7+i,hti,htu,fun s hs hS => ?_⟩
  have hnew : energy (ys (H*7+i))=q1bRefinedPeak d (f 7) (f 8) := by
    rw [hvals' _ (by omega) htu]
    exact he
  have hold : energy (ys s)≤q1bRefinedPeak d (f 3) (f 4) := by
    rw [hvals' _ hs (by omega)]
    by_cases hs' : s≤3*H
    · have h := (q1b_refined_peak_spec d f 2).1 (s-2*H) (by change s-2*H≤H; omega)
      have heq : (2:ℕ)^d*2+(s-2*H)=s := by change H*2+(s-2*H)=s; omega
      rw [heq] at h
      have ha : f 2≤f 3 := by dsimp [f]; rw [e_cert_2,e_cert_3]; norm_num
      have hb : f 3≤f 4 := by dsimp [f]; rw [e_cert_3,e_cert_4]; norm_num
      exact h.trans (q1b_refined_peak_mono d ha hb)
    · have h := (q1b_refined_peak_spec d f 3).1 (s-3*H) (by change s-3*H≤H; omega)
      have heq : (2:ℕ)^d*3+(s-3*H)=s := by change H*3+(s-3*H)=s; omega
      rwa [heq] at h
  have hgap := lifted_peak_gap d
  change q1bRefinedPeak d (f 3) (f 4)+4421/69360≤q1bRefinedPeak d (f 7) (f 8) at hgap
  have hpeak : energy (ys s)+4421/69360 ≤ energy (ys (H*7+i)) := by linarith only [hnew,hold,hgap]
  exact ⟨hpeak,by linarith only [hpeak,binary_jump_late d]⟩

#print axioms q1b_record_counterexample
#print axioms q1b_record_lifted_counterexample

end GreedyDiscrepancy.Circle
