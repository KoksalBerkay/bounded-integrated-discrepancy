import GreedyDiscrepancy.ConstQ1bPhysicalBox
import GreedyDiscrepancy.ConstQ1bGridPerturb

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Filter Fourier Finset

private lemma split_greedy_prefix {S A : List ℝ} (U : List ℝ)
    (h : GreedyFrom B2 S (U++A)) (hS : S.length ≤ A.length) :
    GreedyFrom B2 S A ∧ GreedyFrom B2 A (U++A) := by
  induction U with
  | nil => exact ⟨h,.base⟩
  | cons u U ih =>
    have ht : S.length < (u::(U++A)).length := by simp; omega
    have h' : GreedyFrom B2 S (u::(U++A)) := h
    have hs : GreedyFrom B2 S (U++A) ∧ IsStep B2 (U++A) u := by
      cases h' with
      | base => omega
      | step h hx => exact ⟨h,hx⟩
    exact ⟨(ih hs.1).1,(ih hs.1).2.step hs.2⟩

private lemma isStep_int_shift {L : List ℝ} {y : ℝ} (h : IsStep B2 L y) (k : ℤ) :
    IsStep B2 L (y+(k:ℝ)) := by
  intro v
  rw [pot_int_shift_of_periodic B2_add_one]
  exact h v

private lemma Kp_int_shift (B : List ℝ) (y : ℝ) (k : ℤ) :
    Kp B (y+(k:ℝ))=Kp B y := by
  simp only [Kp_eq_saw]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [show y+(k:ℝ)-x=y-x+(k:ℝ) by ring,saw_add_int]

/-- The old prefix has bounded box seminorm at the matched resolution.
The comparison is independent of the ratio of the seed prefix to the window. -/
theorem q1b_matched_old_box {init A G Z : List ℝ} {j d : ℕ} {δ : ℝ}
    (hA : GreedyFrom B2 init A) (hG : GreedyFrom B2 A (G++A))
    (hZ : GreedyFrom B2 [] Z) (hZlen : Z.length=2^j) (hδ : δ<1/4)
    (hm : List.Forall₂ (fun x z : ℝ => ∃ k : ℤ, |x-z-(k:ℝ)|≤δ/(2:ℝ)^j) G Z)
    (hd : d≤j) :
    Real.sqrt (q1bBoxEnergy (pot B2 A) (1/2^d)) ≤ 21+2*(init.length:ℝ) := by
  by_cases hzero : j=0
  · have hd0 : d=0 := by omega
    rw [hd0,show (1:ℝ)/2^0=1 by norm_num,
      q1b_box_energy_eq_zero_of_period (pot_periodic B2_add_one A),Real.sqrt_zero]
    positivity
  let H : ℝ := 2^j
  let g : ℝ := (3/2)/H
  let h : ℝ := 1/2^d
  have hH : 0 < H := by dsimp [H]; positivity
  have hh : 0 < h := by dsimp [h]; positivity
  have hH₂ : 2≤H := by
    dsimp [H]
    calc (2:ℝ) = 2^1 := by norm_num
      _ ≤ 2^j := pow_le_pow_right₀ (by norm_num) (by omega)
  have hg₁ : g ≤ 1 := by
    dsimp [g]; exact (div_le_one hH).2 (by linarith only [hH₂])
  have hhg : g/h ≤ 3/2 := by
    apply (div_le_iff₀ hh).2
    have hp : (2:ℝ)^d ≤ H := pow_le_pow_right₀ (by norm_num) hd
    have hs := one_div_le_one_div_of_le (show 0<(2:ℝ)^d by positivity) hp
    change 1/H ≤ h at hs
    have ht := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤3/2)
    simpa only [g,mul_one_div] using ht
  obtain ⟨r,hr,hcover,hgap,hrange⟩ := q1b_matched_full_grid_node_chain hZ hZlen hδ hm
  have hrow (i : ℤ) : ∃ B : List ℝ, (∀ p ∈ B, p∈G) ∧ (B.length:ℝ)≤H ∧
      IsStep B2 (B++A) (r i) ∧ |Kp B (r i)|≤1/2 := by
    obtain ⟨y,hy,k,he⟩ := (hrange (r i)).1 ⟨i,rfl⟩
    obtain ⟨B,hB,hlen,hstep,hK⟩ := q1b_matched_block_step_data hG hZ hZlen.le hδ hm y hy
    refine ⟨B,hB,?_,?_,?_⟩
    · dsimp [H]; exact_mod_cast hlen
    · rw [he]; exact isStep_int_shift hstep k
    · rw [he,Kp_int_shift]; exact hK
  have hclean (i : ℤ) (B : List ℝ) (hB : ∀ p∈B,p∈G) (z : ℝ) (hz : z∈B) (k : ℤ) :
      z+(k:ℝ) ∉ Set.Ioo (r i) (r (i+1)) := by
    intro hbad
    obtain ⟨t,ht⟩ := (hrange (z+(k:ℝ))).2 ⟨z,hB z hz,k,rfl⟩
    rw [← ht] at hbad
    have h₁ := hr.lt_iff_lt.1 hbad.1
    have h₂ := hr.lt_iff_lt.1 hbad.2
    omega
  have hL (i : ℤ) (x : ℝ) (hl : r i≤x) (hu : x≤r (i+1)) :
      pot B2 A (r i)-(5/2)*(x-r i) ≤ pot B2 A x := by
    obtain ⟨B,hB,hlen,hstep,hK⟩ := hrow i
    have hdist : |x-r i| ≤ g := by
      rw [abs_of_nonneg (sub_nonneg.mpr hl)]
      exact (sub_le_sub_right hu _).trans (hgap i)
    have hc (z : ℝ) (hz : z∈B) (k : ℤ) :
        z+(k:ℝ) ∉ Set.Ioo (min (r i) x) (max (r i) x) := by
      rw [min_eq_left hl,max_eq_right hl]
      exact fun hbad => hclean i B hB z hz k ⟨hbad.1,hbad.2.trans_le hu⟩
    have hv := q1b_old_contact_bracket_gap hH hstep hK hlen hdist hc
    rwa [abs_of_nonneg (sub_nonneg.mpr hl)] at hv
  have hR (i : ℤ) (x : ℝ) (hl : r i≤x) (hu : x≤r (i+1)) :
      pot B2 A (r (i+1))-(5/2)*(r (i+1)-x) ≤ pot B2 A x := by
    obtain ⟨B,hB,hlen,hstep,hK⟩ := hrow (i+1)
    have hdist : |x-r (i+1)| ≤ g := by
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hu)]
      exact (sub_le_sub_left hl _).trans (hgap i)
    have hc (z : ℝ) (hz : z∈B) (k : ℤ) :
        z+(k:ℝ) ∉ Set.Ioo (min (r (i+1)) x) (max (r (i+1)) x) := by
      rw [min_eq_right hu,max_eq_left hu]
      exact fun hbad => hclean i B hB z hz k ⟨hl.trans_lt hbad.1,hbad.2⟩
    have hv := q1b_old_contact_bracket_gap hH hstep hK hlen hdist hc
    rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hu)] at hv
  have hE := q1b_old_box_of_contact_nodes hA r hr hh (show 0≤g by dsimp [g]; positivity)
    hg₁ (by norm_num : (0:ℝ)≤5/2) hcover hgap hL hR
  let m : ℝ := init.length
  let S : ℝ := 5/2+(2*(5/2)+2*((5/2)+1+m/2))*g/h
  have hbound : S ≤ 21+2*m := by
    have hm : 0≤m := by dsimp [m]; positivity
    have ht := mul_le_mul_of_nonneg_left hhg
      (show 0≤2*(5/2)+2*((5/2)+1+m/2) by positivity)
    rw [← mul_div_assoc] at ht
    dsimp [S]
    nlinarith only [ht,hm]
  have hs : 0≤S := by dsimp [S,g,h,m]; positivity
  have hE' : q1bBoxEnergy (pot B2 A) h ≤ S^2/2 := hE
  have htotal : 0 ≤ 21+2*m := by dsimp [m]; positivity
  apply (Real.sqrt_le_iff).2
  refine ⟨htotal, ?_⟩
  have ht := pow_le_pow_left₀ hs hbound 2
  change q1bBoxEnergy (pot B2 A) h ≤ (21+2*m)^2
  linarith only [hE',ht,sq_nonneg (21+2*m)]

/-- The actual matched suffix yields the boundary comparison on every
covered dyadic scale, with no external geometric assumptions. -/
theorem q1b_matched_box_of_greedy {init ys : List ℝ}
    (hg : GreedyFrom B2 init ys) {H d : ℕ}
    (hm : q1bSharpMatched init.length ys H) (hd : 2^d≤H) :
    Real.sqrt (q1bBoxEnergy (pot B2 ys) (1/2^d)) ≤
      Real.sqrt ((d:ℝ)/18)+25+2*(init.length:ℝ) := by
  obtain ⟨⟨j,rfl⟩,hsize,δ,hδ0,hδ,G₀,T₀,hG₀,hT₀,hG,hT⟩ := hm
  have hdj : d≤j := (Nat.pow_le_pow_iff_right (by decide : 1<2)).1 hd
  let r := ys.length % 2^j
  let T := ys.take r
  let G := (ys.drop r).take (2^j)
  let A := (ys.drop r).drop (2^j)
  have hGA : G++A=ys.drop r := List.take_append_drop _ _
  have hall : T++G++A=ys := by rw [List.append_assoc,hGA]; exact List.take_append_drop _ _
  have hA : init.length≤A.length := by
    dsimp [A,r]
    simp only [List.length_drop]
    omega
  have hGlen : G.length=2^j := by
    dsimp [G,r]
    rw [List.length_take,List.length_drop,min_eq_left]
    omega
  have hTA : init.length≤(G++A).length := by simp; omega
  have hgall : GreedyFrom B2 init (T++(G++A)) := by
    rw [← List.append_assoc,hall]
    exact hg
  have hGA' := (split_greedy_prefix T hgall hTA).1
  obtain ⟨hpre,hG'⟩ := split_greedy_prefix G hGA' hA
  have hG₀len : G₀.length=2^j := by rw [← hG.length_eq]; exact hGlen
  have hT₀len : T₀.length≤2^j := by
    rw [← hT.length_eq]
    change (ys.take r).length≤_
    rw [List.length_take]
    exact (min_le_left _ _).trans (Nat.mod_lt _ (by positivity)).le
  have hGm : List.Forall₂ (fun x z : ℝ => ∃ k : ℤ, |x-z-(k:ℝ)|≤δ/(2:ℝ)^j) G G₀ := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hG
  have hTm : List.Forall₂ (fun x z : ℝ => ∃ k : ℤ, |x-z-(k:ℝ)|≤δ/(2:ℝ)^j) T T₀ := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hT
  have hold := q1b_matched_old_box hpre hG' hG₀ hG₀len hδ hGm hdj
  let h : ℝ := 1/2^d
  let P := pot B2 G₀
  let Q := pot B2 T₀
  let W := pot B2 A
  let D := fun x => pot B2 G x-pot B2 G₀ x
  let R := fun x => pot B2 T x-pot B2 T₀ x
  have hpos : 0<h := by dsimp [h]; positivity
  have hP : Continuous P := pot_continuous B2_continuous _
  have hQ : Continuous Q := pot_continuous B2_continuous _
  have hW : Continuous W := pot_continuous B2_continuous _
  have hD : Continuous D := (pot_continuous B2_continuous _).sub (pot_continuous B2_continuous _)
  have hR : Continuous R := (pot_continuous B2_continuous _).sub (pot_continuous B2_continuous _)
  have hGc (x : ℝ) : |Kp G x-Kp G₀ x|≤5/4 :=
    (q1b_Kp_approx_binary_fragment hG₀ hG₀len.le hδ0 hδ hGm x).trans (by linarith)
  have hTc (x : ℝ) : |Kp T x-Kp T₀ x|≤5/4 :=
    (q1b_Kp_approx_binary_fragment hT₀ hT₀len hδ0 hδ hTm x).trans (by linarith)
  have h₁ := (Real.sqrt_le_iff).2 ⟨by norm_num,
    (q1b_box_energy_of_Kp_difference G G₀ hpos (by norm_num) hGc).trans (by norm_num :
      2*(5/4:ℝ)^2≤2^2)⟩
  have h₂ := (Real.sqrt_le_iff).2 ⟨by norm_num,
    (q1b_box_energy_of_Kp_difference T T₀ hpos (by norm_num) hTc).trans (by norm_num :
      2*(5/4:ℝ)^2≤2^2)⟩
  change Real.sqrt (q1bBoxEnergy D h)≤2 at h₁
  change Real.sqrt (q1bBoxEnergy R h)≤2 at h₂
  change Real.sqrt (q1bBoxEnergy W h)≤_ at hold
  have hzero : q1bBoxEnergy P h=0 :=
    q1b_box_energy_eq_zero_of_period (q1b_dyadic_grid_periodic_box
      (b2_fullDyadicGrid_of_greedyFrom_nil hG₀ hG₀len) hdj)
  have h₃ := Real.sqrt_le_sqrt (q1b_binary_box_le hT₀ d)
  change Real.sqrt (q1bBoxEnergy Q h)≤_ at h₃
  have he : pot B2 ys=(((Q+P)+W)+D)+R := by
    rw [← hall]
    funext t
    simp only [pot,List.map_append,List.sum_append,Pi.add_apply,Q,P,W,D,R]
    ring
  have h₄ := q1b_box_sqrt_add hQ hP h
  rw [hzero,Real.sqrt_zero,add_zero] at h₄
  have h₅ := q1b_box_sqrt_add (hQ.add hP) hW h
  have h₆ := q1b_box_sqrt_add ((hQ.add hP).add hW) hD h
  have h₇ := q1b_box_sqrt_add (((hQ.add hP).add hW).add hD) hR h
  rw [he]
  change Real.sqrt (q1bBoxEnergy ((((Q+P)+W)+D)+R) h)≤_
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,hold]

/-- The sharp inequality for actual greedy continuations follows from the
single uncovered-strip estimate (M2). The matched branch is discharged. -/
theorem q1b_sharp_of_uncovered_budget (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (hg : ∀ i, IsStep B2 (xs i) (x i))
    (hM2 : ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      q1bSharpUncoveredExcess (xs 0).length (xs n) ≤ ε*(Nat.log 2 (xs n).length:ℝ)) :
    Filter.limsup (fun n : ℕ => energy (xs n)/Real.logb 2 ((xs n).length:ℝ)) atTop ≤ 1/18 := by
  apply q1b_sharp_of_M2 xs x hx hg _ hM2
  let c : ℝ := 25+2*((xs 0).length:ℝ)
  have hc : 0≤c := by dsimp [c]; positivity
  refine ⟨1/18+2*c+c^2,by positivity,?_⟩
  have hr (i : ℕ) : GreedyFrom B2 (xs 0) (xs i) := by
    induction i with
    | zero => exact .base
    | succ i ih => rw [hx]; exact ih.step (hg i)
  intro n
  apply q1b_sharp_covered_from_box _ _ hc
  intro H d hm hd
  have h := q1b_matched_box_of_greedy (hr n) hm hd
  dsimp [c]
  linarith only [h]

/-- The uncovered excess is uniformly bounded after division by the
number of octaves. This removes hidden boundedness assumptions when using
a real-valued limit superior to state (M2). -/
theorem q1b_uncovered_ratio_bounds {init ys : List ℝ} (hg : GreedyFrom B2 init ys) :
    let f := q1bSharpUncoveredExcess init.length ys/(Nat.log 2 ys.length:ℝ)
    (-1/18 : ℝ)≤f ∧ f≤(3/4)*(2+(init.length:ℝ))^2 := by
  let J := Nat.log 2 ys.length
  let L := q1bSharpDepth ys.length
  let p := q1bSharpPairs ys.length
  let u := q1bSharpCoveredCount ys.length (q1bSharpMatchedLength init.length ys)
  let f := fun i => q1bSharpPair ys (L+2*(u+i))-1/9
  let C : ℝ := (3/4)*(2+(init.length:ℝ))^2
  have hC : 0≤C := by dsimp [C]; positivity
  have hpc : 2*p≤J := by
    have h := (q1b_sharp_cutoff_arithmetic ys.length).1
    dsimp only [p,J]; omega
  have hp : 2*((p-u:ℕ):ℝ) ≤ (J:ℝ) := by
    exact_mod_cast (show 2*(p-u:ℕ)≤J by omega)
  have h₁ (i : ℕ) : -(1/9:ℝ)≤f i := by
    have hc₀ := q1b_sharp_hScale_nonneg ys (dyScale (L+2*(u+i)))
    have hc₁ := q1b_sharp_hScale_nonneg ys (dyScale (L+2*(u+i)+1))
    dsimp [f,q1bSharpPair]
    linarith only [hc₀,hc₁]
  have h₂ (i : ℕ) : f i≤2*C := by
    have hc₀ := q1b_sharp_dyScale_uniform hg (L+2*(u+i))
    have hc₁ := q1b_sharp_dyScale_uniform hg (L+2*(u+i)+1)
    dsimp [f,q1bSharpPair,C]
    linarith only [hc₀,hc₁]
  have hs₁ := sum_le_sum (s := range (p-u)) (fun i _ => h₁ i)
  have hs₂ := sum_le_sum (s := range (p-u)) (fun i _ => h₂ i)
  simp only [sum_const,card_range,nsmul_eq_mul] at hs₁ hs₂
  change -1/18≤(∑ i ∈ range (p-u),f i)/(J:ℝ) ∧ (∑ i ∈ range (p-u),f i)/(J:ℝ)≤C
  by_cases hJ : J=0
  · simp only [hJ,Nat.cast_zero,div_zero]
    exact ⟨by norm_num,hC⟩
  have hJ₀ : 0<(J:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hJ
  constructor
  · apply (le_div_iff₀ hJ₀).2
    linarith only [hs₁,hp]
  · apply (div_le_iff₀ hJ₀).2
    have h := mul_le_mul_of_nonneg_right hp hC
    linarith only [hs₂,h]

/-- The conditional sharp theorem with the remaining hypothesis stated in
the same limit-superior form as (M2) in the master argument. -/
theorem q1b_sharp_of_uncovered_limsup (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (hg : ∀ i, IsStep B2 (xs i) (x i))
    (hM2 : Filter.limsup (fun n : ℕ =>
      q1bSharpUncoveredExcess (xs 0).length (xs n)/(Nat.log 2 (xs n).length:ℝ)) atTop ≤ 0) :
    Filter.limsup (fun n : ℕ => energy (xs n)/Real.logb 2 ((xs n).length:ℝ)) atTop ≤ 1/18 := by
  apply q1b_sharp_of_uncovered_budget xs x hx hg
  intro ε hε
  have hr (i : ℕ) : GreedyFrom B2 (xs 0) (xs i) := by
    induction i with
    | zero => exact .base
    | succ i ih => rw [hx]; exact ih.step (hg i)
  let f := fun n => q1bSharpUncoveredExcess (xs 0).length (xs n)/(Nat.log 2 (xs n).length:ℝ)
  have hB : atTop.IsBoundedUnder (·≤·) f := isBoundedUnder_of_eventually_le
    (Eventually.of_forall (fun n => (q1b_uncovered_ratio_bounds (hr n)).2))
  have hup : ∀ᶠ n in atTop, f n<ε :=
    eventually_lt_of_limsup_lt (hM2.trans_lt hε) hB
  filter_upwards [hup,(eventually_ge_atTop 2 : ∀ᶠ n : ℕ in atTop,2≤n)] with n hn hn'
  have hN : 2≤(xs n).length := by rw [q1b_sharp_length xs x hx n]; omega
  have hJ : 0<(Nat.log 2 (xs n).length:ℝ) := by
    exact_mod_cast Nat.log_pos (by decide : 1<2) hN
  exact le_of_lt ((div_lt_iff₀ hJ).1 hn)

end GreedyDiscrepancy.Circle

#print axioms GreedyDiscrepancy.Circle.q1b_matched_old_box
#print axioms GreedyDiscrepancy.Circle.q1b_matched_box_of_greedy
#print axioms GreedyDiscrepancy.Circle.q1b_sharp_of_uncovered_budget
#print axioms GreedyDiscrepancy.Circle.q1b_uncovered_ratio_bounds
#print axioms GreedyDiscrepancy.Circle.q1b_sharp_of_uncovered_limsup
