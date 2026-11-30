import GreedyDiscrepancy.ConstQ1bScore

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

/-- The energy increment at a selected point, before using its minimality. -/
theorem q1b_energy_step_depth (xs : List ℝ) (a : ℝ) :
    energy (a::xs) - energy xs = 1/6+2*pot B2 xs a := by
  have heven (b : ℝ) : B2 (b-a)=B2 (a-b) := by
    rw [show b-a= -(a-b) by ring,B2_neg]
  have hzero : B2 0=1/6 := by norm_num [B2]
  unfold energy pot
  simp only [List.map_cons,List.sum_cons,sub_self,hzero,heven]
  rw [List.sum_map_add]
  ring

/-- A new insertion can deepen the minimum by at most `1/12`. -/
theorem q1b_depth_succ_ge {xs : List ℝ} {a b : ℝ} (ha : IsStep B2 xs a) :
    pot B2 xs a - 1/12 ≤ pot B2 (a::xs) b := by
  have h : -1/12 ≤ B2 (b-a) := by
    unfold B2
    nlinarith only [sq_nonneg (Int.fract (b-a)-1/2)]
  rw [pot_cons]
  linarith only [h,ha b]

/-- The previous insertion's antipode bounds the depth at the next step. -/
theorem q1b_depth_succ_le_antipode {xs : List ℝ} {a b : ℝ}
    (hb : IsStep B2 (a::xs) b) :
    pot B2 (a::xs) b≤pot B2 xs (a+1/2)-1/12 := by
  have h := hb (a+1/2)
  have hz : B2 (1/2) = -1/12 := by
    rw [B2_eq_on (by norm_num) (by norm_num)]
    norm_num
  rw [pot_cons B2 a xs (a+1/2),show a+1/2-a=1/2 by ring,hz] at h
  linarith only [h]

/-- A positive next increment forces positive potential at the previous
insertion's antipode before the previous insertion. -/
theorem q1b_positive_increment_antipode {xs : List ℝ} {a b : ℝ}
    (hb : IsStep B2 (a::xs) b) (hup : energy (a::xs)<energy (b::a::xs)) :
    0<pot B2 xs (a+1/2) := by
  linarith only [q1b_depth_succ_le_antipode hb,q1b_energy_step_depth (a::xs) b,hup]

/-- Clipping on the downward side costs at least the excess drop already
incurred on the preceding step. -/
theorem q1b_clipped_drop_le_previous_drop {xs : List ℝ} {a b : ℝ} (ha : IsStep B2 xs a) :
    max (energy (a::xs) - energy (b::a::xs) - 1/6) 0 ≤
      max (energy xs - energy (a::xs)) 0 := by
  have h := q1b_depth_succ_ge (b := b) ha
  have h₁ := q1b_energy_step_depth xs a
  have h₂ := q1b_energy_step_depth (a::xs) b
  exact max_le_max (by linarith only [h,h₁,h₂]) le_rfl

/-- A positive last step prevents clipping of the next actual score gap. -/
theorem q1b_actual_gap_at_record {xs : List ℝ} {a b : ℝ}
    (ha : IsStep B2 xs a) (hb : IsStep B2 (a::xs) b) (hr : energy xs≤energy (a::xs)) :
    |energy (b::a::xs)-energy (a::xs)|≤1/6 := by
  have h := q1b_clipped_drop_le_previous_drop (b := b) ha
  rw [max_eq_right (sub_nonpos.mpr hr)] at h
  exact abs_le.mpr ⟨by linarith only [(le_max_left _ _).trans h],
    by linarith only [q1b_greedy_increment_upper hb]⟩

/-- Both gaps of an ideal refinement can be read from the parent depth. -/
theorem q1b_ideal_gaps_from_depth (f p : ℕ → ℝ)
    (h : ∀ n, f (n+1)-f n=1/6+2*p n) (r : ℕ) :
    q1bRefinement f (2*r+1)-q1bRefinement f (2*r)=1/6+p r ∧
    q1bRefinement f (2*r+2)-q1bRefinement f (2*r+1)=p r := by
  rw [q1b_refinement_even,q1b_refinement_odd,show 2*r+2=2*(r+1) by omega,q1b_refinement_even]
  unfold q1bPeakMid
  constructor <;> linarith only [h r]

/-- The phase expected from the exact binary subdivision. -/
noncomputable def q1bParitySign (n : ℕ) : ℝ := if n%2=0 then 1 else -1

/-- An active-face choice, as a sign of the actual increment. A tie uses `-1`. -/
noncomputable def q1bStepSign (v : ℝ) : ℝ := if v≤0 then -1 else 1

/-- In the moderate range, the affine loss splits into a baseline charge for
reversing the ideal orientation and a signed contribution from parent depth. -/
theorem q1b_affine_loss_depth_formula (f p : ℕ → ℝ)
    (h : ∀ j, f (j+1)-f j=1/6+2*p j) (n : ℕ)
    (ha : -1/6≤p n) (hb : p n≤0)
    (hc : -1/6≤p (n/2)) (hd : p (n/2)≤0) :
    let s := q1bParitySign n
    let t := q1bStepSign (1/6+2*p n)
    q1bAffineLoss (f n) (f (n+1)) (q1bRefinement f n) (q1bRefinement f (n+1)) =
      (1-s*t)/72+(s-t)*(1/6+2*p (n/2))/12 := by
  let r := n/2
  let c := q1bRefinement f n
  let d := q1bRefinement f (n+1)
  have hi := q1b_ideal_gaps_from_depth f p h r
  have hv : |f n-f (n+1)|≤1/6 := by
    rw [abs_le]
    constructor <;> linarith only [h n,ha,hb]
  have hpar : (n%2=0 ∧ d-c=1/6+p r) ∨ (n%2=1 ∧ d-c=p r) := by
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · left
      refine ⟨hn,?_⟩
      have he : n=2*r := by dsimp [r]; omega
      dsimp only [c,d]
      rw [← he] at hi
      exact hi.1
    · right
      refine ⟨hn,?_⟩
      have he : n=2*r+1 := by dsimp [r]; omega
      change q1bRefinement f (n+1)-q1bRefinement f n=p r
      rw [he,show 2*r+1+1=2*r+2 by omega]
      exact hi.2
  have hu : |c-d|≤1/6 := by
    rw [abs_le]
    rcases hpar with ⟨_,hg⟩ | ⟨_,hg⟩ <;> constructor <;> linarith only [hg,hc,hd]
  rw [q1b_affine_loss_small_gap _ _ _ _ hv hu]
  change (if f (n+1)≤f n then max (d-c) 0/3 else max (c-d) 0/3) = _
  have hle : f (n+1)≤f n ↔ 1/6+2*p n≤0 := by
    rw [← h n,sub_nonpos]
  unfold q1bParitySign q1bStepSign
  rcases hpar with ⟨hn,hg⟩ | ⟨hn,hg⟩
  · rw [if_pos hn]
    by_cases hv' : 1/6+2*p n≤0
    · rw [if_pos (hle.mpr hv'),if_pos hv',max_eq_left (by linarith only [hg,hc])]
      linarith only [hg]
    · rw [if_neg (fun hh => hv' (hle.mp hh)),if_neg hv',max_eq_right (by linarith only [hg,hc])]
      ring
  · rw [if_neg (by omega : n%2≠0)]
    by_cases hv' : 1/6+2*p n≤0
    · rw [if_pos (hle.mpr hv'),if_pos hv',max_eq_right (by linarith only [hg,hd])]
      ring
    · rw [if_neg (fun hh => hv' (hle.mp hh)),if_neg hv',max_eq_left (by linarith only [hg,hd])]
      linarith only [hg]

/-- Refinement gives the parity increment plus half the base increment. -/
theorem q1b_refinement_step_sign (f : ℕ → ℝ) (n : ℕ) :
    q1bRefinement f (n+1)-q1bRefinement f n =
      (f (n/2+1)-f (n/2))/2+q1bParitySign n/12 := by
  let r := n/2
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have he : n=2*r := by dsimp [r]; omega
    have hr : (2*r)/2=r := by omega
    rw [q1bParitySign,if_pos hn,he,q1b_refinement_odd,q1b_refinement_even,hr]
    unfold q1bPeakMid
    ring
  · have he : n=2*r+1 := by dsimp [r]; omega
    have hr : (2*r+1)/2=r := by omega
    rw [q1bParitySign,if_neg (by omega : n%2≠0),he,q1b_refinement_odd,
      show (2*r+1+1)=2*(r+1) by omega,q1b_refinement_even,hr]
    unfold q1bPeakMid
    ring

private lemma q1b_refinement_moderate (f : ℕ → ℝ)
    (h : ∀ n, -1/6<f (n+1)-f n ∧ f (n+1)-f n≤1/6) (n : ℕ) :
    -1/6 < q1bRefinement f (n+1)-q1bRefinement f n ∧
      q1bRefinement f (n+1)-q1bRefinement f n≤1/6 := by
  rw [q1b_refinement_step_sign,q1bParitySign]
  split <;> constructor <;> linarith only [(h (n/2)).1,(h (n/2)).2]

/-- An exact antipodal refinement with moderate base increments pays no
affine switching loss. An even increment is strictly positive, and an odd
increment is nonpositive, so both choose the ideal active endpoint. -/
theorem q1b_ancestry_loss_of_refinement (f : ℕ → ℝ)
    (h : ∀ n, -1/6<f (n+1)-f n ∧ f (n+1)-f n≤1/6) (d n : ℕ) :
    q1bAncestryLoss (q1bRefinement f) d n=0 := by
  let g := q1bRefinement f
  let p (j : ℕ) := (g (j+1)-g j-1/6)/2
  have hp (j : ℕ) : g (j+1)-g j=1/6+2*p j := by dsimp [p]; ring
  have hm (j : ℕ) : -1/6≤p j ∧ p j≤0 := by
    obtain ⟨h0,h1⟩ := q1b_refinement_moderate f h j
    constructor <;> linarith only [hp j,h0,h1]
  have ht (j : ℕ) : q1bStepSign (1/6+2*p j)=q1bParitySign j := by
    rw [← hp j,q1b_refinement_step_sign,q1bStepSign,q1bParitySign]
    by_cases hj : j%2=0
    · rw [if_pos hj,if_neg (by linarith only [(h (j/2)).1])]
    · rw [if_neg hj,if_pos (by linarith only [(h (j/2)).2])]
  have hl (j : ℕ) : q1bAffineLoss (g j) (g (j+1))
      (q1bRefinement g j) (q1bRefinement g (j+1))=0 := by
    rw [q1b_affine_loss_depth_formula g p hp j (hm j).1 (hm j).2 (hm (j/2)).1 (hm (j/2)).2]
    rw [ht,q1bParitySign]
    split <;> ring
  induction d generalizing n with
  | zero => rfl
  | succ d ih => rw [q1bAncestryLoss,hl,ih,add_zero]

/-- A scalar obstruction. This is an abstract energy array, without any claim
of realization by a spatial greedy orbit. -/
noncomputable def q1bScalarExample (n : ℕ) : ℝ := Real.logb 2 ((n:ℝ)+1)/9

noncomputable def q1bScalarDepth (n : ℕ) : ℝ :=
  (q1bScalarExample (n+1)-q1bScalarExample n-1/6)/2

private lemma scalar_example_strictMono : StrictMono q1bScalarExample := by
  intro a b hab
  unfold q1bScalarExample
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply Real.strictMonoOn_logb (by norm_num : (1:ℝ)<2) (by simp; positivity) (by simp; positivity)
  exact add_lt_add_left (by exact_mod_cast hab : (a:ℝ)<b) 1

private lemma scalar_example_gap (n : ℕ) :
    0<q1bScalarExample (n+1)-q1bScalarExample n ∧
      q1bScalarExample (n+1)-q1bScalarExample n≤1/6 := by
  refine ⟨sub_pos.mpr (scalar_example_strictMono (by omega)),?_⟩
  unfold q1bScalarExample
  push_cast
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (show 0<(n:ℝ)+1+1 by positivity)
    (show (n:ℝ)+1+1≤2*((n:ℝ)+1) by linarith only [Nat.cast_nonneg (α := ℝ) n])
  rw [Real.logb_mul (by norm_num : (2:ℝ)≠0) (by positivity),Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] at hlog
  linarith only [hlog]

private lemma scalar_depth_identity (n : ℕ) :
    q1bScalarExample (n+1)-q1bScalarExample n=1/6+2*q1bScalarDepth n := by
  unfold q1bScalarDepth
  ring

private lemma scalar_depth_range (n : ℕ) : -1/12≤q1bScalarDepth n ∧ q1bScalarDepth n≤0 := by
  constructor <;> linarith only [scalar_depth_identity n,(scalar_example_gap n).1,(scalar_example_gap n).2]

/-- The scalar increment identity, the moderate depth range and the
one-step lower bound on depth are all compatible with this abstract array. -/
theorem q1b_scalar_constraints (n : ℕ) :
    q1bScalarExample (n+1)-q1bScalarExample n=1/6+2*q1bScalarDepth n ∧
      -1/12≤q1bScalarDepth n ∧ q1bScalarDepth n≤0 ∧
      q1bScalarDepth n-1/12≤q1bScalarDepth (n+1) := by
  have hn := scalar_depth_range n
  exact ⟨scalar_depth_identity n,hn.1,hn.2,by linarith only [hn.2,(scalar_depth_range (n+1)).1]⟩

private lemma scalar_example_loss (k : ℕ) : q1bAncestryLoss q1bScalarExample k (2^k)=0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let n : ℕ := 2^(k+1)
    have he : n=2*2^k := pow_succ' _ _
    have hmod : n%2=0 := by rw [he]; omega
    have hdiv : n/2=2^k := by rw [he]; omega
    have hpos : 0<1/6+2*q1bScalarDepth n := by rw [← scalar_depth_identity]; exact (scalar_example_gap n).1
    have hn := scalar_depth_range n
    have hr := scalar_depth_range (n/2)
    change q1bAncestryLoss q1bScalarExample (k+1) n=0
    rw [q1bAncestryLoss,
      q1b_affine_loss_depth_formula _ q1bScalarDepth scalar_depth_identity n (by linarith only [hn.1]) hn.2
        (by linarith only [hr.1]) hr.2,
      q1bParitySign,q1bStepSign,if_pos hmod,if_neg (not_le.mpr hpos),hdiv,ih]
    ring

/-- At every dyadic cutoff the scalar example peaks at the cutoff, yet its
signed defect grows at least linearly. Local scalar constraints alone leave
the required comparison to the spatial dynamics. -/
theorem q1b_scalar_example_dyadic_obstruction (k : ℕ) :
    (∀ j≤2^k, q1bScalarExample j≤q1bScalarExample (2^k)) ∧
      q1bAncestryLoss q1bScalarExample k (2^k)=0 ∧
      (k:ℝ)/18-q1bTimeScore q1bScalarExample 1-1/18 ≤
        q1bAncestryDefect q1bScalarExample k (2^k) := by
  refine ⟨fun j hj => scalar_example_strictMono.monotone hj,scalar_example_loss k,?_⟩
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (show 0<(2:ℝ)^k by positivity) (show (2:ℝ)^k≤(2:ℝ)^k+1 by linarith)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] at hl
  have hE : (k:ℝ)/9≤q1bScalarExample (2^k) := by
    unfold q1bScalarExample
    push_cast
    linarith only [hl]
  have hscore := q1b_value_le_score (q1bScalarExample (2^k)) (q1bScalarExample (2^k+1))
  change _≤q1bTimeScore q1bScalarExample (2^k)+1/18 at hscore
  rw [q1b_ancestry_defect_eq_excess_add_loss,Nat.div_self (by positivity : 0<(2:ℕ)^k),scalar_example_loss k]
  linarith only [hE,hscore]

#print axioms q1b_energy_step_depth
#print axioms q1b_positive_increment_antipode
#print axioms q1b_clipped_drop_le_previous_drop
#print axioms q1b_actual_gap_at_record
#print axioms q1b_affine_loss_depth_formula
#print axioms q1b_ancestry_loss_of_refinement
#print axioms q1b_scalar_constraints
#print axioms q1b_scalar_example_dyadic_obstruction

end GreedyDiscrepancy.Circle
