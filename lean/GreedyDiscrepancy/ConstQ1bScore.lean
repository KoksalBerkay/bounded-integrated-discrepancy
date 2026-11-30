import GreedyDiscrepancy.ConstQ1bPeak

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

/-- The binary interval score with its penalty clipped at `1/18`. -/
noncomputable def q1bClippedScore (a b : ℝ) : ℝ :=
  max (max ((2*a+b)/3) ((a+2*b)/3)) (max a b-1/18)

lemma q1b_clipped_score_formula (a b : ℝ) :
    q1bClippedScore a b = max a b-min |a-b| (1/6)/3 := by
  rcases le_total b a with h | h
  · unfold q1bClippedScore
    rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h),
      max_eq_left (by linarith : (a+2*b)/3 ≤ (2*a+b)/3)]
    by_cases hg : a-b≤1/6
    · rw [min_eq_left hg,max_eq_left (by linarith)]
      ring
    · rw [min_eq_right (by linarith),max_eq_right (by linarith)]
      ring
  · unfold q1bClippedScore
    rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h),
      max_eq_right (by linarith : (2*a+b)/3 ≤ (a+2*b)/3)]
    by_cases hg : b-a≤1/6
    · rw [min_eq_left (by linarith : -(a-b)≤1/6),max_eq_left (by linarith)]
      ring
    · rw [min_eq_right (by linarith),max_eq_right (by linarith)]
      ring

lemma q1b_value_le_score (a b : ℝ) : a ≤ q1bClippedScore a b+1/18 := by
  unfold q1bClippedScore
  have h := le_max_right (max ((2*a+b)/3) ((a+2*b)/3)) (max a b-1/18)
  linarith only [h,le_max_left a b]

private lemma score_symm (a b : ℝ) : q1bClippedScore a b=q1bClippedScore b a := by
  rw [q1b_clipped_score_formula,q1b_clipped_score_formula,max_comm,abs_sub_comm]

private lemma score_mono {a b c d : ℝ} (h₁ : a≤c) (h₂ : b≤d) :
    q1bClippedScore a b ≤ q1bClippedScore c d := by
  unfold q1bClippedScore
  exact max_le_max (max_le_max (by linarith) (by linarith)) (sub_le_sub_right (max_le_max h₁ h₂) _)

/-- Comparisons with a large adjacent energy difference have additional headroom. -/
noncomputable def q1bGapSlack (a b : ℝ) : ℝ := min (max (|a-b|-1/6) 0 /2) (1/6)/3

lemma q1b_gap_slack_nonneg (a b : ℝ) : 0≤q1bGapSlack a b := by
  unfold q1bGapSlack
  apply div_nonneg _ (by norm_num)
  exact le_min (div_nonneg (le_max_right _ _) (by norm_num)) (by norm_num)

/-- The largest exact child score has at most the binary gain, for arbitrary endpoints. -/
theorem q1b_clipped_refinement_best (a b : ℝ) :
    max (q1bClippedScore a (q1bPeakMid a b)) (q1bClippedScore (q1bPeakMid a b) b) =
      q1bClippedScore a b+1/18-q1bGapSlack a b := by
  let m := max a b
  let c := q1bPeakMid a b
  let g := |a-b|
  have hb : max (q1bClippedScore a c) (q1bClippedScore c b)=q1bClippedScore m c := by
    rw [score_symm c b]
    rcases le_total a b with h | h
    · rw [show m=b from max_eq_right h,max_eq_right (score_mono h le_rfl)]
    · rw [show m=a from max_eq_left h,max_eq_left (score_mono h le_rfl)]
  have hc : c-m=1/12-g/2 := by
    rcases le_total a b with h | h
    · simp only [c,m,g,q1bPeakMid,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · simp only [c,m,g,q1bPeakMid,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hg : 0≤g := abs_nonneg _
  change max (q1bClippedScore a c) (q1bClippedScore c b)=_
  rw [hb,q1b_clipped_score_formula m c,q1b_clipped_score_formula a b]
  change max m c-min |m-c| (1/6)/3=m-min g (1/6)/3+1/18-min (max (g-1/6) 0/2) (1/6)/3
  by_cases h : g≤1/6
  · have hm : m≤c := by linarith only [hc,h]
    rw [max_eq_right hm,abs_of_nonpos (sub_nonpos.mpr hm),min_eq_left (by linarith only [hc,hg]),
      min_eq_left h,max_eq_right (sub_nonpos.mpr h)]
    norm_num
    linarith only [hc]
  · have hm : c≤m := by linarith only [hc,h]
    rw [max_eq_left hm,abs_of_nonneg (sub_nonneg.mpr hm),min_eq_right (by linarith : (1:ℝ)/6≤g),
      max_eq_left (by linarith : 0≤g-1/6),show m-c=(g-1/6)/2 by linarith only [hc]]
    ring

/-- The active affine weight of the first endpoint of the clipped score. -/
noncomputable def q1bScoreWeight (a b : ℝ) : ℝ :=
  if b≤a then if a-b≤1/6 then 2/3 else 1 else if b-a≤1/6 then 1/3 else 0

/-- A signed comparison uses the active affine weight at the actual pair. -/
theorem q1b_clipped_affine_bound (a b c d : ℝ) :
    q1bClippedScore a b - q1bClippedScore c d ≤
      q1bScoreWeight a b*(a-c)+(1-q1bScoreWeight a b)*(b-d) := by
  have ha : (2*c+d)/3 ≤ q1bClippedScore c d :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hb : (c+2*d)/3 ≤ q1bClippedScore c d :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hc : c-1/18 ≤ q1bClippedScore c d :=
    (sub_le_sub_right (le_max_left _ _) _).trans (le_max_right _ _)
  have hd : d-1/18 ≤ q1bClippedScore c d :=
    (sub_le_sub_right (le_max_right _ _) _).trans (le_max_right _ _)
  unfold q1bScoreWeight
  rw [q1b_clipped_score_formula a b]
  by_cases h : b≤a
  · rw [if_pos h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    by_cases h' : a-b≤1/6
    · rw [if_pos h',min_eq_left h']; linarith only [ha]
    · rw [if_neg h',min_eq_right (by linarith)]; linarith only [hc]
  · have hh : a≤b := le_of_not_ge h
    rw [if_neg h,max_eq_right hh,abs_of_nonpos (sub_nonpos.mpr hh)]
    by_cases h' : b-a≤1/6
    · rw [if_pos h',min_eq_left (by linarith)]; linarith only [hb]
    · rw [if_neg h',min_eq_right (by linarith)]; linarith only [hd]

noncomputable def q1bTimeScore (f : ℕ → ℝ) (n : ℕ) : ℝ := q1bClippedScore (f n) (f (n+1))

/-- The nonnegative room left by the same branch in the ideal refinement. -/
noncomputable def q1bRefinementRoom (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  q1bTimeScore f (n/2)+1/18-q1bTimeScore (q1bRefinement f) n

lemma q1b_room_ge_slack (f : ℕ → ℝ) (n : ℕ) :
    q1bGapSlack (f (n/2)) (f (n/2+1)) ≤ q1bRefinementRoom f n := by
  let r := n/2
  have hs := q1b_clipped_refinement_best (f r) (f (r+1))
  unfold q1bRefinementRoom q1bTimeScore
  change _ ≤ q1bClippedScore (f r) (f (r+1))+1/18-
    q1bClippedScore (q1bRefinement f n) (q1bRefinement f (n+1))
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have he : n=2*r := by dsimp [r]; omega
    rw [he,q1b_refinement_even,q1b_refinement_odd,show 2*r/2=r by omega]
    linarith only [hs,le_max_left (q1bClippedScore (f r) (q1bPeakMid (f r) (f (r+1))))
      (q1bClippedScore (q1bPeakMid (f r) (f (r+1))) (f (r+1)))]
  · have he : n=2*r+1 := by dsimp [r]; omega
    rw [he,q1b_refinement_odd,show 2*r+1+1=2*(r+1) by omega,
      q1b_refinement_even,show (2*r+1)/2=r by omega]
    linarith only [hs,le_max_right (q1bClippedScore (f r) (q1bPeakMid (f r) (f (r+1))))
      (q1bClippedScore (q1bPeakMid (f r) (f (r+1))) (f (r+1)))]

/-- The two endpoint residuals are evaluated with the active score weights,
and the unused part of the ideal branch's `1/18` allowance is subtracted. -/
noncomputable def q1bDirectedDefect (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  let w := q1bScoreWeight (f n) (f (n+1))
  w*(f n-q1bRefinement f n)+(1-w)*(f (n+1)-q1bRefinement f (n+1))-q1bRefinementRoom f n

lemma q1b_time_score_step (f : ℕ → ℝ) (n : ℕ) :
    q1bTimeScore f n ≤ q1bTimeScore f (n/2)+1/18+q1bDirectedDefect f n := by
  have h := q1b_clipped_affine_bound (f n) (f (n+1)) (q1bRefinement f n) (q1bRefinement f (n+1))
  unfold q1bDirectedDefect q1bRefinementRoom q1bTimeScore
  linarith only [h]

noncomputable def q1bAncestryDefect (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | d+1, n => q1bDirectedDefect f n+q1bAncestryDefect f d (n/2)

/-- The finite sharp upper comparison only charges signed defects along the
particular time index's ancestry. It includes arbitrary adjacent energy differences. -/
theorem q1b_time_score_ancestry (f : ℕ → ℝ) (d n : ℕ) :
    q1bTimeScore f n ≤ q1bTimeScore f (n/2^d)+(d:ℝ)/18+q1bAncestryDefect f d n := by
  induction d generalizing n with
  | zero => simp [q1bAncestryDefect]
  | succ d ih =>
    have h := ih (n/2)
    rw [Nat.div_div_eq_div_mul,← pow_succ'] at h
    rw [q1bAncestryDefect]
    push_cast
    linarith only [h,q1b_time_score_step f n]

/-- The sharp finite logarithmic upper bound follows from a bounded signed
ancestry error, with no spatial or chronological coupling assumption. -/
theorem q1b_energy_bound_of_ancestry (f : ℕ → ℝ) (n : ℕ) (hn : 0<n) :
    f n ≤ Real.logb 2 (n:ℝ)/18 + q1bTimeScore f 1 + 1/18 +
      q1bAncestryDefect f (Nat.log 2 n) n := by
  let d := Nat.log 2 n
  have hl : 2^d≤n := Nat.pow_log_le_self _ (by omega)
  have hu : n<2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hpos : 0 < (2:ℕ)^d := by positivity
  have hdiv : n/2^d=1 := by
    have h₁ : 1≤n/2^d := (Nat.le_div_iff_mul_le hpos).2 (by simpa only [one_mul] using hl)
    have h₂ : n/2^d<2 := (Nat.div_lt_iff_lt_mul hpos).2 (by simpa only [pow_succ'] using hu)
    omega
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (show 0<(2:ℝ)^d by positivity) (show (2:ℝ)^d≤(n:ℝ) by exact_mod_cast hl)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] at hlog
  have hs := q1b_time_score_ancestry f d n
  rw [hdiv] at hs
  have hv := q1b_value_le_score (f n) (f (n+1))
  change f n≤q1bTimeScore f n+1/18 at hv
  linarith only [hlog,hs,hv]

/-- Compare an arbitrary time to the binary record at the last dyadic size
before the prescribed cutoff. The error is charged only at that time. -/
theorem q1b_record_bound_of_ancestry (f : ℕ → ℝ) (n N : ℕ) (hn : 0<n) (hN : n≤N) :
    f n ≤ q1bBinaryRecord (Nat.log 2 N) + q1bTimeScore f 1 + 1/54 +
      q1bAncestryDefect f (Nat.log 2 n) n := by
  let d := Nat.log 2 N
  have hpow : N < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (show 0<(n:ℝ) by exact_mod_cast hn)
    (show (n:ℝ)≤(2:ℝ)^(d+1) by exact_mod_cast hN.trans hpow.le)
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] at hlog
  push_cast at hlog
  have hp : |(-1/2:ℝ)^d|≤1 := by
    rw [abs_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hbase : (d:ℝ)/18+5/54 ≤ q1bBinaryRecord d := by
    rw [q1b_binary_record_formula]
    linarith only [(abs_le.mp hp).1]
  linarith only [hbase,hlog,q1b_energy_bound_of_ancestry f n hn]

open Filter in
/-- Sublogarithmic signed ancestry defects imply the sharp pointwise upper coefficient. -/
theorem q1b_limsup_of_ancestry (f : ℕ → ℝ) (hf : ∀ n, 0≤f n)
    (hdef : ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      q1bAncestryDefect f (Nat.log 2 n) n ≤ ε*Real.logb 2 (n:ℝ)) :
    Filter.limsup (fun n : ℕ => f n / Real.logb 2 (n:ℝ)) atTop ≤ 1/18 := by
  let C := q1bTimeScore f 1+1/18
  have hlog : Tendsto (fun n : ℕ => Real.logb 2 (n:ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  refine le_of_forall_pos_le_add fun ε hε => ?_
  apply limsup_le_of_le
  · refine isCoboundedUnder_le_of_le atTop (x := 0) fun n => div_nonneg (hf n) ?_
    by_cases hn : n=0
    · simp [hn]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1≤n by omega))
  · filter_upwards [hdef (ε/2) (by positivity),tendsto_atTop.1 hlog (max 1 (2*C/ε)),
      (eventually_ge_atTop 1 : ∀ᶠ n : ℕ in atTop, 1≤n)] with n hD hL hn
    have hp : 0<Real.logb 2 (n:ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
    have hC : C≤(ε/2)*Real.logb 2 (n:ℝ) := by
      have h := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hL)
      nlinarith only [h]
    rw [div_le_iff₀ hp]
    dsimp only [C] at hC
    nlinarith only [hC,hD,q1b_energy_bound_of_ancestry f n (by omega)]

/-- The first time a running maximum is attained. Time zero is excluded. -/
def q1bStrictRecord (f : ℕ → ℝ) (n : ℕ) : Prop :=
  0<n ∧ ∀ j, 0<j → j<n → f j<f n

lemma q1b_exists_strict_record (f : ℕ → ℝ) (N : ℕ) (hN : 0<N) :
    ∃ r, r≤N ∧ q1bStrictRecord f r ∧ ∀ j, 0<j → j≤N → f j≤f r := by
  classical
  let s := Finset.Icc 1 N
  have hs : s.Nonempty := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hN⟩⟩
  obtain ⟨u,hu,hm⟩ := Finset.exists_max_image s f hs
  have hex : ∃ r, r∈s ∧ f u≤f r := ⟨u,hu,le_rfl⟩
  let r := Nat.find hex
  have hr := Nat.find_spec hex
  have hmem := Finset.mem_Icc.mp hr.1
  refine ⟨r,hmem.2,⟨hmem.1,?_⟩,?_⟩
  · intro j h₀ hj
    by_contra! h
    exact (Nat.find_min hex hj) ⟨Finset.mem_Icc.mpr ⟨h₀,hj.le.trans hmem.2⟩,hr.2.trans h⟩
  · intro j h₀ hj
    exact (hm j (Finset.mem_Icc.mpr ⟨h₀,hj⟩)).trans hr.2

/-- A bounded signed ancestry defect need only be checked at strict records. -/
theorem q1b_record_comparison_of_strict_ancestry (f : ℕ → ℝ) (C : ℝ)
    (hdef : ∀ r, q1bStrictRecord f r → q1bAncestryDefect f (Nat.log 2 r) r≤C)
    (N n : ℕ) (hn : 0<n) (hN : n≤N) :
    f n ≤ q1bBinaryRecord (Nat.log 2 N)+q1bTimeScore f 1+1/54+C := by
  obtain ⟨r,hr,hrec,hbound⟩ := q1b_exists_strict_record f N (hn.trans_le hN)
  linarith only [hbound n hn hN,q1b_record_bound_of_ancestry f r N hrec.1 hr,hdef r hrec]

open Filter in
/-- An eventual sublogarithmic bound on the defect along strict records gives the
sharp limsup for the entire time sequence, including all ties and later decreases. -/
theorem q1b_limsup_of_strict_record_ancestry (f : ℕ → ℝ) (hf : ∀ n, 0≤f n)
    (hdef : ∀ ε : ℝ, 0<ε → ∀ᶠ r : ℕ in atTop, q1bStrictRecord f r →
      q1bAncestryDefect f (Nat.log 2 r) r≤ε*Real.logb 2 (r:ℝ)) :
    Filter.limsup (fun n : ℕ => f n / Real.logb 2 (n:ℝ)) atTop ≤ 1/18 := by
  let C := q1bTimeScore f 1+1/18
  have hlog : Tendsto (fun n : ℕ => Real.logb 2 (n:ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hdef (ε/2) (by positivity))
  obtain ⟨u,_,_,hu⟩ := q1b_exists_strict_record f (M+1) (by omega)
  apply limsup_le_of_le
  · refine isCoboundedUnder_le_of_le atTop (x := 0) fun n => div_nonneg (hf n) ?_
    by_cases hn : n=0
    · simp [hn]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1≤n by omega))
  · filter_upwards [tendsto_atTop.1 hlog (max 1 (max (2*C/ε) (18*f u))),
      (eventually_ge_atTop 1 : ∀ᶠ n : ℕ in atTop, 1≤n)] with n hL hn
    have hp : 0<Real.logb 2 (n:ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
    rw [div_le_iff₀ hp]
    obtain ⟨r,hr,hrec,hmax⟩ := q1b_exists_strict_record f n hn
    have hnr := hmax n hn le_rfl
    by_cases ht : M≤r
    · have hD := hM r ht hrec
      have hlr : Real.logb 2 (r:ℝ) ≤ Real.logb 2 (n:ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hrec.1) (by exact_mod_cast hr)
      have hh : C≤(ε/2)*Real.logb 2 (n:ℝ) := by
        have h := (div_le_iff₀ hε).mp ((le_max_left _ _).trans ((le_max_right 1 _).trans hL))
        nlinarith only [h]
      dsimp only [C] at hh
      nlinarith only [hnr,hD,hlr,hh,q1b_energy_bound_of_ancestry f r hrec.1,
        mul_nonneg (show 0≤ε by positivity) (sub_nonneg.mpr hlr)]
    · have hru := hu r hrec.1 (by omega)
      have hb := (le_max_right (2*C/ε) _).trans ((le_max_right 1 _).trans hL)
      nlinarith only [hnr,hru,hb,mul_nonneg hε.le hp.le]

private lemma logb_le_dyadic_cutoff {r k : ℕ} (hpos : 0<r) (h : r≤2^k) :
    Real.logb 2 (r:ℝ) ≤ (k:ℝ) := by
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (show 0<(r:ℝ) by exact_mod_cast hpos)
    (show (r:ℝ)≤(2:ℝ)^k by exact_mod_cast h)
  rwa [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] at hh

/-- The finite criterion requires only one maximizing time per dyadic cutoff. -/
theorem q1b_record_comparison_of_dyadic_maxima (f : ℕ → ℝ) (C : ℝ)
    (hdef : ∀ k : ℕ, ∃ r, 0<r ∧ r≤2^k ∧
      (∀ n, 0<n → n≤2^k → f n≤f r) ∧ q1bAncestryDefect f (Nat.log 2 r) r≤C)
    (N n : ℕ) (hn : 0<n) (hN : n≤N) :
    f n ≤ q1bBinaryRecord (Nat.log 2 N)+q1bTimeScore f 1+1/54+C := by
  let j := Nat.log 2 N
  have hN' : N<2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨r,hr,hrk,hm,hD⟩ := hdef (j+1)
  have hbase : (j:ℝ)/18+5/54 ≤ q1bBinaryRecord j := by
    have hp : |(-1/2:ℝ)^j|≤1 := by
      rw [abs_pow]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    rw [q1b_binary_record_formula]
    linarith only [(abs_le.mp hp).1]
  have hlog := logb_le_dyadic_cutoff hr hrk
  push_cast at hlog
  linarith only [hm n hn (hN.trans hN'.le),hD,hlog,hbase,q1b_energy_bound_of_ancestry f r hr]

open Filter in
/-- A sublinear signed defect bound at just one maximizing time for each
dyadic cutoff implies the sharp upper coefficient for the entire sequence. -/
theorem q1b_limsup_of_dyadic_maxima (f : ℕ → ℝ) (hf : ∀ n, 0≤f n)
    (hdef : ∀ ε : ℝ, 0<ε → ∀ᶠ k : ℕ in atTop,
      ∃ r, 0<r ∧ r≤2^k ∧ (∀ n, 0<n → n≤2^k → f n≤f r) ∧
        q1bAncestryDefect f (Nat.log 2 r) r≤ε*(k:ℝ)) :
    Filter.limsup (fun n : ℕ => f n / Real.logb 2 (n:ℝ)) atTop ≤ 1/18 := by
  have hlog : Tendsto (fun n : ℕ => Real.logb 2 (n:ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  let k (n : ℕ) := Nat.log 2 n+1
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun m => eventually_atTop.2 ⟨2^m,fun n hn => ?_⟩
    exact (Nat.le_log_of_pow_le (by decide) hn).trans (Nat.le_succ _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let C := q1bTimeScore f 1+1/18+(1/18+ε/2)
  apply limsup_le_of_le
  · refine isCoboundedUnder_le_of_le atTop (x := 0) fun n => div_nonneg (hf n) ?_
    by_cases hn : n=0
    · simp [hn]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1≤n by omega))
  · filter_upwards [hk.eventually (hdef (ε/2) (by positivity)),
      tendsto_atTop.1 hlog (max 1 (2*C/ε)),
      (eventually_ge_atTop 1 : ∀ᶠ n : ℕ in atTop, 1≤n)] with n hd hL hn
    obtain ⟨r,hr,hrk,hm,hD⟩ := hd
    have hp : 0<Real.logb 2 (n:ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
    have hn' : n<2^(k n) := Nat.lt_pow_succ_log_self (by decide) _
    have hkn : (k n:ℝ)≤Real.logb 2 (n:ℝ)+1 := by
      have hx := Nat.pow_log_le_self (2:ℕ) (show n≠0 by omega)
      have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
        (show 0<(2:ℝ)^Nat.log 2 n by positivity)
        (show (2:ℝ)^Nat.log 2 n≤(n:ℝ) by exact_mod_cast hx)
      rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] at hh
      simpa only [k,Nat.cast_add,Nat.cast_one] using add_le_add_left hh 1
    have hC : C≤(ε/2)*Real.logb 2 (n:ℝ) := by
      have hh := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hL)
      nlinarith only [hh]
    rw [div_le_iff₀ hp]
    dsimp only [C] at hC
    nlinarith only [hm n hn hn'.le,logb_le_dyadic_cutoff hr hrk,hD,hkn,hC,
      mul_nonneg hε.le (sub_nonneg.mpr hkn),q1b_energy_bound_of_ancestry f r hr]

/-- Loss from evaluating the actual active affine function at the ideal pair. -/
noncomputable def q1bAffineLoss (a b c d : ℝ) : ℝ :=
  q1bClippedScore c d - q1bClippedScore a b +
    q1bScoreWeight a b*(a-c)+(1-q1bScoreWeight a b)*(b-d)

lemma q1b_affine_loss_nonneg (a b c d : ℝ) : 0≤q1bAffineLoss a b c d := by
  unfold q1bAffineLoss
  linarith only [q1b_clipped_affine_bound a b c d]

/-- Below clipping, the loss is one third of the ideal gap if the actual
active affine function selects the opposite endpoint, and zero otherwise. -/
theorem q1b_affine_loss_small_gap (a b c d : ℝ) (hab : |a-b|≤1/6)
    (hcd : |c-d|≤1/6) :
    q1bAffineLoss a b c d = if b≤a then max (d-c) 0 / 3 else max (c-d) 0 / 3 := by
  unfold q1bAffineLoss q1bScoreWeight
  rw [q1b_clipped_score_formula a b,q1b_clipped_score_formula c d,min_eq_left hab,min_eq_left hcd]
  by_cases h : b≤a
  · rw [if_pos h,if_pos h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)] at *
    rw [if_pos hab]
    by_cases g : d≤c
    · rw [max_eq_left g,abs_of_nonneg (sub_nonneg.mpr g),max_eq_right (sub_nonpos.mpr g)]
      ring
    · have g' : c≤d := le_of_not_ge g
      rw [max_eq_right g',abs_of_nonpos (sub_nonpos.mpr g'),max_eq_left (sub_nonneg.mpr g')]
      ring
  · have h' : a≤b := le_of_not_ge h
    rw [if_neg h,if_neg h,max_eq_right h',abs_of_nonpos (sub_nonpos.mpr h')]
    have hab' : b-a≤1/6 := (le_abs_self _).trans (by rwa [abs_sub_comm])
    rw [if_pos hab']
    by_cases g : d≤c
    · rw [max_eq_left g,abs_of_nonneg (sub_nonneg.mpr g),max_eq_left (sub_nonneg.mpr g)]
      ring
    · have g' : c≤d := le_of_not_ge g
      rw [max_eq_right g',abs_of_nonpos (sub_nonpos.mpr g'),max_eq_right (sub_nonpos.mpr g')]
      ring

noncomputable def q1bAncestryLoss (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | d+1, n => q1bAffineLoss (f n) (f (n+1)) (q1bRefinement f n) (q1bRefinement f (n+1)) +
      q1bAncestryLoss f d (n/2)

lemma q1b_ancestry_loss_nonneg (f : ℕ → ℝ) (d n : ℕ) : 0≤q1bAncestryLoss f d n := by
  induction d generalizing n with
  | zero => exact le_rfl
  | succ d ih =>
    exact add_nonneg (q1b_affine_loss_nonneg _ _ _ _) (ih (n/2))

/-- The error charged by the signed criterion is exactly the score excess
plus the nonnegative losses in its supporting-affine comparisons. -/
theorem q1b_ancestry_defect_eq_excess_add_loss (f : ℕ → ℝ) (d n : ℕ) :
    q1bAncestryDefect f d n = q1bTimeScore f n - q1bTimeScore f (n/2^d) -
      (d:ℝ)/18 + q1bAncestryLoss f d n := by
  induction d generalizing n with
  | zero => simp [q1bAncestryDefect,q1bAncestryLoss]
  | succ d ih =>
    have h := ih (n/2)
    rw [Nat.div_div_eq_div_mul,← pow_succ'] at h
    rw [q1bAncestryDefect,q1bAncestryLoss,h]
    simp only [Nat.cast_add,Nat.cast_one]
    unfold q1bDirectedDefect q1bRefinementRoom q1bTimeScore q1bAffineLoss
    ring

/-- Near a saturated ancestry bound, the active-face changes consume at most
the available signed error budget and the distance from saturation. -/
theorem q1b_ancestry_loss_le_near_saturation (f : ℕ → ℝ) (d n : ℕ) (C ε : ℝ)
    (hdef : q1bAncestryDefect f d n≤C)
    (hpeak : q1bTimeScore f (n/2^d)+((d:ℝ)+1)/18-ε≤f n) :
    q1bAncestryLoss f d n≤C+ε := by
  have h := q1b_ancestry_defect_eq_excess_add_loss f d n
  have hs := q1b_value_le_score (f n) (f (n+1))
  change f n≤q1bTimeScore f n+1/18 at hs
  linarith only [h,hs,hdef,hpeak]

#print axioms q1b_clipped_refinement_best
#print axioms q1b_clipped_affine_bound
#print axioms q1b_room_ge_slack
#print axioms q1b_time_score_ancestry
#print axioms q1b_energy_bound_of_ancestry
#print axioms q1b_record_bound_of_ancestry
#print axioms q1b_limsup_of_ancestry
#print axioms q1b_record_comparison_of_strict_ancestry
#print axioms q1b_limsup_of_strict_record_ancestry
#print axioms q1b_record_comparison_of_dyadic_maxima
#print axioms q1b_limsup_of_dyadic_maxima
#print axioms q1b_affine_loss_small_gap
#print axioms q1b_ancestry_defect_eq_excess_add_loss
#print axioms q1b_ancestry_loss_le_near_saturation

end GreedyDiscrepancy.Circle
