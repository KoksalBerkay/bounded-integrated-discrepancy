import GreedyDiscrepancy.ConstQ1bLift

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

/-- The middle value in one binary energy refinement. -/
noncomputable def q1bPeakMid (a b : ℝ) : ℝ := (a+b)/2+1/12

/-- The maximum seen after a finite number of midpoint refinements of two endpoints. -/
noncomputable def q1bRefinedPeak : ℕ → ℝ → ℝ → ℝ
  | 0, a, b => max a b
  | d+1, a, b => max (q1bRefinedPeak d a (q1bPeakMid a b)) (q1bRefinedPeak d (q1bPeakMid a b) b)

lemma q1b_refined_peak_mono (d : ℕ) {a b a' b' : ℝ} (ha : a≤a') (hb : b≤b') :
    q1bRefinedPeak d a b ≤ q1bRefinedPeak d a' b' := by
  induction d generalizing a b a' b' with
  | zero => exact max_le_max ha hb
  | succ d ih =>
    have hmid : q1bPeakMid a b ≤ q1bPeakMid a' b' := by unfold q1bPeakMid; linarith only [ha,hb]
    exact max_le_max (ih ha hmid) (ih hmid hb)

lemma q1b_refined_peak_symm (d : ℕ) (a b : ℝ) : q1bRefinedPeak d a b = q1bRefinedPeak d b a := by
  induction d generalizing a b with
  | zero => exact max_comm _ _
  | succ d ih =>
    rw [q1bRefinedPeak,q1bRefinedPeak,show q1bPeakMid b a=q1bPeakMid a b by unfold q1bPeakMid; ring]
    rw [max_comm,ih a (q1bPeakMid a b),ih (q1bPeakMid a b) b]

lemma q1b_refined_peak_step (d : ℕ) (a b : ℝ) :
    q1bRefinedPeak (d+1) a b = q1bRefinedPeak d (max a b) (q1bPeakMid a b) := by
  rw [q1bRefinedPeak,q1b_refined_peak_symm d (q1bPeakMid a b) b]
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, max_eq_right (q1b_refined_peak_mono d hab le_rfl)]
  · rw [max_eq_left hba, max_eq_left (q1b_refined_peak_mono d hba le_rfl)]

/-- Exact peak formula for the adjacent differences in the binary recurrence. -/
theorem q1b_refined_peak_formula (d : ℕ) (a b : ℝ) (h : |a-b| ≤ 1/6) :
    q1bRefinedPeak d a b = max a b + (d:ℝ)/18 +
      (1-(-1/2:ℝ)^d)*(1/18-|a-b|)/3 := by
  induction d generalizing a b with
  | zero => simp [q1bRefinedPeak]
  | succ d ih =>
    let m := max a b
    let g := |a-b|
    let c := q1bPeakMid a b
    have hc : c-m=1/12-g/2 := by
      rcases le_total a b with hab | hba
      · simp only [c,m,g,q1bPeakMid,max_eq_right hab,abs_of_nonpos (sub_nonpos.mpr hab)]
        ring
      · simp only [c,m,g,q1bPeakMid,max_eq_left hba,abs_of_nonneg (sub_nonneg.mpr hba)]
        ring
    have hg : 0 ≤ g := abs_nonneg _
    have hm : m ≤ c := by linarith only [hc,h]
    have hd : |m-c| ≤ 1/6 := by rw [abs_of_nonpos (sub_nonpos.mpr hm)]; linarith only [hc,hg]
    rw [q1b_refined_peak_step]
    change q1bRefinedPeak d m c = m + ((d+1:ℕ):ℝ)/18+(1-(-1/2:ℝ)^(d+1))*(1/18-g)/3
    rw [ih m c hd,max_eq_right hm,abs_of_nonpos (sub_nonpos.mpr hm),pow_succ]
    push_cast
    rw [show -(m-c)=1/12-g/2 by linarith only [hc],show c=m+(1/12-g/2) by linarith only [hc]]
    ring

lemma q1b_refinement_even (f : ℕ → ℝ) (n : ℕ) : q1bRefinement f (2*n)=f n := by
  rw [q1bRefinement,if_pos (by omega),show 2*n/2=n by omega]

lemma q1b_refinement_odd (f : ℕ → ℝ) (n : ℕ) : q1bRefinement f (2*n+1)=q1bPeakMid (f n) (f (n+1)) := by
  rw [q1bRefinement,if_neg (by omega),show (2*n+1)/2=n by omega,q1bPeakMid]

lemma q1b_repeated_lift_succ_right (f : ℕ → ℝ) (d : ℕ) :
    q1bRepeatedLift f (d+1)=q1bRepeatedLift (q1bRefinement f) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change q1bRefinement (q1bRepeatedLift f (d+1)) = q1bRefinement (q1bRepeatedLift (q1bRefinement f) d)
    rw [ih]

/-- The recursive peak is both a bound and an attained value on the refined grid. -/
theorem q1b_refined_peak_spec (d : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    (∀ i ≤ 2^d, q1bRepeatedLift f d (2^d*n+i) ≤ q1bRefinedPeak d (f n) (f (n+1))) ∧
    (∃ i ≤ 2^d, q1bRepeatedLift f d (2^d*n+i) = q1bRefinedPeak d (f n) (f (n+1))) := by
  induction d generalizing f n with
  | zero =>
    simp only [pow_zero,one_mul,q1bRepeatedLift,q1bRefinedPeak]
    constructor
    · intro i hi
      interval_cases i
      · simpa only [add_zero] using le_max_left (f n) (f (n+1))
      · exact le_max_right _ _
    · rcases le_total (f n) (f (n+1)) with h | h
      · exact ⟨1,le_rfl,(max_eq_right h).symm⟩
      · exact ⟨0,by decide,by rw [add_zero,max_eq_left h]⟩
  | succ d ih =>
    let g := q1bRefinement f
    let H := (2:ℕ)^d
    have hl : g (2*n) = f n := q1b_refinement_even _ _
    have hm : g (2*n+1)=q1bPeakMid (f n) (f (n+1)) := q1b_refinement_odd _ _
    have hr : g (2*n+1+1)=f (n+1) := by
      dsimp [g]
      rw [show 2*n+1+1=2*(n+1) by omega,q1b_refinement_even]
    have left := ih g (2*n)
    have right := ih g (2*n+1)
    rw [hl,hm] at left
    rw [hm,hr] at right
    rw [q1b_repeated_lift_succ_right,q1bRefinedPeak,pow_succ' (2:ℕ)]
    change (∀ i ≤ 2*H, q1bRepeatedLift g d (2*H*n+i) ≤ _) ∧ (∃ i ≤ 2*H, _)
    have hleft (i : ℕ) : 2*H*n+i=H*(2*n)+i := by ring
    have hright (i : ℕ) : 2*H*n+(H+i)=H*(2*n+1)+i := by ring
    constructor
    · intro i hi
      by_cases hil : i≤H
      · rw [hleft]
        exact (left.1 i hil).trans (le_max_left _ _)
      · let j := i-H
        have hj : j≤H := by dsimp [j]; omega
        rw [show i=H+j by dsimp [j]; omega,hright]
        exact (right.1 j hj).trans (le_max_right _ _)
    · rcases le_total (q1bRefinedPeak d (f n) (q1bPeakMid (f n) (f (n+1))))
          (q1bRefinedPeak d (q1bPeakMid (f n) (f (n+1))) (f (n+1))) with h | h
      · obtain ⟨i,hi,he⟩ := right.2
        refine ⟨H+i, by dsimp [H]; omega,?_⟩
        rw [hright,max_eq_right h]
        exact he
      · obtain ⟨i,hi,he⟩ := left.2
        refine ⟨i,by dsimp [H]; omega,?_⟩
        rw [hleft,max_eq_left h]
        exact he

noncomputable def q1bBinaryRecord (k : ℕ) : ℝ :=
  (Finset.range (2^k+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ e

lemma q1b_refinement_e : q1bRefinement e = e := by
  funext n
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [show n=2*(n/2) by omega,q1b_refinement_even,e_even]
  · rw [show n=2*(n/2)+1 by omega,q1b_refinement_odd,q1bPeakMid,e_odd]

lemma q1b_repeated_lift_e (d : ℕ) : q1bRepeatedLift e d = e := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [q1bRepeatedLift,ih,q1b_refinement_e]

/-- Exact record at dyadic times for every one-start greedy sequence. -/
theorem q1b_binary_record_formula (k : ℕ) :
    q1bBinaryRecord k = (k:ℝ)/18+7/54+(-1/2:ℝ)^k/27 := by
  have h := q1b_refined_peak_spec k e 0
  rw [q1b_repeated_lift_e] at h
  simp only [mul_zero,zero_add,e_zero,e_one] at h
  have heq : q1bBinaryRecord k = q1bRefinedPeak k 0 (1/6) := by
    unfold q1bBinaryRecord
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun i hi => h.1 i (by have hh := Finset.mem_range.mp hi; omega))
    · obtain ⟨i,hi,he⟩ := h.2
      rw [← he]
      exact Finset.le_sup' e (Finset.mem_range.mpr (by omega))
  rw [heq,q1b_refined_peak_formula]
  · rw [max_eq_right (by norm_num : (0:ℝ)≤1/6),zero_sub,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤1/6)]
    ring
  · norm_num [abs_of_nonpos]

/-- The signed corrections in each binary octave are explicit and summable. -/
theorem q1b_binary_record_increment (k : ℕ) :
    q1bBinaryRecord (k+1)-q1bBinaryRecord k = (1-(-1/2:ℝ)^k)/18 := by
  rw [q1b_binary_record_formula,q1b_binary_record_formula,pow_succ]
  push_cast
  ring

private lemma lift_finite_trace (xs : ℕ → List ℝ) (m N : ℕ)
    (hstep : ∀ n, m≤n → n<N → ∃ a, xs (n+1)=a::xs n ∧ IsStep B2 (xs n) a) :
    ∃ ys : ℕ → List ℝ, ys (2*m)=q1bLiftList (xs m) ∧
      (∀ n, 2*m≤n → n≤2*N →
        energy (ys n)=q1bRefinement (fun k => energy (xs k)) n) ∧
      (∀ n, 2*m≤n → n<2*N → ∃ a, ys (n+1)=a::ys n ∧ IsStep B2 (ys n) a) := by
  classical
  let a (n : ℕ) : ℝ := if h : m≤n ∧ n<N then (hstep n h.1 h.2).choose else 0
  have ha (n : ℕ) (hm : m≤n) (hn : n<N) : xs (n+1)=a n::xs n ∧ IsStep B2 (xs n) (a n) := by
    dsimp only [a]
    rw [dif_pos ⟨hm,hn⟩]
    exact (hstep n hm hn).choose_spec
  let ys (n : ℕ) : List ℝ := if n%2=0 then q1bLiftList (xs (n/2)) else
    a (n/2)/2 :: q1bLiftList (xs (n/2))
  have he (n : ℕ) : ys (2*n)=q1bLiftList (xs n) := by
    dsimp only [ys]
    rw [if_pos (by omega),show 2*n/2=n by omega]
  have ho (n : ℕ) : ys (2*n+1)=a n/2::q1bLiftList (xs n) := by
    dsimp only [ys]
    rw [if_neg (by omega),show (2*n+1)/2=n by omega]
  refine ⟨ys,he m,?_,?_⟩
  · intro n hm hn
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [show n=2*(n/2) by omega,he,q1b_refinement_even,(q1bLiftList_rel _).energy_eq]
    · have hh := (ha (n/2) (by omega) (by omega)).1
      have hmid := (q1bLiftList_rel (xs (n/2))).mid_energy (a (n/2)/2)
      rw [show 2*(a (n/2)/2)=a (n/2) by ring,← hh] at hmid
      rw [show n=2*(n/2)+1 by omega,ho,hmid,q1b_refinement_odd,q1bPeakMid]
  · intro n hm hn
    obtain ⟨heq,hmin⟩ := ha (n/2) (by omega) (by omega)
    obtain ⟨hl,hr⟩ := q1b_lift_step (q1bLiftList_rel (xs (n/2))) hmin
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [show n=2*(n/2) by omega,he,ho]
      exact ⟨_,rfl,hl⟩
    · rw [show n=2*(n/2)+1 by omega,show 2*(n/2)+1+1=2*(n/2+1) by omega,he,ho,heq]
      exact ⟨_,rfl,hr⟩

/-- The iterated binary refinement of an actual finite energy trace is
realized by a greedy trace from the corresponding antipodally lifted seed. -/
theorem q1b_repeated_lift_finite_trace (xs : ℕ → List ℝ) (m N : ℕ)
    (hstep : ∀ n, m≤n → n<N → ∃ a, xs (n+1)=a::xs n ∧ IsStep B2 (xs n) a) (d : ℕ) :
    ∃ ys : ℕ → List ℝ, ys (2^d*m) = (q1bLiftList^[d]) (xs m) ∧
      (∀ n, 2^d*m≤n → n≤2^d*N →
        energy (ys n)=q1bRepeatedLift (fun k => energy (xs k)) d n) ∧
      (∀ n, 2^d*m≤n → n<2^d*N → ∃ a, ys (n+1)=a::ys n ∧ IsStep B2 (ys n) a) := by
  induction d with
  | zero => exact ⟨xs,by simp,by simp [q1bRepeatedLift],by simpa using hstep⟩
  | succ d ih =>
    obtain ⟨ys,hseed,hen,hys⟩ := ih
    obtain ⟨zs,hz₀,hzen,hzs⟩ := lift_finite_trace ys ((2:ℕ)^d*m) ((2:ℕ)^d*N) hys
    have heq (i : ℕ) : (2:ℕ)^(d+1)*i = 2*(2^d*i) := by rw [pow_succ']; ring
    simp only [heq]
    refine ⟨zs,?_,?_,hzs⟩
    · rw [hz₀,hseed,Function.iterate_succ',Function.comp_apply]
    · intro i hi hj
      rw [hzen i hi hj,q1bRepeatedLift]
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · rw [show i=2*(i/2) by omega,q1b_refinement_even,q1b_refinement_even]
        exact hen _ (by omega) (by omega)
      · rw [show i=2*(i/2)+1 by omega,q1b_refinement_odd,q1b_refinement_odd,
          hen (i/2) (by omega) (by omega), hen (i/2+1) (by omega) (by omega)]

#print axioms q1b_refined_peak_formula
#print axioms q1b_refined_peak_spec
#print axioms q1b_binary_record_formula
#print axioms q1b_binary_record_increment
#print axioms q1b_repeated_lift_finite_trace

end GreedyDiscrepancy.Circle
