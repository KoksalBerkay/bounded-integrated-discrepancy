import GreedyDiscrepancy.EnergySharpCells

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open MeasureTheory Set Filter

private lemma Kp_append_arc (xs ys : List ℝ) (x : ℝ) :
    Kp (xs ++ ys) x = Kp xs x + Kp ys x := by
  simp [Kp]

private lemma Kp_cons_arc (xs : List ℝ) (x y : ℝ) :
    Kp (x :: xs) y = saw (y-x) + Kp xs y := rfl

private lemma same_sign_fract {x y : ℝ}
    (hx : -1<x ∧ x<1) (hy : -1<y ∧ y<1) (h : (0≤x) ↔ (0≤y)) :
    Int.fract x-Int.fract y = x-y := by
  by_cases h0 : 0≤x
  · rw [Int.fract_eq_self.mpr ⟨h0,hx.2⟩, Int.fract_eq_self.mpr ⟨h.mp h0,hy.2⟩]
  · have h1 : ¬ 0≤y := fun hy => h0 (h.mpr hy)
    have hfx : Int.fract x = x+1 := by
      rw [← Int.fract_add_one, Int.fract_eq_self.mpr ⟨by linarith [hx.1], by linarith⟩]
    have hfy : Int.fract y = y+1 := by
      rw [← Int.fract_add_one, Int.fract_eq_self.mpr ⟨by linarith [hy.1], by linarith⟩]
    rw [hfx,hfy]
    ring

/-- Normalize the points in the half-open arc starting at `a` of length `l`. -/
noncomputable def q1bRescaledArc (ys : List ℝ) (a l : ℝ) : List ℝ :=
  ys.map fun y => (y-a)/l

private lemma inside_comp_Kp {ys : List ℝ} {a l t : ℝ} (hl : 0<l) (hl₁ : l≤1)
    (hy : ∀ y ∈ ys, a≤y ∧ y<a+l) (ht : t∈Ico (0:ℝ) 1) :
    Kp ys (a+l*t)-Kp (q1bRescaledArc ys a l) t -
      (Kp ys a-Kp (q1bRescaledArc ys a l) 0) = (ys.length : ℝ)*(1-l)*t := by
  have hterm (y : ℝ) (hh : a≤y ∧ y<a+l) (s : ℝ) (hs : s∈Ico (0:ℝ) 1) :
      saw (a+l*s-y)-saw (s-(y-a)/l) = (1-l)*s+y-a-(y-a)/l := by
    have hq0 : 0≤(y-a)/l := div_nonneg (by linarith [hh.1]) hl.le
    have hq1 : (y-a)/l<1 := (div_lt_one hl).2 (by linarith [hh.2])
    have hls0 := mul_nonneg hl.le hs.1
    have hls1 : l*s<l := by simpa using mul_lt_mul_of_pos_left hs.2 hl
    have hsg : (0≤a+l*s-y) ↔ (0≤s-(y-a)/l) := by
      rw [sub_nonneg,sub_nonneg,div_le_iff₀ hl]
      constructor <;> intro h <;> linarith only [h]
    have he := same_sign_fract (x := a+l*s-y) (y := s-(y-a)/l)
      ⟨by linarith [hh.2],by linarith [hh.1]⟩
      ⟨by linarith [hs.1],by linarith [hs.2]⟩ hsg
    unfold saw
    linarith only [he]
  induction ys with
  | nil => simp [Kp,q1bRescaledArc]
  | cons y ys ih =>
    have hh := hy y (List.mem_cons_self ..)
    have hi := ih fun x hx => hy x (List.mem_cons_of_mem _ hx)
    have h₁ := hterm y hh t ht
    have h₀ := hterm y hh 0 ⟨le_rfl,zero_lt_one⟩
    simp only [mul_zero,add_zero] at h₀
    simp only [q1bRescaledArc,List.map_cons,Kp_cons_arc,List.length_cons,Nat.cast_add,
      Nat.cast_one] at hi ⊢
    linarith only [hi,h₁,h₀]

private lemma outside_comp_Kp {zs : List ℝ} {a l t : ℝ} (hl : 0<l)
    (hz : ∀ y ∈ zs, a+l≤y ∧ y<a+1) (ht : t∈Ico (0:ℝ) 1) :
    Kp zs (a+l*t)-Kp zs a = -(zs.length : ℝ)*l*t := by
  induction zs with
  | nil => simp [Kp]
  | cons y zs ih =>
    obtain ⟨hy₀,hy₁⟩ := hz y (List.mem_cons_self ..)
    have hi := ih fun x hx => hz x (List.mem_cons_of_mem _ hx)
    have hls₀ := mul_nonneg hl.le ht.1
    have hls₁ : l*t<l := by simpa using mul_lt_mul_of_pos_left ht.2 hl
    have he := same_sign_fract (x:=a+l*t-y) (y:=a-y)
      ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by
        constructor <;> intro h <;> linarith)
    simp only [Kp_cons_arc,List.length_cons,Nat.cast_add,Nat.cast_one,saw] at ⊢
    linarith only [he,hi]

/-- On the open side of the seam, the external contribution to the
centered discrepancy is affine and its slope is exactly the count mismatch. -/
theorem q1b_arc_Kp_affine {ys zs : List ℝ} {a l t : ℝ} (hl : 0<l) (hl₁ : l≤1)
    (hy : ∀ y ∈ ys, a≤y ∧ y<a+l) (hz : ∀ y ∈ zs, a+l≤y ∧ y<a+1)
    (ht : t∈Ico (0:ℝ) 1) :
    Kp (ys++zs) (a+l*t)-Kp (q1bRescaledArc ys a l) t =
      Kp (ys++zs) a-Kp (q1bRescaledArc ys a l) 0 +
      ((ys.length : ℝ)-(ys++zs).length*l)*t := by
  have hi := inside_comp_Kp hl hl₁ hy ht
  have ho := outside_comp_Kp hl hz ht
  simp only [Kp_append_arc,List.length_append,Nat.cast_add]
  linarith only [hi,ho]


private lemma arc_Kp_ii (xs : List ℝ) (a l u v : ℝ) :
    IntervalIntegrable (fun t => Kp xs (a+l*t)) volume u v :=
  ii_of_bound ((Kp_meas xs).comp (by fun_prop)) (xs.length/2) (fun t => abs_Kp_le xs _) u v

private lemma arc_Kp_sq_ii (xs : List ℝ) (a l u v : ℝ) :
    IntervalIntegrable (fun t => Kp xs (a+l*t)^2) volume u v :=
  ii_of_bound (((Kp_meas xs).comp (by fun_prop)).pow_const 2) ((xs.length/2)^2)
    (fun t => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_Kp_le xs _) 2) u v

private lemma arc_integral_comp {f : ℝ→ℝ} {a l u v : ℝ} (hl : l≠0) :
    (∫ t in u..v, f (a+l*t)) = (∫ x in a+l*u..a+l*v, f x)/l := by
  simpa only [div_eq_mul_inv,smul_eq_mul,mul_comm] using
    (intervalIntegral.integral_comp_add_mul (f:=f) (a:=u) (b:=v) hl a)

private lemma arc_integral_Kp (xs : List ℝ) {a l u v : ℝ} (hl : l≠0) :
    (∫ t in u..v, Kp xs (a+l*t)) = (Qp xs (a+l*v)-Qp xs (a+l*u))/l := by
  rw [arc_integral_comp hl,integral_Kp_eq_Qp_sub]

private lemma arc_Q_cont (xs : List ℝ) : Continuous (Qp xs) :=
  ((pot_continuous B2_continuous xs).neg.div_const _)

private lemma phase_Q_right (y x : ℝ) :
    HasDerivWithinAt (phi y) (saw (x-y)) (Ici x) x := by
  let k : ℤ := ⌊x-y⌋
  let r : ℝ → ℝ := fun u => u-y-k
  have hfloor : (k : ℝ) ≤ x-y := Int.floor_le _
  have htop : x < y+k+1 := by linarith [Int.lt_floor_add_one (x-y)]
  have hr : HasDerivAt r 1 x := ((hasDerivAt_id x).sub_const y).sub_const (k : ℝ)
  have hd : HasDerivAt (fun u => -((r u)^2-r u+1/6)/2) (saw (x-y)) x := by
    refine ((((hr.pow 2).sub hr).add_const (1/6)).neg.div_const 2).congr_deriv ?_
    simp only [r,saw,Int.fract,k]
    ring
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (le_refl x)
  filter_upwards [Ico_mem_nhdsGE htop] with u hu
  have h₀ : 0≤r u := by dsimp [r]; linarith [hu.1]
  have h₁ : r u≤1 := by dsimp [r]; linarith [hu.2]
  have he : r u+k=u-y := by dsimp [r]; ring
  rw [phi,←he,B2_kernel.int_shift,B2_eq_on h₀ h₁]

private lemma arc_Q_right (xs : List ℝ) (x : ℝ) :
    HasDerivWithinAt (Qp xs) (Kp xs x) (Ici x) x := by
  induction xs with
  | nil => simpa [Qp_nil,Kp] using hasDerivWithinAt_const x (Ici x) (0:ℝ)
  | cons y ys ih =>
    rw [Qp_cons,Kp_cons_arc,add_comm]
    exact ih.add (phase_Q_right y x)

private lemma arc_Kp_moment_ii (xs : List ℝ) (a l : ℝ) :
    IntervalIntegrable (fun t => (t-1/2)*Kp xs (a+l*t)) volume 0 1 :=
  IntervalIntegrable.continuousOn_mul (arc_Kp_ii xs a l 0 1) (by fun_prop)

private lemma arc_Kp_firstMoment (xs : List ℝ) {a l : ℝ} (hl : 0<l) :
    (∫ t in (0:ℝ)..1, (t-1/2)*Kp xs (a+l*t)) =
      ((Qp xs a+Qp xs (a+l))/2-(∫ t in (0:ℝ)..1, Qp xs (a+l*t)))/l := by
  let F : ℝ → ℝ := fun t => Qp xs (a+l*t)
  have hf : Continuous F := (arc_Q_cont xs).comp (by fun_prop)
  have hd (t : ℝ) : HasDerivWithinAt F (l*Kp xs (a+l*t)) (Ici t) t := by
    have ht : HasDerivAt (fun u : ℝ => a+l*u) l t := by
      simpa using ((hasDerivAt_id t).const_mul l).const_add a
    have hm : MapsTo (fun u => a+l*u) (Ici t) (Ici (a+l*t)) := by
      intro u hu
      have h : t≤u := hu
      change a+l*t≤a+l*u
      linarith only [mul_le_mul_of_nonneg_left h hl.le]
    simpa only [F,Function.comp_def,mul_comm] using
      (arc_Q_right xs (a+l*t)).comp t ht.hasDerivWithinAt hm
  have hi := arc_Kp_moment_ii xs a l
  have he :
      (∫ t in (0:ℝ)..1, F t+l*((t-1/2)*Kp xs (a+l*t))) =
        (1-1/2)*F 1-(0-1/2)*F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      zero_le_one (by fun_prop : ContinuousOn (fun t : ℝ => (t-1/2)*F t) (Icc 0 1))
    · intro t _
      have ht := ((hasDerivAt_id t).sub_const (1/2)).hasDerivWithinAt (s:=Ici t)
      have hh := (ht.mul (hd t)).mono Ioi_subset_Ici_self
      exact hh.congr_deriv (by simp only [id_eq]; ring)
    · exact (hf.intervalIntegrable _ _).add (hi.const_mul l)
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hi.const_mul l),
    intervalIntegral.integral_const_mul] at he
  apply (eq_div_iff hl.ne').2
  simp only [F,mul_one,mul_zero,add_zero] at he
  linarith only [he]

private lemma arc_difference_integral {ys zs : List ℝ} {a l u : ℝ} (hl : 0<l) (hl₁ : l≤1)
    (hy : ∀ y ∈ ys, a≤y ∧ y<a+l) (hz : ∀ y ∈ zs, a+l≤y ∧ y<a+1)
    (hu : u∈Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..u, Kp (ys++zs) (a+l*t)-Kp (q1bRescaledArc ys a l) t) =
      (Kp (ys++zs) a-Kp (q1bRescaledArc ys a l) 0)*u +
      ((ys.length : ℝ)-(ys++zs).length*l)*u^2/2 := by
  let c := Kp (ys++zs) a-Kp (q1bRescaledArc ys a l) 0
  let d := (ys.length:ℝ)-(ys++zs).length*l
  have he :
      (∫ t in (0:ℝ)..u, Kp (ys++zs) (a+l*t)-Kp (q1bRescaledArc ys a l) t) =
        ∫ t in (0:ℝ)..u, c+d*t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_singleton (1:ℝ)).ae_notMem volume] with t ht hmem
    rw [Set.uIoc_of_le hu.1] at hmem
    exact q1b_arc_Kp_affine hl hl₁ hy hz
      ⟨hmem.1.le,lt_of_le_of_ne (hmem.2.trans hu.2) ht⟩
  have hd : IntervalIntegrable (fun t : ℝ => d*t) volume 0 u :=
    (by fun_prop : Continuous fun t : ℝ => d*t).intervalIntegrable _ _
  rw [he,intervalIntegral.integral_add intervalIntegrable_const hd,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,integral_id]
  simp only [sub_zero,smul_eq_mul,zero_pow (by decide : (2:ℕ)≠0)]
  ring

/-- The linear coefficient of the external discrepancy is the count mismatch,
and the constant coefficient after centering is the potential secant. -/
theorem q1b_arc_Kp_centered {ys zs : List ℝ} {a l t : ℝ} (hl : 0<l) (hl₁ : l≤1)
    (hy : ∀ y ∈ ys, a≤y ∧ y<a+l) (hz : ∀ y ∈ zs, a+l≤y ∧ y<a+1)
    (ht : t∈Ico (0:ℝ) 1) :
    Kp (ys++zs) (a+l*t)-Kp (q1bRescaledArc ys a l) t =
      (Qp (ys++zs) (a+l)-Qp (ys++zs) a)/l +
      ((ys.length : ℝ)-(ys++zs).length*l)*(t-1/2) := by
  have he := arc_difference_integral hl hl₁ hy hz (u:=1) ⟨zero_le_one,le_rfl⟩
  rw [intervalIntegral.integral_sub (arc_Kp_ii _ _ _ _ _)
      (ii_of_bound (Kp_meas _) _ (abs_Kp_le _) _ _),
    arc_integral_Kp _ hl.ne',integral_Kp_eq_Qp_sub] at he
  have hp := Qp_int_shift (q1bRescaledArc ys a l) 0 1
  simp only [zero_add,Int.cast_one] at hp
  simp only [hp,mul_one,mul_zero,add_zero,sub_self,sub_zero,one_pow] at he
  linarith only [he,q1b_arc_Kp_affine hl hl₁ hy hz ht]

/-- After rescaling, the restricted global potential is the local circle
potential plus a quadratic whose endpoint secant and curvature are explicit. -/
theorem q1b_arc_Q_quadratic {ys zs : List ℝ} {a l t : ℝ} (hl : 0<l) (hl₁ : l≤1)
    (hy : ∀ y ∈ ys, a≤y ∧ y<a+l) (hz : ∀ y ∈ zs, a+l≤y ∧ y<a+1)
    (ht : t∈Icc (0:ℝ) 1) :
    (Qp (ys++zs) (a+l*t)-Qp (ys++zs) a)/l -
      (Qp (q1bRescaledArc ys a l) t-Qp (q1bRescaledArc ys a l) 0) =
      ((Qp (ys++zs) (a+l)-Qp (ys++zs) a)/l)*t +
      ((ys.length : ℝ)-(ys++zs).length*l)*(t^2-t)/2 := by
  have he (u : ℝ) (hu : u∈Icc (0:ℝ) 1) := arc_difference_integral hl hl₁ hy hz hu
  have hint (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
      (Qp (ys++zs) (a+l*u)-Qp (ys++zs) a)/l -
        (Qp (q1bRescaledArc ys a l) u-Qp (q1bRescaledArc ys a l) 0) =
        (Kp (ys++zs) a-Kp (q1bRescaledArc ys a l) 0)*u +
          ((ys.length : ℝ)-(ys++zs).length*l)*u^2/2 := by
    have hh := he u hu
    rw [intervalIntegral.integral_sub (arc_Kp_ii _ _ _ _ _)
        (ii_of_bound (Kp_meas _) _ (abs_Kp_le _) _ _),
      arc_integral_Kp _ hl.ne',integral_Kp_eq_Qp_sub,mul_zero,add_zero] at hh
    exact hh
  have h₁ := hint 1 ⟨zero_le_one,le_rfl⟩
  have hp := Qp_int_shift (q1bRescaledArc ys a l) 0 1
  simp only [zero_add,Int.cast_one] at hp
  simp only [hp,mul_one,sub_self,sub_zero,one_pow] at h₁
  have hm := congrArg (·*t) h₁
  linarith only [hint t ht,hm]


/-- Difference of the endpoint mean and the spatial mean of the potential. -/
noncomputable def q1bArcPotentialMoment (xs : List ℝ) (a l : ℝ) : ℝ :=
  (Qp xs a+Qp xs (a+l))/2-(∫ t in (0:ℝ)..1, Qp xs (a+l*t))

private lemma affine_sq_integral (c d : ℝ) :
    (∫ t in (0:ℝ)..1, (c+d*(t-1/2))^2) = c^2+d^2/12 := by
  have hp :
      (fun t : ℝ => (c+d*(t-1/2))^2) =
        fun t => d^2*(t^2+(2*c-d)/d*t)+(c-d/2)^2 := by
    by_cases hd : d=0
    · subst d
      funext t
      simp
    · funext t
      field_simp
      ring
  rw [hp]
  have hi : IntervalIntegrable (fun t : ℝ => t^2+(2*c-d)/d*t) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => t^2+(2*c-d)/d*t).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
  have heq : (fun t : ℝ => t^2+(2*c-d)/d*t) =
      fun t => t^2+(2*c-d)/d*t+0 := by simp
  rw [heq,integral_quad]
  simp only [one_pow,zero_pow (by decide : (2:ℕ)≠0),zero_pow (by decide : (3:ℕ)≠0),
    sub_zero,mul_one,add_zero,smul_eq_mul]
  by_cases hd : d=0
  · simp [hd]
  · field_simp
    ring

/-- Exact error of replacing an arc's energy by the energy of its rescaled
points. Its quadratic term in the count mismatch is nonpositive. -/
theorem q1b_arc_energy_identity {ys zs : List ℝ} {a l : ℝ} (hl : 0<l) (hl₁ : l≤1)
    (hy : ∀ y ∈ ys, a≤y ∧ y<a+l) (hz : ∀ y ∈ zs, a+l≤y ∧ y<a+1) :
    let xs := ys++zs
    let d := (ys.length : ℝ)-xs.length*l
    2*(∫ x in a..a+l, Kp xs x^2)-l*energy (q1bRescaledArc ys a l) =
      2*(Qp xs (a+l)-Qp xs a)^2/l+
        4*d*q1bArcPotentialMoment xs a l-l*d^2/6 := by
  dsimp only
  let xs := ys++zs
  let d := (ys.length:ℝ)-xs.length*l
  let c := (Qp xs (a+l)-Qp xs a)/l
  let G : ℝ → ℝ := fun t => Kp xs (a+l*t)
  let H : ℝ → ℝ := Kp (q1bRescaledArc ys a l)
  let M := q1bArcPotentialMoment xs a l
  have hi : IntervalIntegrable G volume 0 1 := arc_Kp_ii xs a l 0 1
  have hm : IntervalIntegrable (fun t : ℝ => (t-1/2)*G t) volume 0 1 :=
    arc_Kp_moment_ii xs a l
  have hg2 : IntervalIntegrable (fun t => G t^2) volume 0 1 := arc_Kp_sq_ii xs a l 0 1
  have ha2 : IntervalIntegrable (fun t : ℝ => (c+d*(t-1/2))^2) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => (c+d*(t-1/2))^2).intervalIntegrable _ _
  have hG : (∫ t in (0:ℝ)..1, G t) = c := by
    simpa only [G,c,mul_zero,mul_one,add_zero] using
      (arc_integral_Kp xs (a:=a) (l:=l) (u:=0) (v:=1) hl.ne')
  have hM : (∫ t in (0:ℝ)..1, (t-1/2)*G t) = M/l := arc_Kp_firstMoment xs hl
  have hG2 : (∫ t in (0:ℝ)..1, G t^2) = (∫ x in a..a+l, Kp xs x^2)/l := by
    simpa only [G,mul_zero,mul_one,add_zero] using
      (arc_integral_comp (f:=fun x => Kp xs x^2) (a:=a) (l:=l) (u:=0) (v:=1) hl.ne')
  have he :
      (∫ t in (0:ℝ)..1, H t^2) =
      ∫ t in (0:ℝ)..1, G t^2 - 2*c*G t - 2*d*((t-1/2)*G t) + (c+d*(t-1/2))^2 := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_singleton (1:ℝ)).ae_notMem volume] with t ht hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    have hdiff : G t-H t=c+d*(t-1/2) :=
      q1b_arc_Kp_centered hl hl₁ hy hz ⟨hmem.1.le,lt_of_le_of_ne hmem.2 ht⟩
    linear_combination (c+d*(t-1/2)-H t-G t)*hdiff
  rw [intervalIntegral.integral_add ((hg2.sub (hi.const_mul _)).sub (hm.const_mul _)) ha2,
    intervalIntegral.integral_sub (hg2.sub (hi.const_mul _)) (hm.const_mul _),
    intervalIntegral.integral_sub hg2 (hi.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,hG,hM,hG2,affine_sq_integral] at he
  have hE : energy (q1bRescaledArc ys a l) = 2 * ∫ t in (0:ℝ)..1, H t^2 := b2_energy_eq _
  change 2*(∫ x in a..a+l, Kp xs x^2)-l*energy (q1bRescaledArc ys a l) =
    2*(Qp xs (a+l)-Qp xs a)^2/l+4*d*M-l*d^2/6
  rw [hE,he]
  dsimp only [c]
  field_simp
  ring

private lemma abs_arcPotentialMoment_le {xs : List ℝ} {a l O : ℝ}
    (hO : ∀ u v, Qp xs u-Qp xs v≤O) :
    |q1bArcPotentialMoment xs a l|≤O := by
  let M := (Qp xs a+Qp xs (a+l))/2
  let F : ℝ → ℝ := fun t => Qp xs (a+l*t)
  have hf : IntervalIntegrable F volume 0 1 :=
    ((arc_Q_cont xs).comp (by fun_prop)).intervalIntegrable _ _
  have hb (t : ℝ) : M-O≤F t ∧ F t≤M+O := by
    dsimp only [M,F]
    constructor
    · linarith only [hO a (a+l*t),hO (a+l) (a+l*t)]
    · linarith only [hO (a+l*t) a,hO (a+l*t) (a+l)]
  have hlo := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hf
    (fun t _ => (hb t).1)
  have hhi := intervalIntegral.integral_mono_on zero_le_one hf intervalIntegrable_const
    (fun t _ => (hb t).2)
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul] at hlo hhi
  change |M-(∫ t in (0:ℝ)..1, F t)|≤O
  exact abs_le.mpr ⟨by linarith only [hhi],by linarith only [hlo]⟩

/-- The one-sided arc energy comparison needs just oscillation, with no
assumption on the count mismatch. -/
theorem q1b_arc_energy_le_rescaled {ys zs : List ℝ} {a l O : ℝ} (hl : 0<l) (hl₁ : l≤1)
    (hy : ∀ y ∈ ys, a≤y ∧ y<a+l) (hz : ∀ y ∈ zs, a+l≤y ∧ y<a+1)
    (hO : ∀ u v, Qp (ys++zs) u-Qp (ys++zs) v≤O) :
    2*(∫ x in a..a+l, Kp (ys++zs) x^2) ≤
      l*energy (q1bRescaledArc ys a l)+26*O^2/l := by
  let xs := ys++zs
  let X := Qp xs (a+l)-Qp xs a
  let M := q1bArcPotentialMoment xs a l
  let d := (ys.length:ℝ)-xs.length*l
  have he := q1b_arc_energy_identity hl hl₁ hy hz
  have hx : X^2≤O^2 := by
    have hh : |X|≤O := abs_le.mpr ⟨by dsimp [X]; linarith only [hO a (a+l)],hO (a+l) a⟩
    rw [←sq_abs X]
    exact pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hm : M^2≤O^2 := by
    rw [←sq_abs M]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_arcPotentialMoment_le hO) 2
  have hs : 4*d*M-l*d^2/6 ≤ 24*M^2/l := by
    apply (le_div_iff₀ hl).2
    nlinarith only [sq_nonneg (l*d-12*M)]
  have hx' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ)≤2)) hl.le
  have hm' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤24)) hl.le
  change 2*(∫ x in a..a+l, Kp xs x^2)-l*energy (q1bRescaledArc ys a l) =
    2*X^2/l+4*d*M-l*d^2/6 at he
  calc
    2*(∫ x in a..a+l, Kp xs x^2) =
        l*energy (q1bRescaledArc ys a l)+(2*X^2/l+(4*d*M-l*d^2/6)) := by
      linear_combination he
    _ ≤ l*energy (q1bRescaledArc ys a l)+(2*O^2/l+24*O^2/l) :=
      add_le_add_right (add_le_add hx' (hs.trans hm')) _
    _ = _ := by ring

/-- A global greedy contact in the arc is exactly a contact for its rescaled
local potential with the displayed quadratic external field. -/
theorem q1b_arc_greedy_contact {ys zs : List ℝ} {a l t : ℝ} (hl : 0<l) (hl₁ : l≤1)
    (hy : ∀ y ∈ ys, a≤y ∧ y<a+l) (hz : ∀ y ∈ zs, a+l≤y ∧ y<a+1)
    (ht : t∈Icc (0:ℝ) 1) (hx : IsStep B2 (ys++zs) (a+l*t)) :
    let c := (Qp (ys++zs) (a+l)-Qp (ys++zs) a)/l
    let d := (ys.length:ℝ)-(ys++zs).length*l
    ∀ s∈Icc (0:ℝ) 1,
      Qp (q1bRescaledArc ys a l) s+c*s+d*(s^2-s)/2 ≤
        Qp (q1bRescaledArc ys a l) t+c*t+d*(t^2-t)/2 := by
  dsimp only
  intro s hs
  have hh : (Qp (ys++zs) (a+l*s)-Qp (ys++zs) a)/l ≤
      (Qp (ys++zs) (a+l*t)-Qp (ys++zs) a)/l := by
    apply div_le_div_of_nonneg_right _ hl.le
    have hm := hx (a+l*s)
    unfold Qp
    linarith only [hm]
  linarith only [hh,q1b_arc_Q_quadratic hl hl₁ hy hz ht,q1b_arc_Q_quadratic hl hl₁ hy hz hs]

/-- The potential error of ignoring the field is bounded by its secant and
one eighth of the absolute count mismatch. -/
theorem q1b_arc_unperturbed_contact_error {ys zs : List ℝ} {a l t : ℝ}
    (hl : 0<l) (hl₁ : l≤1)
    (hy : ∀ y ∈ ys, a≤y ∧ y<a+l) (hz : ∀ y ∈ zs, a+l≤y ∧ y<a+1)
    (ht : t∈Icc (0:ℝ) 1) (hx : IsStep B2 (ys++zs) (a+l*t)) :
    let c := (Qp (ys++zs) (a+l)-Qp (ys++zs) a)/l
    let d := (ys.length:ℝ)-(ys++zs).length*l
    ∀ s∈Icc (0:ℝ) 1,
      Qp (q1bRescaledArc ys a l) s≤Qp (q1bRescaledArc ys a l) t+|c|+|d|/8 := by
  dsimp only
  intro s hs
  let c := (Qp (ys++zs) (a+l)-Qp (ys++zs) a)/l
  let d := (ys.length:ℝ)-(ys++zs).length*l
  let w : ℝ → ℝ := fun u => (u^2-u)/2
  have hw (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : -1/8≤w u ∧ w u≤0 := by
    dsimp only [w]
    exact ⟨by nlinarith only [sq_nonneg (u-1/2)],
      by nlinarith only [mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]⟩
  have hc : c*(t-s)≤|c| := by
    have hh : |t-s|≤1 := abs_le.mpr ⟨by linarith only [ht.1,hs.2],by linarith only [ht.2,hs.1]⟩
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hh)
  have hd : d*(w t-w s)≤|d|/8 := by
    have hh : |w t-w s|≤1/8 := abs_le.mpr
      ⟨by linarith only [(hw t ht).1,(hw s hs).2],by linarith only [(hw t ht).2,(hw s hs).1]⟩
    calc
      _ ≤ |d*(w t-w s)| := le_abs_self _
      _ = |d| * |w t-w s| := abs_mul _ _
      _ ≤ |d| * (1/8) := mul_le_mul_of_nonneg_left hh (abs_nonneg _)
      _ = _ := by ring
  have he := q1b_arc_greedy_contact hl hl₁ hy hz ht hx s hs
  change Qp (q1bRescaledArc ys a l) s≤Qp (q1bRescaledArc ys a l) t+|c|+|d|/8
  dsimp only [w] at hd
  change Qp (q1bRescaledArc ys a l) s+c*s+d*(s^2-s)/2≤
    Qp (q1bRescaledArc ys a l) t+c*t+d*(t^2-t)/2 at he
  nlinarith only [he,hc,hd]

/-- Form a circle partition from successive cuts and use normalized lists on
each arc. The proof allows choosing different lifts of the same sites for
different cuts, through the hypotheses equating the periods of the potentials
and discrepancies. -/
theorem q1b_partition_energy_le (xs : List ℝ) (cuts : ℕ → ℝ) (m : ℕ)
    (ys zs : ℕ → List ℝ) (O : ℝ) (hO : ∀ u v, Qp xs u-Qp xs v≤O)
    (hspan : cuts m=cuts 0+1)
    (hlen : ∀ i<m, 0<cuts (i+1)-cuts i ∧ cuts (i+1)-cuts i≤1)
    (hy : ∀ i<m, ∀ y∈ys i, cuts i≤y ∧ y<cuts (i+1))
    (hz : ∀ i<m, ∀ y∈zs i, cuts (i+1)≤y ∧ y<cuts i+1)
    (hK : ∀ i<m, ∀ t, Kp (ys i++zs i) t=Kp xs t)
    (hQ : ∀ i<m, ∀ t, Qp (ys i++zs i) t=Qp xs t) :
    energy xs ≤ ∑ i ∈ Finset.range m,
      ((cuts (i+1)-cuts i)*energy (q1bRescaledArc (ys i) (cuts i) (cuts (i+1)-cuts i))+
        26*O^2/(cuts (i+1)-cuts i)) := by
  have hi := intervalIntegral.sum_integral_adjacent_intervals
    (fun k (_ : k<m) => Kp_sq_ii xs (cuts k) (cuts (k+1)))
  rw [hspan] at hi
  have hp : Function.Periodic (fun t => Kp xs t^2) 1 := by
    intro t
    simp only [Kp_eq_saw]
    have he (x : ℝ) : saw (t+1-x)=saw (t-x) := by
      rw [show t+1-x=t-x+((1:ℤ):ℝ) by norm_num; ring,saw_add_int]
    simp only [he]
  have hshift : (∫ t in cuts 0..cuts 0+1, Kp xs t^2) =
      ∫ t in (0:ℝ)..1, Kp xs t^2 := by
    simpa only [add_comm (cuts 0) 1,zero_add] using hp.intervalIntegral_add_eq (cuts 0) 0
  rw [hshift] at hi
  rw [b2_energy_eq,←hi,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hlt := Finset.mem_range.mp hi
  have he : cuts i+(cuts (i+1)-cuts i)=cuts (i+1) := by ring
  have h := q1b_arc_energy_le_rescaled (hlen i hlt).1 (hlen i hlt).2
    (ys:=ys i) (zs:=zs i) (a:=cuts i) (by simpa only [he] using hy i hlt)
    (by simpa only [he] using hz i hlt) (by simp only [hQ i hlt]; exact hO)
  simpa only [he,hK i hlt] using h

private noncomputable def arcRepresentatives (xs : List ℝ) (a : ℝ) : List ℝ :=
  xs.map fun y => a+Int.fract (y-a)

private lemma mem_arcRepresentatives {xs : List ℝ} {a y : ℝ}
    (hy : y∈arcRepresentatives xs a) : a≤y ∧ y<a+1 := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
  exact ⟨by linarith only [Int.fract_nonneg (z-a)],by linarith only [Int.fract_lt_one (z-a)]⟩

private lemma reps_Kp_eq (xs : List ℝ) (a t : ℝ) : Kp (arcRepresentatives xs a) t=Kp xs t := by
  unfold arcRepresentatives
  simp only [Kp_eq_saw,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro y _
  rw [show t-(a+Int.fract (y-a))=t-y+(⌊y-a⌋:ℝ) by linarith only [Int.fract_add_floor (y-a)],
    saw_add_int]

private lemma reps_Qp_eq (xs : List ℝ) (a t : ℝ) : Qp (arcRepresentatives xs a) t=Qp xs t := by
  unfold arcRepresentatives
  simp only [Qp,pot,List.map_map,Function.comp_def]
  congr 3
  apply List.map_congr_left
  intro y _
  rw [show t-(a+Int.fract (y-a))=t-y+(⌊y-a⌋:ℝ) by linarith only [Int.fract_add_floor (y-a)],
    B2_kernel.int_shift]

/-- Rescale exactly the points in a lifted half-open arc of the original circle. -/
noncomputable def q1bLocalArcList (xs : List ℝ) (a l : ℝ) : List ℝ :=
  q1bRescaledArc ((arcRepresentatives xs a).filter fun y => decide (y<a+l)) a l

/-- The comparison for a fixed circle partition, with no balance assumption
or hypothesis on a choice of representatives. -/
theorem q1b_greedy_partition_bound {init xs : List ℝ} (hx : GreedyFrom B2 init xs)
    (cuts : ℕ → ℝ) (m : ℕ) (hspan : cuts m=cuts 0+1)
    (hlen : ∀ i<m, 0<cuts (i+1)-cuts i ∧ cuts (i+1)-cuts i≤1) :
    energy xs ≤ ∑ i ∈ Finset.range m,
      ((cuts (i+1)-cuts i)*energy (q1bLocalArcList xs (cuts i) (cuts (i+1)-cuts i))+
        26*((1+(init.length:ℝ)/2)/2)^2/(cuts (i+1)-cuts i)) := by
  let p (i : ℕ) (y : ℝ) := decide (y<cuts (i+1))
  let ys (i : ℕ) := (arcRepresentatives xs (cuts i)).filter (p i)
  let zs (i : ℕ) := (arcRepresentatives xs (cuts i)).filter fun y => !(p i y)
  have hp (i : ℕ) : (ys i++zs i).Perm (arcRepresentatives xs (cuts i)) :=
    List.filter_append_perm _ _
  have hy (i : ℕ) (_ : i<m) (y : ℝ) (hy : y∈ys i) : cuts i≤y ∧ y<cuts (i+1) :=
    ⟨(mem_arcRepresentatives (List.mem_filter.mp hy).1).1,of_decide_eq_true (List.mem_filter.mp hy).2⟩
  have hz (i : ℕ) (_ : i<m) (y : ℝ) (hz : y∈zs i) : cuts (i+1)≤y ∧ y<cuts i+1 := by
    obtain ⟨hmem,hout⟩ := List.mem_filter.mp hz
    refine ⟨?_,(mem_arcRepresentatives hmem).2⟩
    by_contra! h
    simp [p,h] at hout
  have hK (i : ℕ) (_ : i<m) (t : ℝ) : Kp (ys i++zs i) t=Kp xs t := by
    rw [←reps_Kp_eq xs (cuts i) t]
    exact ((hp i).map _).sum_eq
  have hQ (i : ℕ) (_ : i<m) (t : ℝ) : Qp (ys i++zs i) t=Qp xs t := by
    rw [←reps_Qp_eq xs (cuts i) t]
    unfold Qp pot
    rw [((hp i).map fun y => B2 (t-y)).sum_eq]
  have he (i : ℕ) : cuts i+(cuts (i+1)-cuts i)=cuts (i+1) := by ring
  simpa only [q1bLocalArcList,he,ys,p] using
    (q1b_partition_energy_le xs cuts m ys zs _ (fun u v => Qp_osc hx v u) hspan hlen hy hz hK hQ)

#print axioms q1b_arc_Kp_centered
#print axioms q1b_arc_Q_quadratic
#print axioms q1b_arc_energy_identity
#print axioms q1b_arc_energy_le_rescaled
#print axioms q1b_arc_greedy_contact
#print axioms q1b_arc_unperturbed_contact_error
#print axioms q1b_partition_energy_le
#print axioms q1b_greedy_partition_bound

end GreedyDiscrepancy.Circle
