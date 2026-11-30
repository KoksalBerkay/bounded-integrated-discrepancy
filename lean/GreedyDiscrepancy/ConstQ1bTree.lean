import GreedyDiscrepancy.ConstQ1bArc
import GreedyDiscrepancy.ConstQ1bGapGeometry

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open MeasureTheory Set

/-- Energy of the affine projection on an interval, in terms of its length,
mean, and coefficient of the centered unit coordinate. -/
noncomputable def q1bAffineEnergy (g c r : ℝ) : ℝ :=
  2*g*(c^2+r^2/12)

/-- The increase in projected energy on splitting an interval. The two
arguments carrying detail are invariant under adding an affine function. -/
noncomputable def q1bAffineDetail (g p q a b r s : ℝ) : ℝ :=
  g*p*q*(2/3*(q*r-p*s-3/4*(p-q)*(2*(b-a)-r-s))^2+(2*(b-a)-r-s)^2/8)

/-- Exact change in affine projection energy, with fully general proportions. -/
theorem q1b_affine_energy_split (g p q a b r s : ℝ) (h : p+q=1) :
    q1bAffineEnergy (g*p) a r+q1bAffineEnergy (g*q) b s-
      q1bAffineEnergy g (p*a+q*b) (p^2*r+q^2*s+6*p*q*(b-a)) =
      q1bAffineDetail g p q a b r s := by
  have he : q=1-p := by linarith only [h]
  subst q
  unfold q1bAffineEnergy q1bAffineDetail
  ring

theorem q1b_affine_detail_nonneg {g p q : ℝ} (hg : 0≤g) (hp : 0≤p) (hq : 0≤q)
    (a b r s : ℝ) : 0≤q1bAffineDetail g p q a b r s := by
  unfold q1bAffineDetail
  positivity

/-- For equal halves the two squared modes take this particularly simple form. -/
theorem q1b_affine_detail_halves (g a b r s : ℝ) :
    q1bAffineDetail g (1/2) (1/2) a b r s =
      g*((r-s)^2/24+(2*(b-a)-r-s)^2/32) := by
  unfold q1bAffineDetail
  ring

/-- The split is invisible to the detail precisely when the affine fits
on the two children are restrictions of a single affine function. -/
theorem q1b_affine_detail_eq_zero {g p q : ℝ} (hg : 0<g) (hp : 0<p) (hq : 0<q)
    (a b r s : ℝ) :
    q1bAffineDetail g p q a b r s=0 ↔ q*r=p*s ∧ 2*(b-a)=r+s := by
  have hprod : 0<g*p*q := by positivity
  rw [q1bAffineDetail,mul_eq_zero,or_iff_right hprod.ne']
  constructor
  · intro h
    have hκ : (2*(b-a)-r-s)^2≤0 := by nlinarith only [h,sq_nonneg (q*r-p*s-3/4*(p-q)*(2*(b-a)-r-s))]
    have hκ' : 2*(b-a)-r-s=0 := by
      by_contra hn
      exact (not_le_of_gt (sq_pos_of_ne_zero hn)) hκ
    rw [hκ',mul_zero,sub_zero,zero_pow (by decide : (2:ℕ)≠0),zero_div,add_zero] at h
    have hτ : q*r-p*s=0 := by
      by_contra hn
      linarith only [h,sq_pos_of_ne_zero hn]
    exact ⟨by linarith only [hτ],by linarith only [hκ']⟩
  · rintro ⟨hτ,hκ⟩
    have hκ' : 2*(b-a)-r-s=0 := by linarith only [hκ]
    simp [hτ,hκ']

/-- Changing the external field by an affine discrepancy leaves both detail
modes, and hence the split charge, invariant. -/
theorem q1b_affine_detail_field_invariant {p q : ℝ} (hpq : p+q=1)
    (g a b r s C D : ℝ) :
    q1bAffineDetail g p q (a+C+p*D/2) (b+C+(1+p)*D/2) (r+p*D) (s+q*D) =
      q1bAffineDetail g p q a b r s := by
  have he : q=1-p := by linarith only [hpq]
  subst q
  unfold q1bAffineDetail
  ring

/-- The mean slope on an interval and the slope of its affine projection
in the unit interval coordinate. -/
noncomputable def q1bTreeMean (xs : List ℝ) (a b : ℝ) : ℝ :=
  (Qp xs b-Qp xs a)/(b-a)

noncomputable def q1bTreeTilt (xs : List ℝ) (a b : ℝ) : ℝ :=
  12*q1bArcPotentialMoment xs a (b-a)/(b-a)

noncomputable def q1bTreeFit (xs : List ℝ) (a b : ℝ) : ℝ :=
  q1bAffineEnergy (b-a) (q1bTreeMean xs a b) (q1bTreeTilt xs a b)

/-- The arc correction is a difference of fitted energies. Subtracting the
global fit removes the count mismatch from the residual itself. -/
theorem q1b_arc_residual_periodization {ys zs : List ℝ} {a g : ℝ} (hg : 0<g) (hg₁ : g≤1)
    (hy : ∀ y∈ys, a≤y ∧ y<a+g) (hz : ∀ y∈zs, a+g≤y ∧ y<a+1) :
    let xs := ys++zs
    let d := (ys.length:ℝ)-xs.length*g
    2*(∫ t in a..a+g, Kp xs t^2)-q1bTreeFit xs a (a+g) =
      g*energy (q1bRescaledArc ys a g)-g*(d-q1bTreeTilt xs a (a+g))^2/6 := by
  have h := q1b_arc_energy_identity hg hg₁ hy hz
  dsimp only at h ⊢
  unfold q1bTreeFit q1bTreeMean q1bTreeTilt q1bAffineEnergy
  simp only [add_sub_cancel_left] at ⊢
  calc
    _ = (2*(∫ t in a..a+g, Kp (ys++zs) t^2)-g*energy (q1bRescaledArc ys a g))+
        g*energy (q1bRescaledArc ys a g)-
        2*g*(((Qp (ys++zs) (a+g)-Qp (ys++zs) a)/g)^2+
          (12*q1bArcPotentialMoment (ys++zs) a g/g)^2/12) := by ring
    _ = _ := by rw [h]; field_simp; ring

private lemma treeMoment_integral (xs : List ℝ) {a b : ℝ} (hab : a<b) :
    q1bArcPotentialMoment xs a (b-a) =
      (Qp xs a+Qp xs b)/2-(∫ x in a..b, Qp xs x)/(b-a) := by
  unfold q1bArcPotentialMoment
  have h := intervalIntegral.integral_comp_add_mul (f:=Qp xs) (a:=0) (b:=1)
    (sub_ne_zero.mpr hab.ne.symm) a
  simp only [mul_zero,mul_one,add_zero,smul_eq_mul] at h
  rw [show a+(b-a)=b by ring] at h ⊢
  rw [h]
  ring

private lemma tree_Q_integrable (xs : List ℝ) (a b : ℝ) :
    IntervalIntegrable (Qp xs) volume a b :=
  ((pot_continuous B2_continuous xs).neg.div_const _).intervalIntegrable _ _

/-- The root fit is bounded uniformly in time by potential oscillation. -/
theorem q1b_root_fit_le {xs : List ℝ} {O : ℝ} (hO : ∀ u v, Qp xs u-Qp xs v≤O) (a : ℝ) :
    q1bTreeFit xs a (a+1)≤24*O^2 := by
  have hper : Qp xs (a+1)=Qp xs a := by simpa using Qp_int_shift xs a 1
  let M := q1bArcPotentialMoment xs a 1
  have hM : |M|≤O := by
    unfold M q1bArcPotentialMoment
    rw [hper,show (Qp xs a+Qp xs a)/2=Qp xs a by ring]
    have hi : IntervalIntegrable (fun t : ℝ => Qp xs (a+1*t)) volume 0 1 :=
      (((pot_continuous B2_continuous xs).neg.div_const _).comp
        (by fun_prop : Continuous fun t : ℝ => a+1*t)).intervalIntegrable _ _
    have hlo := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hi
      (fun t _ => (show Qp xs a-O≤Qp xs (a+1*t) by linarith only [hO a (a+1*t)]))
    have hhi := intervalIntegral.integral_mono_on zero_le_one hi intervalIntegrable_const
      (fun t _ => (show Qp xs (a+1*t)≤Qp xs a+O by linarith only [hO (a+1*t) a]))
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul] at hlo hhi
    simp only [one_mul]
    exact abs_le.mpr ⟨by linarith only [hhi],by linarith only [hlo]⟩
  have hsq : M^2≤O^2 := by
    rw [←sq_abs M]
    exact pow_le_pow_left₀ (abs_nonneg _) hM 2
  unfold q1bTreeFit q1bTreeMean q1bTreeTilt q1bAffineEnergy
  simp only [add_sub_cancel_left,hper,sub_self,zero_pow (by decide : (2:ℕ)≠0),
    zero_add,div_one,mul_one]
  change 2*((12*M)^2/12)≤24*O^2
  nlinarith only [hsq]

/-- Exact refinement laws for the two coordinates, for an arbitrary cut. -/
theorem q1b_tree_coordinates (xs : List ℝ) {a x b : ℝ} (hax : a<x) (hxb : x<b) :
    let p := (x-a)/(b-a)
    let q := (b-x)/(b-a)
    q1bTreeMean xs a b=p*q1bTreeMean xs a x+q*q1bTreeMean xs x b ∧
    q1bTreeTilt xs a b=p^2*q1bTreeTilt xs a x+q^2*q1bTreeTilt xs x b+
      6*p*q*(q1bTreeMean xs x b-q1bTreeMean xs a x) := by
  have hab := hax.trans hxb
  have he := intervalIntegral.integral_add_adjacent_intervals
    (tree_Q_integrable xs a x) (tree_Q_integrable xs x b)
  dsimp only
  constructor
  · unfold q1bTreeMean
    field_simp [sub_ne_zero.mpr hax.ne.symm,sub_ne_zero.mpr hxb.ne.symm,
      sub_ne_zero.mpr hab.ne.symm]
    ring
  · unfold q1bTreeTilt q1bTreeMean
    rw [treeMoment_integral xs hab,treeMoment_integral xs hax,treeMoment_integral xs hxb,←he]
    field_simp [sub_ne_zero.mpr hax.ne.symm,sub_ne_zero.mpr hxb.ne.symm,
      sub_ne_zero.mpr hab.ne.symm]
    ring

noncomputable def q1bTreeCharge (xs : List ℝ) (a x b : ℝ) : ℝ :=
  q1bAffineDetail (b-a) ((x-a)/(b-a)) ((b-x)/(b-a))
    (q1bTreeMean xs a x) (q1bTreeMean xs x b) (q1bTreeTilt xs a x) (q1bTreeTilt xs x b)

/-- Refining an interval gives an exact nonnegative increase in fitted energy. -/
theorem q1b_tree_fit_split (xs : List ℝ) {a x b : ℝ} (ha : a<x) (hb : x<b) :
    q1bTreeFit xs a x+q1bTreeFit xs x b=q1bTreeFit xs a b+q1bTreeCharge xs a x b := by
  let g := b-a
  let p := (x-a)/g
  let q := (b-x)/g
  have hg : 0<g := sub_pos.mpr (ha.trans hb)
  have hpq : p+q=1 := by dsimp [p,q]; field_simp [hg.ne']; dsimp [g]; ring
  have hg₁ : g*p=x-a := by dsimp only [p]; field_simp [hg.ne']
  have hg₂ : g*q=b-x := by dsimp only [q]; field_simp [hg.ne']
  obtain ⟨hm,ht⟩ := q1b_tree_coordinates xs ha hb
  change q1bTreeMean xs a b=p*q1bTreeMean xs a x+q*q1bTreeMean xs x b at hm
  change q1bTreeTilt xs a b=p^2*q1bTreeTilt xs a x+q^2*q1bTreeTilt xs x b+
    6*p*q*(q1bTreeMean xs x b-q1bTreeMean xs a x) at ht
  change q1bAffineEnergy (x-a) _ _+q1bAffineEnergy (b-x) _ _ =
    q1bAffineEnergy g (q1bTreeMean xs a b) (q1bTreeTilt xs a b)+q1bTreeCharge xs a x b
  rw [←hg₁,←hg₂,hm,ht]
  have h := q1b_affine_energy_split g p q (q1bTreeMean xs a x) (q1bTreeMean xs x b)
    (q1bTreeTilt xs a x) (q1bTreeTilt xs x b) hpq
  change _ = _ + q1bAffineDetail g p q (q1bTreeMean xs a x) (q1bTreeMean xs x b)
    (q1bTreeTilt xs a x) (q1bTreeTilt xs x b)
  linarith only [h]

theorem q1b_tree_charge_nonneg (xs : List ℝ) {a x b : ℝ} (ha : a<x) (hb : x<b) :
    0≤q1bTreeCharge xs a x b := by
  unfold q1bTreeCharge
  have hab := ha.trans hb
  exact q1b_affine_detail_nonneg (sub_nonneg.mpr hab.le)
    (div_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hab.le))
    (div_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hab.le)) _ _ _ _


private lemma mean_quadratic (A B C : ℝ) :
    (∫ t in (0:ℝ)..1, (1-t)*A+t*B+C*t*(1-t)) = (A+B)/2+C/6 := by
  let F : ℝ → ℝ := fun t => A*t+(B-A+C)*t^2/2-C*t^3/3
  have hd (t : ℝ) : HasDerivAt F ((1-t)*A+t*B+C*t*(1-t)) t := by
    refine ((((hasDerivAt_id t).const_mul A).add
      (((hasDerivAt_pow 2 t).const_mul (B-A+C)).div_const 2)).sub
      (((hasDerivAt_pow 3 t).const_mul C).div_const 3)).congr_deriv ?_
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous fun t : ℝ => (1-t)*A+t*B+C*t*(1-t)).intervalIntegrable 0 1)]
  dsimp only [F]
  ring

/-- On a final gap the affine fit captures all of the discrepancy energy. -/
theorem q1b_tree_fit_at_gap (xs : List ℝ) {a b : ℝ} (hab : a<b)
    (he : ∀ y∈xs, ¬ InGap a b y) :
    q1bTreeFit xs a b=2*∫ t in a..b, Kp xs t^2 := by
  let g := b-a
  have hg : 0<g := sub_pos.mpr hab
  have hb : a+g=b := by dsimp [g]; ring
  have hgap : ∀ y∈xs, ¬ InGap a (a+g) y := by simpa only [hb] using he
  have hQ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      Qp xs (a+g*t)=(1-t)*Qp xs a+t*Qp xs b+(xs.length:ℝ)*g^2/2*t*(1-t) := by
    have ht' : g*t∈Icc (0:ℝ) g :=
      ⟨mul_nonneg hg.le ht.1,mul_le_of_le_one_right hg.le ht.2⟩
    have hh := q1b_gap_potential_parabola hg hgap ht'
    rw [hb,mul_div_cancel_left₀ _ hg.ne'] at hh
    unfold Qp
    linear_combination -hh/2
  have hi : (∫ t in (0:ℝ)..1, Qp xs (a+g*t)) =
      ((Qp xs a+Qp xs b)/2)+(xs.length:ℝ)*g^2/12 := by
    rw [intervalIntegral.integral_congr (fun t ht => hQ t (by
      simpa only [uIcc_of_le zero_le_one] using ht)),mean_quadratic]
    ring
  have htilt : q1bTreeTilt xs a b=-(xs.length:ℝ)*g := by
    change 12*q1bArcPotentialMoment xs a g/g=_
    unfold q1bArcPotentialMoment
    rw [hb,hi]
    field_simp [hg.ne']
    ring
  have hfit := q1b_gap_energy_formula hg hgap
  rw [hb] at hfit
  rw [hfit]
  unfold q1bTreeFit
  rw [htilt]
  unfold q1bTreeMean q1bAffineEnergy
  change 2*g*(((Qp xs b-Qp xs a)/g)^2+ (-(xs.length:ℝ)*g)^2/12)=_
  ring

/-- An ordered binary subdivision of a nonempty interval. -/
inductive Q1bGapTree : ℝ → ℝ → Type
  | leaf {a b} : a<b → Q1bGapTree a b
  | fork {a x b} : Q1bGapTree a x → Q1bGapTree x b → Q1bGapTree a b

namespace Q1bGapTree

theorem ordered {a b : ℝ} (T : Q1bGapTree a b) : a<b := by
  induction T with
  | leaf h => exact h
  | fork _ _ h₁ h₂ => exact h₁.trans h₂

def AreGaps (xs : List ℝ) {a b : ℝ} : Q1bGapTree a b → Prop
  | .leaf _ => ∀ y∈xs, ¬ InGap a b y
  | .fork L R => L.AreGaps xs ∧ R.AreGaps xs

noncomputable def sumLeaves (f : ℝ → ℝ → ℝ) {a b : ℝ} : Q1bGapTree a b → ℝ
  | .leaf _ => f a b
  | .fork L R => L.sumLeaves f+R.sumLeaves f

noncomputable def sumSplits (f : ℝ → ℝ → ℝ → ℝ) {a b : ℝ} : Q1bGapTree a b → ℝ
  | .leaf _ => 0
  | @fork _ x _ L R => f a x b+L.sumSplits f+R.sumSplits f

def AllSplits (f : ℝ → ℝ → ℝ → Prop) {a b : ℝ} : Q1bGapTree a b → Prop
  | .leaf _ => True
  | @fork _ x _ L R => f a x b ∧ L.AllSplits f ∧ R.AllSplits f

theorem telescope (f : ℝ → ℝ → ℝ) {a b : ℝ} (T : Q1bGapTree a b) :
    T.sumSplits (fun a x b => f a x+f x b-f a b)=T.sumLeaves f-f a b := by
  induction T with
  | leaf _ => simp [sumSplits,sumLeaves]
  | fork _ _ hL hR => simp only [sumSplits,sumLeaves,hL,hR]; ring

/-- The energy is exactly the root's affine fit plus the sum of nonnegative
refinement charges on the actual gap tree. -/
theorem energy_eq_fit_add_details (xs : List ℝ) {a b : ℝ} (T : Q1bGapTree a b) (h : T.AreGaps xs) :
    2*(∫ t in a..b, Kp xs t^2) = q1bTreeFit xs a b+T.sumSplits (q1bTreeCharge xs) := by
  induction T with
  | leaf hab =>
    simpa only [sumSplits,add_zero] using (q1b_tree_fit_at_gap xs hab h).symm
  | @fork a x b L R hL hR =>
    have h' : L.AreGaps xs ∧ R.AreGaps xs := h
    have he := intervalIntegral.integral_add_adjacent_intervals
      (Kp_sq_ii xs a x) (Kp_sq_ii xs x b)
    have hm := q1b_tree_fit_split xs L.ordered R.ordered
    rw [←he,sumSplits]
    linarith only [hL h'.1,hR h'.2,hm]

theorem flat_period_energy (xs : List ℝ) (a : ℝ) (T : Q1bGapTree a (a+1)) (h : T.AreGaps xs) :
    energy xs=q1bTreeFit xs a (a+1)+T.sumSplits (q1bTreeCharge xs) := by
  rw [←energy_eq_fit_add_details xs T h,b2_energy_eq]
  congr 1
  have hp : Function.Periodic (fun t => Kp xs t^2) 1 := by
    intro t
    have he (y : ℝ) : saw (t+1-y)=saw (t-y) := by
      rw [show t+1-y=t-y+((1:ℤ):ℝ) by norm_num; ring,saw_add_int]
    simp only [Kp_eq_saw,he]
  simpa only [zero_add] using hp.intervalIntegral_add_eq 0 a

/-- A finite flow inequality on the tree. A local upper bound can include a
bounded credit at the parent minus its expected value at the children. -/
theorem comparison {a b : ℝ} (T : Q1bGapTree a b) (cost : ℝ → ℝ → ℝ → ℝ)
    (h V : ℝ → ℝ → ℝ) (C : ℝ)
    (hle : T.AllSplits fun a x b =>
      cost a x b≤C*(h a x+h x b-h a b)+V a b-V a x-V x b) :
    T.sumSplits cost ≤ C*(T.sumLeaves h-h a b)+V a b-T.sumLeaves V := by
  induction T with
  | leaf _ => simp [sumSplits,sumLeaves]
  | @fork a x b L R hL hR =>
    obtain ⟨hm,hleL,hleR⟩ := hle
    simp only [sumSplits,sumLeaves]
    linarith only [hL hleL,hR hleR,hm]

/-- The maximal excess among rooted prunings, including the empty pruning.
This is the smallest nonnegative value that can absorb the recursive cost. -/
noncomputable def pruningExcess (cost : ℝ → ℝ → ℝ → ℝ) {a b : ℝ} : Q1bGapTree a b → ℝ
  | .leaf _ => 0
  | @fork _ x _ L R => max 0 (cost a x b+L.pruningExcess cost+R.pruningExcess cost)

theorem pruningExcess_nonneg (cost : ℝ → ℝ → ℝ → ℝ) {a b : ℝ} (T : Q1bGapTree a b) :
    0≤T.pruningExcess cost := by
  cases T with
  | leaf _ => rfl
  | fork _ _ => exact le_max_left _ _

theorem pruningExcess_pays (cost : ℝ → ℝ → ℝ → ℝ) {a x b : ℝ}
    (L : Q1bGapTree a x) (R : Q1bGapTree x b) :
    cost a x b≤(Q1bGapTree.fork L R).pruningExcess cost-
      L.pruningExcess cost-R.pruningExcess cost := by
  have h := le_max_right 0 (cost a x b+L.pruningExcess cost+R.pruningExcess cost)
  rw [pruningExcess]
  linarith only [h]

theorem pruningExcess_minimal {a b : ℝ} (T : Q1bGapTree a b) (cost : ℝ → ℝ → ℝ → ℝ)
    (V : ℝ → ℝ → ℝ) (hV : ∀ u v, u<v → 0≤V u v)
    (hle : T.AllSplits fun u x v => cost u x v≤V u v-V u x-V x v) :
    T.pruningExcess cost≤V a b := by
  induction T with
  | leaf h => exact hV _ _ h
  | @fork u x v L R hL hR =>
    obtain ⟨hm,hl,hr⟩ := hle
    rw [pruningExcess,max_le_iff]
    exact ⟨hV _ _ (L.ordered.trans R.ordered),by linarith only [hm,hL hl,hR hr]⟩

theorem total_le_pruningExcess (cost : ℝ → ℝ → ℝ → ℝ) {a b : ℝ} (T : Q1bGapTree a b) :
    T.sumSplits cost≤T.pruningExcess cost := by
  induction T with
  | leaf _ => rfl
  | @fork _ x _ L R hL hR =>
    simp only [sumSplits,pruningExcess]
    exact (add_le_add (add_le_add_right hL _) hR).trans (le_max_right _ _)

private theorem sumSplits_sub_mul {a b : ℝ} (T : Q1bGapTree a b)
    (f g : ℝ → ℝ → ℝ → ℝ) (C : ℝ) :
    T.sumSplits (fun u x v => f u x v-C*g u x v)=T.sumSplits f-C*T.sumSplits g := by
  induction T with
  | leaf _ => simp [sumSplits]
  | fork _ _ hL hR => simp only [sumSplits,hL,hR]; ring

end Q1bGapTree

noncomputable def q1bGapEntropy (a b : ℝ) : ℝ := -(b-a)*Real.logb 2 (b-a)

/-- Length-weighted binary entropy is the exact additive budget of each cut. -/
theorem q1b_entropy_split {a x b : ℝ} (hax : a<x) (hxb : x<b) :
    q1bGapEntropy a x+q1bGapEntropy x b-q1bGapEntropy a b =
    -(x-a)*Real.logb 2 ((x-a)/(b-a))-(b-x)*Real.logb 2 ((b-x)/(b-a)) := by
  have hab := hax.trans hxb
  unfold q1bGapEntropy
  rw [Real.logb_div (sub_ne_zero.mpr hax.ne.symm) (sub_ne_zero.mpr hab.ne.symm),
    Real.logb_div (sub_ne_zero.mpr hxb.ne.symm) (sub_ne_zero.mpr hab.ne.symm)]
  ring

namespace Q1bGapTree

def leafCount {a b : ℝ} : Q1bGapTree a b → ℕ
  | .leaf _ => 1
  | .fork L R => L.leafCount+R.leafCount

private lemma leafCount_pos {a b : ℝ} (T : Q1bGapTree a b) : 0<T.leafCount := by
  induction T with
  | leaf _ => simp [leafCount]
  | fork _ _ hL hR => simp only [leafCount]; omega

theorem sum_leaf_lengths {a b : ℝ} (T : Q1bGapTree a b) :
    T.sumLeaves (fun u v => v-u)=b-a := by
  induction T with
  | leaf _ => rfl
  | fork _ _ hL hR => simp only [sumLeaves,hL,hR]; ring

private lemma sumLeaves_le {a b : ℝ} (T : Q1bGapTree a b) {f g : ℝ → ℝ → ℝ}
    (h : ∀ u v, u<v → f u v≤g u v) : T.sumLeaves f≤T.sumLeaves g := by
  induction T with
  | leaf hv => exact h _ _ hv
  | fork _ _ hL hR => exact add_le_add hL hR

private lemma sum_leaves_affine_length {a b : ℝ} (T : Q1bGapTree a b) (c d : ℝ) :
    T.sumLeaves (fun u v => c*(v-u)+d)=c*(b-a)+d*T.leafCount := by
  induction T with
  | leaf _ => simp [sumLeaves,leafCount]
  | fork _ _ hL hR => simp only [sumLeaves,leafCount,hL,hR,Nat.cast_add]; ring

/-- Entropy of the final gap lengths is bounded by the logarithm of their count. -/
theorem unit_entropy_upper (a : ℝ) (T : Q1bGapTree a (a+1)) :
    T.sumLeaves q1bGapEntropy≤Real.logb 2 (T.leafCount:ℝ) := by
  let N : ℝ := T.leafCount
  have hN : 0<N := by dsimp [N]; exact_mod_cast T.leafCount_pos
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hle (u v : ℝ) (huv : u<v) :
      q1bGapEntropy u v≤(Real.logb 2 N-1/Real.log 2)*(v-u)+1/(N*Real.log 2) := by
    set g : ℝ := v-u with he
    have hg : 0<g := sub_pos.mpr huv
    have hh := Real.log_le_sub_one_of_pos (show 0<(N*g)⁻¹ by positivity)
    rw [Real.log_inv,Real.log_mul hN.ne' hg.ne'] at hh
    have hmul := mul_le_mul_of_nonneg_left hh hg.le
    have hr : g*((N*g)⁻¹-1)=1/N-g := by field_simp [hN.ne',hg.ne']
    rw [hr] at hmul
    unfold q1bGapEntropy
    change -g*Real.logb 2 g≤_
    unfold Real.logb
    apply (mul_le_mul_iff_right₀ hl).mp
    have he' : (Real.log N / Real.log 2-1/Real.log 2)*g*Real.log 2=(Real.log N-1)*g := by
      field_simp [hl.ne']
    have he₁ : (-g*(Real.log g/Real.log 2))*Real.log 2=-g*Real.log g := by
      field_simp [hl.ne']
    have he₂ : (1/(N*Real.log 2))*Real.log 2=1/N := by field_simp [hN.ne',hl.ne']
    nlinarith only [hmul,he',he₁,he₂]
  have h := T.sumLeaves_le hle
  rw [sum_leaves_affine_length,add_sub_cancel_left] at h
  change T.sumLeaves q1bGapEntropy≤Real.logb 2 N
  have hcancel : 1/(N*Real.log 2)*(T.leafCount:ℝ)=1/Real.log 2 := by
    change 1/(N*Real.log 2)*N=1/Real.log 2
    field_simp [hN.ne',hl.ne']
  rw [hcancel,mul_one,sub_add_cancel] at h
  exact h

/-- Finite criterion for an upper logarithmic coefficient based on a local
inequality along the spatial tree. -/
theorem spatial_certificate (xs : List ℝ) (a : ℝ) (T : Q1bGapTree a (a+1))
    (hT : T.AreGaps xs) (C A : ℝ) (hC : 0≤C) (V : ℝ → ℝ → ℝ)
    (hv : ∀ u v, u<v → |V u v|≤A*(v-u))
    (hle : T.AllSplits fun u x v =>
      q1bTreeCharge xs u x v≤C*(q1bGapEntropy u x+q1bGapEntropy x v-q1bGapEntropy u v)+
        V u v-V u x-V x v) :
    energy xs≤C*Real.logb 2 (T.leafCount:ℝ)+q1bTreeFit xs a (a+1)+2*A := by
  have h := T.comparison (q1bTreeCharge xs) q1bGapEntropy V C hle
  have hH := mul_le_mul_of_nonneg_left (T.unit_entropy_upper a) hC
  have hb : q1bGapEntropy a (a+1)=0 := by simp [q1bGapEntropy]
  rw [hb,sub_zero] at h
  have hr : V a (a+1)≤A := (le_abs_self _).trans (by
    simpa using hv a (a+1) (by linarith))
  have hlow (u v : ℝ) (h : u<v) : -A*(v-u)≤V u v :=
    by linarith only [(abs_le.mp (hv u v h)).1]
  have hsum := T.sumLeaves_le hlow
  have he : T.sumLeaves (fun u v => -A*(v-u))=-A := by
    have hh := T.sum_leaves_affine_length (-A) 0
    simpa using hh
  rw [he] at hsum
  rw [T.flat_period_energy xs a hT]
  linarith only [h,hH,hr,hsum]

/-- An upper coefficient is implied even by a bound on pruning excess at
the root alone. -/
theorem energy_le_pruningExcess (xs : List ℝ) (a : ℝ) (T : Q1bGapTree a (a+1))
    (hT : T.AreGaps xs) (C : ℝ) (hC : 0≤C) :
    let cost := fun u x v => q1bTreeCharge xs u x v-
      C*(q1bGapEntropy u x+q1bGapEntropy x v-q1bGapEntropy u v)
    energy xs≤C*Real.logb 2 (T.leafCount:ℝ)+q1bTreeFit xs a (a+1)+T.pruningExcess cost := by
  dsimp only
  have h := T.total_le_pruningExcess (fun u x v => q1bTreeCharge xs u x v-
    C*(q1bGapEntropy u x+q1bGapEntropy x v-q1bGapEntropy u v))
  rw [sumSplits_sub_mul,T.telescope] at h
  have hb : q1bGapEntropy a (a+1)=0 := by simp [q1bGapEntropy]
  rw [hb,sub_zero] at h
  rw [T.flat_period_energy xs a hT]
  linarith only [h,mul_le_mul_of_nonneg_left (T.unit_entropy_upper a) hC]

end Q1bGapTree

#print axioms q1b_affine_energy_split
#print axioms q1b_affine_detail_field_invariant
#print axioms q1b_arc_residual_periodization
#print axioms q1b_tree_fit_split
#print axioms q1b_tree_fit_at_gap
#print axioms q1b_root_fit_le
#print axioms Q1bGapTree.flat_period_energy
#print axioms Q1bGapTree.comparison
#print axioms Q1bGapTree.pruningExcess_minimal
#print axioms q1b_entropy_split
#print axioms Q1bGapTree.unit_entropy_upper
#print axioms Q1bGapTree.spatial_certificate
#print axioms Q1bGapTree.energy_le_pruningExcess

end GreedyDiscrepancy.Circle
