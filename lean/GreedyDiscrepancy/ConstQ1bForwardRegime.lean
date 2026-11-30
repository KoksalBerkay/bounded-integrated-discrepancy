import GreedyDiscrepancy.CircleEnergy
import GreedyDiscrepancy.ConstQ1bFNodalFlow
import GreedyDiscrepancy.ConstQ1bForwardMesh

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Finset MeasureTheory

/-- The nonconstant part of a displacement of one sawtooth is a floor jump. -/
theorem q1b_forward_saw_displacement (x d : ℝ) :
    saw (x-d) - saw x = d + (⌊x-d⌋ : ℝ) - (⌊x⌋ : ℝ) := by
  simp only [saw, Int.fract]
  ring


/-- Removing the mean from the signed displacement strips can only lower
their squared integral on the circle. Written for any probability measure. -/
theorem q1b_forward_centered_variance {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure μ]
    (J : α → ℝ) (hJ : MeasureTheory.Integrable J μ)
    (hJ2 : MeasureTheory.Integrable (fun x => J x ^ 2) μ) :
    (∫ x, (J x - ∫ y, J y ∂μ)^2 ∂μ) =
      (∫ x, J x ^ 2 ∂μ) - (∫ x, J x ∂μ)^2 := by
  let c := ∫ x, J x ∂μ
  change (∫ x, (J x - c)^2 ∂μ) = (∫ x, J x ^ 2 ∂μ) - c^2
  have he : (fun x => (J x-c)^2) = fun x => J x^2- (2*c)*J x + c^2 := by
    funext x
    ring
  have hg : MeasureTheory.Integrable (fun x => (2*c)*J x) μ := hJ.const_mul (2*c)
  have hsub : MeasureTheory.Integrable (fun x => J x ^ 2-(2*c)*J x) μ := hJ2.sub' hg
  rw [he, MeasureTheory.integral_add hsub (MeasureTheory.integrable_const _),
    MeasureTheory.integral_sub hJ2 hg, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const]
  simp only [MeasureTheory.Measure.real, MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul]
  change (∫ x, J x ^ 2 ∂μ) - (2*c)*c+c^2 = _
  ring

/-- A centered box of length (2h) sees only grid strips starting within one
displacement of it. This is the finite length bound once these strips are counted. -/
theorem q1b_forward_displacement_budget {ι : Type*} (s : Finset ι) (len : ι → ℝ)
    {H h δ : ℝ} (hH : 0 < H) (hh : 0 < h) (hδ : 0 ≤ δ) (hscale : 1 ≤ H*h)
    (hsize : ∀ i ∈ s, len i ≤ δ/H) (hcount : (s.card : ℝ) ≤ 2*H*h+3) :
    (∑ i ∈ s, len i)/h ≤ 5*δ := by
  have hsum : (∑ i ∈ s, len i) ≤ (s.card : ℝ)*(δ/H) := by
    simpa only [sum_const, nsmul_eq_mul] using (sum_le_sum hsize)
  have hmul := mul_le_mul_of_nonneg_right hcount (div_nonneg hδ hH.le)
  have hmain : (2*H*h+3)*(δ/H) ≤ 5*δ*h := by
    rw [← mul_div_assoc, div_le_iff₀ hH]
    have he := mul_le_mul_of_nonneg_right hscale (show 0 ≤ 3*δ by positivity)
    nlinarith only [he]
  exact (div_le_iff₀ hh).2 (hsum.trans (hmul.trans hmain))

/-- Directed contact prices yield an exactly computable upper bound along any
spatial chain between the endpoints. The scalar shift is a free anchor flow. -/
theorem q1b_forward_anchor_chain (N : ℕ) (ω f Cp Cm : ℕ → ℝ) (p : ℝ)
    (hf : f N = f 0) (hω : ∑ j ∈ range N, ω j = 0)
    (hp : ∀ j, f (j+1)-f j ≤ Cp j) (hm : ∀ j, f j-f (j+1) ≤ Cm j) :
    ∑ j ∈ range N, ω j*f j ≤
      ∑ j ∈ range N,
        (max (p - ∑ i ∈ range (j+1), ω i) 0 * Cp j +
         max (-(p - ∑ i ∈ range (j+1), ω i)) 0 * Cm j) := by
  rw [q1b_cyclic_parts N ω f p hf hω]
  exact q1b_adjacent_flow_bound N _ f Cp Cm hp hm

/-- Cost addition through one old row can be applied repeatedly under the
same comparisons, including zero-cost coalescence of anchors. -/
theorem q1b_forward_hop {ι : Type*} (f : ι → ℝ) (C D : ι → ι → ℝ)
    (hC : ∀ i j, f j-f i ≤ C i j) (hD : ∀ i j, f j-f i ≤ D i j)
    (i j k : ι) : f k-f i ≤ min (C i k) (C i j + D j k) := by
  exact le_min (hC i k) (by linarith only [hC i j, hD j k])

/-- On an interval between consecutive old graph nodes, the sum of the two
directed contact losses depends on mass, with the first moments canceled. -/
theorem q1b_forward_old_edge_width (a du dv g mass left right : ℝ)
    (hm : left+right = g*mass) :
    ((a-du)*g^2-2*left)+((a-dv)*g^2-2*right) =
      2*g*(a*g-mass)-(du+dv)*g^2 := by
  linear_combination -2 * hm

/-- Combine the near-branch aggregate with a forward bound on the remaining
one-sided strip, paying the two correction endpoints only once. -/
theorem q1b_forward_single_boundary (Q B ψ : ℕ → ℝ) (u v : ℕ) (eNear eFar C : ℝ)
    (h : ∀ k, Q k = B k + ψ (k+1)-ψ k)
    (hu : |ψ u| ≤ C) (hv : |ψ (u+v)| ≤ C)
    (hNear : ∑ k ∈ range u, B k ≤ (u : ℝ)/9+eNear)
    (hFar : ∑ k ∈ range v, Q (u+k) ≤ (v : ℝ)/9+eFar) :
    ∑ k ∈ range (u+v), B k ≤ ((u+v : ℕ) : ℝ)/9+eNear+eFar+2*C := by
  rw [sum_range_add]
  have ht := q1b_forward_octave_telescoping Q B ψ u v h
  have h0 := (abs_le.mp hu).2
  have h1 := (abs_le.mp hv).1
  push_cast
  linarith only [hNear, hFar, ht, h0, h1]

/-- The phase stability estimate, after applying the triangle inequality for
the two-width (L^2) seminorm. -/
theorem q1b_forward_near_pair (p r w d : ℝ)
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hd : 0 ≤ d)
    (hbin : r ≤ 1/3) (happrox : p ≤ r+10*d+w) :
    p^2 ≤ 1/9 + (2/3)*(10*d+w)+(10*d+w)^2 := by
  have h : p ≤ 1/3+(10*d+w) := by linarith only [hbin,happrox]
  have ha : 0 ≤ 1/3+(10*d+w) := by positivity
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg ha hp)]

/-- Product mass gives an admissible flow, so no transshipment optimiser is
required once the directed costs have been bounded. -/
theorem q1b_forward_product_flow {ι : Type*} [Fintype ι] (f s t : ι → ℝ)
    (C : ι → ι → ℝ) {m : ℝ} (hm : 0 < m)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (hss : ∑ i, s i = m) (hst : ∑ i, t i = m)
    (hC : ∀ i j, f j-f i ≤ C i j) :
    ∑ i, (t i-s i)*f i ≤ ∑ i, ∑ j, (s i*t j/m)*C i j := by
  let p : ι → ι → ℝ := fun i j => s i*t j/m
  have hp : ∀ i j, 0 ≤ p i j := fun i j => div_nonneg (mul_nonneg (hs i) (ht j)) hm.le
  have hin (j : ι) : ∑ i, p i j = t j := by
    simp only [p, ← sum_div, ← sum_mul, hss]
    field_simp
  have hout (i : ι) : ∑ j, p i j = s i := by
    simp only [p, ← sum_div, ← mul_sum, hst]
    field_simp
  simpa only [hin,hout,p] using q1b_nodal_flow_dual f C p hC hp

/-- A finite family of two-intermediate-row paths bounds a price difference.
Taking the minimum over this finite family is a closed-form dual edge. -/
theorem q1b_forward_three_hop {ι : Type*} [Fintype ι] (t : Finset (ι × ι))
    (ht : t.Nonempty) (f : ι → ℝ) (C : ι → ι → ℝ)
    (hC : ∀ i j, f j-f i ≤ C i j) (u v : ι) :
    f v-f u ≤ t.inf' ht (fun ij => C u ij.1+C ij.1 ij.2+C ij.2 v) := by
  refine le_inf' ht _ fun ij _ => ?_
  exact (show f v-f u = (f ij.1-f u)+(f ij.2-f ij.1)+(f v-f ij.2) by ring).le.trans
    (add_le_add (add_le_add (hC u ij.1) (hC ij.1 ij.2)) (hC ij.2 v))

/-- The pivot in an anchored chain minimises cost when the left and right
one-sided derivatives straddle zero. This states the subgradient proof in
finite form, with a choice of the derivative at zero on tied edges. -/
theorem q1b_forward_weighted_pivot {ι : Type*} (S : Finset ι)
    (z cp cm slope : ι → ℝ) (p : ℝ)
    (hlo : ∀ i ∈ S, -cp i ≤ slope i) (hhi : ∀ i ∈ S, slope i ≤ cm i)
    (hpos : ∀ i ∈ S, p < z i → slope i = -cp i)
    (hneg : ∀ i ∈ S, z i < p → slope i = cm i)
    (hzero : ∑ i ∈ S, slope i = 0) (q : ℝ) :
    ∑ i ∈ S, (max (z i-p) 0*cp i+max (p-z i) 0*cm i) ≤
      ∑ i ∈ S, (max (z i-q) 0*cp i+max (q-z i) 0*cm i) := by
  have hx (i : ι) (hi : i ∈ S) :
      (slope i)*(q-z i) ≤ max (z i-q) 0*cp i+max (q-z i) 0*cm i := by
    rcases le_total q (z i) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),zero_mul,
        add_zero]
      have := mul_le_mul_of_nonpos_right (hlo i hi) (sub_nonpos.mpr h)
      linarith only [this]
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),zero_mul,
        zero_add]
      rw [mul_comm (q-z i)]
      exact mul_le_mul_of_nonneg_right (hhi i hi) (sub_nonneg.mpr h)
  have he (i : ι) (hi : i ∈ S) :
      max (z i-p) 0*cp i+max (p-z i) 0*cm i = (slope i)*(p-z i) := by
    rcases lt_trichotomy p (z i) with h | h | h
    · rw [hpos i hi h,max_eq_left (sub_nonneg.mpr h.le),
        max_eq_right (sub_nonpos.mpr h.le),zero_mul,add_zero]
      ring
    · simp [h]
    · rw [hneg i hi h,max_eq_right (sub_nonpos.mpr h.le),
        max_eq_left (sub_nonneg.mpr h.le),zero_mul,zero_add,mul_comm]
  have hu := sum_le_sum (s := S) (fun i hi => hx i hi)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hzero, zero_mul, zero_sub] at hu
  calc
    _ = ∑ i ∈ S, slope i*(p-z i) := sum_congr rfl he
    _ = -(∑ i ∈ S, slope i*z i) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hzero, zero_mul, zero_sub]
    _ ≤ _ := hu

/-- Bound the two end legs separately using the marginals of a transport.
The middle-edge matrix can be minimised independently for each pair. -/
theorem q1b_forward_transport_end_legs {ι : Type*} [Fintype ι]
    (p d mid : ι → ι → ℝ) (s t first last : ι → ℝ)
    (hp : ∀ i j, 0 ≤ p i j)
    (hs : ∀ i, ∑ j, p i j = s i) (ht : ∀ j, ∑ i, p i j = t j)
    (hd : ∀ i j, d i j ≤ first i+mid i j+last j) :
    (∑ i, ∑ j, p i j*d i j) ≤
      (∑ i, s i*first i)+(∑ i, ∑ j, p i j*mid i j)+(∑ j, t j*last j) := by
  calc
    _ ≤ ∑ i, ∑ j, p i j*(first i+mid i j+last j) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hd i j) (hp i j)
    _ = _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hs]
      congr 1
      rw [sum_comm]
      simp only [← sum_mul, ht]

open Filter in
/-- The final normalized implication in the master argument. The covered
interval and endpoint terms are included in the vanishing error. -/
theorem q1b_forward_master_limsup (E pairs excess err : ℕ → ℝ)
    (hE : ∀ a, 0 ≤ E a)
    (hbound : ∀ᶠ a in atTop, E a ≤ pairs a/9+excess a+err a)
    (hpairs : Tendsto pairs atTop (nhds (1/2)))
    (herr : Tendsto err atTop (nhds 0))
    (hgap : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in atTop, excess a ≤ ε) :
    limsup E atTop ≤ 1/18 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := 0) hE)
  have hp := (tendsto_order.1 hpairs).2 (1/2+3*ε) (by linarith)
  have hr := (tendsto_order.1 herr).2 (ε/3) (by positivity)
  filter_upwards [hbound,hp,hr,hgap (ε/3) (by positivity)] with a ha hpa hra hga
  linarith only [ha,hpa,hra,hga]

end GreedyDiscrepancy.Circle

#print axioms GreedyDiscrepancy.Circle.q1b_forward_saw_displacement
#print axioms GreedyDiscrepancy.Circle.q1b_forward_centered_variance
#print axioms GreedyDiscrepancy.Circle.q1b_forward_displacement_budget
#print axioms GreedyDiscrepancy.Circle.q1b_forward_anchor_chain
#print axioms GreedyDiscrepancy.Circle.q1b_forward_hop
#print axioms GreedyDiscrepancy.Circle.q1b_forward_old_edge_width
#print axioms GreedyDiscrepancy.Circle.q1b_forward_single_boundary
#print axioms GreedyDiscrepancy.Circle.q1b_forward_near_pair
#print axioms GreedyDiscrepancy.Circle.q1b_forward_product_flow
#print axioms GreedyDiscrepancy.Circle.q1b_forward_three_hop
#print axioms GreedyDiscrepancy.Circle.q1b_forward_weighted_pivot
#print axioms GreedyDiscrepancy.Circle.q1b_forward_transport_end_legs
#print axioms GreedyDiscrepancy.Circle.q1b_forward_master_limsup
