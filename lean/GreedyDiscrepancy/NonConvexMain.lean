import GreedyDiscrepancy.NonConvexRecord
import Mathlib.Analysis.PSeries

/-!
# Logarithmic energy beyond convexity

Main theorem (`nc_energy_log`): let `f(t) = ∑ₖ 2cₖ cos(2π(k+1)t)` with
`a/(k+1)² ≤ cₖ ≤ b/(k+1)²`, and suppose `f = F + p` where `F` is a convex kernel with finite
endpoint slopes and `p` a trigonometric polynomial. Then every greedy sequence for `f`, from any
initial list, has energy `O(log n)` and potential `O(√log n)`.
-/

namespace GreedyDiscrepancy
namespace Fourier

open Real Circle

variable {c q : ℕ → ℝ}

/-- The energy of mode `k`. -/
noncomputable def term (c : ℕ → ℝ) (k : ℕ) (ys : List ℝ) : ℝ :=
  2 * c k * (CS k ys ^ 2 + SN k ys ^ 2)

lemma CS_cons (k : ℕ) (x : ℝ) (ys : List ℝ) : CS k (x :: ys) = cos (om k * x) + CS k ys := by
  simp [CS]

lemma SN_cons (k : ℕ) (x : ℝ) (ys : List ℝ) : SN k (x :: ys) = sin (om k * x) + SN k ys := by
  simp [SN]

lemma summable_c_of_le {b : ℝ} (hup : ∀ k, c k ≤ b / ((k : ℝ) + 1) ^ 2) (hpos : ∀ k, 0 ≤ c k) :
    Summable fun k => |c k| := by
  have hs : Summable fun k : ℕ => b / ((k : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa [div_eq_mul_inv] using this.mul_left b
  refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) hs
  rw [abs_of_nonneg (hpos k)]; exact hup k

lemma term_nonneg (hpos : ∀ k, 0 ≤ c k) (k : ℕ) (ys : List ℝ) : 0 ≤ term c k ys := by
  unfold term; have := hpos k; positivity

lemma summable_termE (hc : Summable fun k => |c k|) (hpos : ∀ k, 0 ≤ c k) (ys : List ℝ) :
    Summable fun k => term c k ys := by
  refine Summable.of_nonneg_of_le (term_nonneg hpos · ys) (fun k => ?_)
    ((hc.mul_left (4 * (ys.length : ℝ) ^ 2)))
  unfold term
  have h1 : CS k ys ^ 2 ≤ (ys.length : ℝ) ^ 2 := by
    have := abs_CS_le k ys; nlinarith [abs_nonneg (CS k ys), sq_abs (CS k ys)]
  have h2 : SN k ys ^ 2 ≤ (ys.length : ℝ) ^ 2 := by
    have := abs_SN_le k ys; nlinarith [abs_nonneg (SN k ys), sq_abs (SN k ys)]
  rw [abs_of_nonneg (hpos k)]
  have := hpos k
  nlinarith

lemma energy_eq_tsum_term (hc : Summable fun k => |c k|) (ys : List ℝ) :
    energyF (kser c) ys = ∑' k, term c k ys := energy_kser hc ys

/-- **Energy increment.** -/
lemma energy_cons (hc : Summable fun k => |c k|) (hpos : ∀ k, 0 ≤ c k) (x : ℝ) (ys : List ℝ) :
    energyF (kser c) (x :: ys) =
      energyF (kser c) ys + (∑' k, 2 * c k) + 2 * pot (kser c) ys x := by
  rw [energy_eq_tsum_term hc, energy_eq_tsum_term hc, pot_kser hc]
  unfold tser
  have hs1 := summable_termE hc hpos ys
  have hs2 : Summable fun k => 2 * c k := by
    have := (summable_two_mul hc).of_abs; exact this
  have hA := summable_mul_bdd (summable_two_mul hc) (fun k => abs_CS_le k ys)
  have hB := summable_mul_bdd (summable_two_mul hc) (fun k => abs_SN_le k ys)
  have hs3 := Fourier.summable_term hA hB x
  rw [← tsum_mul_left, ← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add (hs3.mul_left 2)]
  congr 1; funext k
  unfold term
  rw [CS_cons, SN_cons]
  have := sin_sq_add_cos_sq (om k * x)
  linear_combination 2 * c k * this

/-- Low modes are controlled by the depth of the minimum. -/
lemma term_le_depth (hc : Summable fun k => |c k|) (hcpos : ∀ k, 0 < c k) {ys : List ℝ} {x : ℝ}
    (hx : IsStep (kser c) ys x) (k : ℕ) :
    term c k ys ≤ 4 / c k * (pot (kser c) ys x) ^ 2 := by
  obtain ⟨h1, h2⟩ := deep_min hc hx k
  have hck := hcpos k
  have e1 : (c k * CS k ys) ^ 2 ≤ (pot (kser c) ys x) ^ 2 := by
    have := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2; nlinarith [abs_nonneg (c k * CS k ys)]
  have e2 : (c k * SN k ys) ^ 2 ≤ (pot (kser c) ys x) ^ 2 := by
    have := sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2; nlinarith [abs_nonneg (c k * SN k ys)]
  unfold term
  rw [div_mul_eq_mul_div, le_div_iff₀ hck]
  nlinarith

/-- The tail of the energy beyond mode `N0` is at most `8 b n² / (N0+1)`. -/
lemma tail_le {b : ℝ} (hpos : ∀ k, 0 ≤ c k)
    (hup : ∀ k, c k ≤ b / ((k : ℝ) + 1) ^ 2) (ys : List ℝ) (N0 : ℕ) :
    ∑' i, term c (i + N0) ys ≤ 8 * b * (ys.length : ℝ) ^ 2 / ((N0 : ℝ) + 1) := by
  have hb : 0 ≤ b := by
    have h0 := hup 0
    simp only [Nat.cast_zero, zero_add, one_pow, div_one] at h0
    linarith [hpos 0]
  apply Real.tsum_le_of_sum_range_le (fun i => term_nonneg hpos _ ys)
  intro n
  have hterm : ∀ i, term c (i + N0) ys ≤
      4 * b * (ys.length : ℝ) ^ 2 * ((((i + N0 + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
    intro i
    unfold term
    have h1 : CS (i + N0) ys ^ 2 ≤ (ys.length : ℝ) ^ 2 := by
      have := abs_CS_le (i + N0) ys; nlinarith [abs_nonneg (CS (i + N0) ys), sq_abs (CS (i + N0) ys)]
    have h2 : SN (i + N0) ys ^ 2 ≤ (ys.length : ℝ) ^ 2 := by
      have := abs_SN_le (i + N0) ys; nlinarith [abs_nonneg (SN (i + N0) ys), sq_abs (SN (i + N0) ys)]
    have hu := hup (i + N0)
    have hc0 := hpos (i + N0)
    have e : (((i + N0 + 1 : ℕ) : ℝ)) = ((i + N0 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [e, ← div_eq_mul_inv]
    have hL : 0 ≤ (ys.length : ℝ) ^ 2 := by positivity
    calc 2 * c (i + N0) * (CS (i + N0) ys ^ 2 + SN (i + N0) ys ^ 2)
        ≤ 2 * (b / (((i + N0 : ℕ) : ℝ) + 1) ^ 2) * (2 * (ys.length : ℝ) ^ 2) := by
          apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hsum : ∑ i ∈ Finset.range n, ((((i + N0 + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤ 2 / ((N0 : ℝ) + 1) := by
    have := sum_Ioo_inv_sq_le (α := ℝ) N0 (N0 + n + 1)
    refine le_trans (le_of_eq ?_) this
    apply Finset.sum_nbij (fun i => i + N0 + 1)
    · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Ioo]; omega
    · intro i _ j _ h; simp only at h; omega
    · intro j hj
      have hj' : N0 < j ∧ j < N0 + n + 1 := by simpa using hj
      refine ⟨j - N0 - 1, by simp; omega, by simp only; omega⟩
    · intro i _; push_cast; ring_nf
  calc ∑ i ∈ Finset.range n, term c (i + N0) ys
      ≤ ∑ i ∈ Finset.range n, 4 * b * (ys.length : ℝ) ^ 2 * ((((i + N0 + 1 : ℕ) : ℝ)) ^ 2)⁻¹ :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = 4 * b * (ys.length : ℝ) ^ 2 * ∑ i ∈ Finset.range n, ((((i + N0 + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ 4 * b * (ys.length : ℝ) ^ 2 * (2 / ((N0 : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- Splitting the energy into low modes, dyadic bands and a tail. -/
lemma energy_split (hc : Summable fun k => |c k|) (hpos : ∀ k, 0 ≤ c k) (ys : List ℝ)
    (K1 : ℕ) (hK1 : 1 ≤ K1) (J : ℕ) :
    energyF (kser c) ys =
      (∑ k ∈ Finset.range (K1 - 1), term c k ys) +
      (∑ j ∈ Finset.range J, ∑ k ∈ Finset.Ico (K1 * 2 ^ j - 1) (2 * (K1 * 2 ^ j) - 1),
        term c k ys) +
      ∑' i, term c (i + (K1 * 2 ^ J - 1)) ys := by
  rw [energy_eq_tsum_term hc, ← (summable_termE hc hpos ys).sum_add_tsum_nat_add
    (K1 * 2 ^ J - 1)]
  congr 1
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    have h1 : 1 ≤ K1 * 2 ^ J := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hle : K1 * 2 ^ J - 1 ≤ 2 * (K1 * 2 ^ J) - 1 := by omega
    rw [Finset.sum_range_add_sum_Ico _ hle]
    congr 2
    rw [pow_succ]; ring_nf

lemma greedy_init_suffix {f : ℝ → ℝ} {init xs : List ℝ} (h : GreedyFrom f init xs) :
    init <:+ xs := by
  induction h with
  | base => exact List.suffix_refl _
  | step _ _ ih => exact ih.trans (List.suffix_cons _ _)

lemma kser_add_sub (hc : Summable fun k => |c k|) (hq : Summable fun k => |q k|) (t : ℝ) :
    kser c t = kser (fun k => c k - q k) t + kser q t := by
  unfold kser
  have h1 : Summable fun k => |2 * (c k - q k)| := by
    have := (summable_two_mul hc).add (summable_two_mul hq)
    refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) this
    rw [show 2 * (c k - q k) = 2 * c k - 2 * q k by ring]; exact abs_sub _ _
  rw [tser_add h1 (by simp) (summable_two_mul hq) (by simp)]
  congr 1 <;> funext k <;> ring

lemma energy_le_init (hc : Summable fun k => |c k|) (hpos : ∀ k, 0 ≤ c k) (ys : List ℝ) :
    energyF (kser c) ys ≤ 2 * (ys.length : ℝ) ^ 2 * ∑' k, 2 * c k := by
  rw [energy_eq_tsum_term hc, ← tsum_mul_left]
  have hs2 : Summable fun k => 2 * c k := (summable_two_mul hc).of_abs
  refine Summable.tsum_le_tsum (fun k => ?_) (summable_termE hc hpos ys) (hs2.mul_left _)
  unfold term
  have h1 : CS k ys ^ 2 ≤ (ys.length : ℝ) ^ 2 := by
    have := abs_CS_le k ys; nlinarith [abs_nonneg (CS k ys), sq_abs (CS k ys)]
  have h2 : SN k ys ^ 2 ≤ (ys.length : ℝ) ^ 2 := by
    have := abs_SN_le k ys; nlinarith [abs_nonneg (SN k ys), sq_abs (SN k ys)]
  have := hpos k
  nlinarith

lemma pot_le_zero_of_step (hc : Summable fun k => |c k|) {ys : List ℝ} {x : ℝ}
    (hx : IsStep (kser c) ys x) : pot (kser c) ys x ≤ 0 := by
  have hA := summable_mul_bdd (summable_two_mul hc) (fun k => abs_CS_le k ys)
  have hB := summable_mul_bdd (summable_two_mul hc) (fun k => abs_SN_le k ys)
  have hmean : ∫ t in (0 : ℝ)..1, pot (kser c) ys t = 0 := by
    simp_rw [pot_kser hc ys]; exact integral_tser_zero hA hB
  have hcont : Continuous (pot (kser c) ys) := by
    have : pot (kser c) ys = tser (fun k => 2 * c k * CS k ys) (fun k => 2 * c k * SN k ys) :=
      funext (pot_kser hc ys)
    rw [this]; exact tser_continuous hA hB
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := 0) (b := 1)
    (f := fun _ => pot (kser c) ys x) (g := pot (kser c) ys) (by norm_num) intervalIntegrable_const
    (hcont.intervalIntegrable _ _) (fun t _ => hx t)
  rw [hmean, intervalIntegral.integral_const] at h
  simpa using h

lemma htBoundE_mono {G : ℝ → ℝ} {B B' D : ℝ} (h : HTBoundE G B D) (hBB : B ≤ B') :
    HTBoundE G B' D := fun a t b h1 h2 h3 h4 h5 => (h a t b h1 h2 h3 h4 h5).trans (by linarith)

lemma pcurv_mono {p : ℝ → ℝ} {ys : List ℝ} {H H' : ℝ} (h : PCurv p ys H) (hHH : H ≤ H') :
    PCurv p ys H' := by
  intro a x b h1 h2 h3
  have := h a x b h1 h2 h3
  have : 0 ≤ (x - a) * (b - x) := mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma lowE_le_energy (hc : Summable fun k => |c k|) (hpos : ∀ k, 0 ≤ c k) (L : ℕ)
    (ys : List ℝ) : lowE c L ys ≤ energyF (kser c) ys := by
  rw [energy_eq_tsum_term hc]
  exact (summable_termE hc hpos ys).sum_le_tsum _ (fun k _ => term_nonneg hpos k ys)

/-- Hypotheses on the kernel: two-sided Fourier bounds and a decomposition
`kser c = kser (c − q) + kser q` into a convex kernel and a trigonometric polynomial. -/
structure NCKernel (a b σ : ℝ) (K0 : ℕ) (c q : ℕ → ℝ) : Prop where
  ha : 0 < a
  hlo : ∀ k : ℕ, a / ((k : ℝ) + 1) ^ 2 ≤ c k
  hup : ∀ k : ℕ, c k ≤ b / ((k : ℝ) + 1) ^ 2
  hq : ∀ k : ℕ, K0 ≤ k → q k = 0
  hF : Kernel (kser fun k => c k - q k) σ

namespace NCKernel

variable {a b σ : ℝ} {K0 : ℕ} (h : NCKernel a b σ K0 c q)
include h

lemma cpos (k : ℕ) : 0 < c k := lt_of_lt_of_le (by have := h.ha; positivity) (h.hlo k)
lemma cnonneg (k : ℕ) : 0 ≤ c k := (h.cpos k).le
lemma summ : Summable fun k => |c k| := summable_c_of_le h.hup h.cnonneg
lemma b_nonneg : 0 ≤ b := by
  have h0 := h.hup 0
  simp only [Nat.cast_zero, zero_add, one_pow, div_one] at h0
  linarith [h.cpos 0]
lemma summ_q : Summable fun k => |q k| := summable_finite K0 h.hq
lemma summ_d : Summable fun k => |c k - q k| := by
  refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => abs_sub _ _)
    (h.summ.add h.summ_q)

end NCKernel

/-- The constants of the main theorem. -/
noncomputable def ncF0 (c : ℕ → ℝ) : ℝ := ∑' k, 2 * c k
noncomputable def ncB (σ : ℝ) (m : ℕ) : ℝ := 9 / 4 * σ * m + 5 * σ + 1
noncomputable def ncLam (c q : ℕ → ℝ) (K0 : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K0, 4 * |q k| * om k ^ 2 / Real.sqrt (2 * c k)
noncomputable def ncU (a b σ : ℝ) (m : ℕ) : ℝ := b / (4 * a ^ 2) * (280 * ncB σ m ^ 2)
noncomputable def ncV (a b : ℝ) (c q : ℕ → ℝ) (K0 : ℕ) : ℝ :=
  b / (4 * a ^ 2) * (700 * ncLam c q K0 ^ 2 / 32)
noncomputable def ncK1 (a b : ℝ) (c q : ℕ → ℝ) (K0 : ℕ) : ℕ := K0 + 1 + ⌈4 * ncV a b c q K0⌉₊
noncomputable def ncC1 (a b : ℝ) (c q : ℕ → ℝ) (K0 : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (ncK1 a b c q K0 - 1), 4 / c k
def ncJ (n : ℕ) : ℕ := 2 * Nat.log 2 n + 2
noncomputable def ncM (a b σ : ℝ) (c q : ℕ → ℝ) (K0 m n : ℕ) : ℝ :=
  2 * (ncC1 a b c q K0 * ncF0 c ^ 2 / 4 + ncU a b σ m * ncJ n + 8 * b + ncF0 c) +
    2 * (m : ℝ) ^ 2 * ncF0 c

lemma pow_ncJ_ge (n : ℕ) : (n : ℝ) ^ 2 ≤ 2 ^ ncJ n := by
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : n ^ 2 ≤ 2 ^ ncJ n := by
    unfold ncJ
    calc n ^ 2 ≤ (2 ^ (Nat.log 2 n + 1)) ^ 2 := Nat.pow_le_pow_left h1.le 2
      _ = 2 ^ (2 * Nat.log 2 n + 2) := by rw [← pow_mul]; ring_nf
  exact_mod_cast h2

/-- **The record argument.** Every greedy list of length at most `n`, and every greedy ancestor,
has energy at most `ncM … n`. -/
theorem nc_record {a b σ : ℝ} {K0 : ℕ} (h : NCKernel a b σ K0 c q) {init : List ℝ} (n : ℕ) :
    ∀ {xs : List ℝ}, GreedyFrom (kser c) init xs → xs.length ≤ n →
      ∀ zs, GreedyFrom (kser c) init zs → zs <:+ xs →
        energyF (kser c) zs ≤ ncM a b σ c q K0 init.length n := by
  set M := ncM a b σ c q K0 init.length n with hM
  set f0 := ncF0 c with hf0
  have hc := h.summ
  have hpos := h.cnonneg
  have hb0 := h.b_nonneg
  have hf0nn : 0 ≤ f0 := tsum_nonneg fun k => by have := hpos k; positivity
  have hσ := h.hF.sigma_nonneg
  have hBpos : 0 < ncB σ init.length := by unfold ncB; positivity
  have hU0 : 0 ≤ ncU a b σ init.length := by unfold ncU; have := h.ha; positivity
  have hC10 : 0 ≤ ncC1 a b c q K0 := Finset.sum_nonneg fun k _ => by have := h.cpos k; positivity
  have hM0 : 0 ≤ M := by rw [hM]; unfold ncM; positivity
  have hLam0 : 0 ≤ ncLam c q K0 := Finset.sum_nonneg fun k _ => by positivity
  intro xs hxs
  induction hxs with
  | base =>
    intro _ zs hzs hsuf
    have hpre := greedy_init_suffix hzs
    have hzeq : zs = init := hsuf.eq_of_length (le_antisymm hsuf.length_le hpre.length_le)
    subst hzeq
    calc energyF (kser c) zs ≤ 2 * (zs.length : ℝ) ^ 2 * f0 := energy_le_init hc hpos zs
      _ ≤ M := by
        rw [hM]; unfold ncM
        have := mul_nonneg hU0 (Nat.cast_nonneg (ncJ n) : (0 : ℝ) ≤ ncJ n)
        nlinarith [mul_nonneg hC10 (sq_nonneg f0)]
  | @step ys x hys hx ih =>
    intro hlen zs hzs hsuf
    have hlen' : ys.length ≤ n := by simp at hlen; omega
    have IH := ih hlen'
    rcases List.suffix_cons_iff.mp hsuf with hzeq | hsuf'
    swap
    · exact IH zs hzs hsuf'
    subst hzeq
    have hEys : energyF (kser c) ys ≤ M := IH ys hys (List.suffix_refl _)
    set P := pot (kser c) ys x with hP
    have hcons : energyF (kser c) (x :: ys) = energyF (kser c) ys + f0 + 2 * P :=
      energy_cons hc hpos x ys
    have hP0 : P ≤ 0 := pot_le_zero_of_step hc hx
    by_cases hgrow : energyF (kser c) (x :: ys) ≤ energyF (kser c) ys
    · exact hgrow.trans hEys
    push Not at hgrow
    have hPsq : P ^ 2 ≤ f0 ^ 2 / 4 := by nlinarith
    -- the secant bound along the history
    set K1 := ncK1 a b c q K0 with hK1
    have hK1one : 1 ≤ K1 := by rw [hK1]; unfold ncK1; omega
    set H := ncLam c q K0 * Real.sqrt M with hH
    have hH0 : 0 ≤ H := by positivity
    have hpc : ∀ zs, GreedyFrom (kser c) init zs → zs <:+ ys → PCurv (kser q) zs H := by
      intro zs hz hs
      apply pcurv_mono (pcurv_poly K0 h.hq zs)
      calc curvH q K0 zs ≤ ncLam c q K0 * Real.sqrt (lowE c K0 zs) :=
            curvH_le K0 K0 le_rfl h.cpos zs
        _ ≤ ncLam c q K0 * Real.sqrt M := by
            apply mul_le_mul_of_nonneg_left _ hLam0
            apply Real.sqrt_le_sqrt
            exact (lowE_le_energy hc hpos K0 zs).trans (IH zs hz hs)
    have hsec := secantH_greedy h.hF (fun u => kser_add_sub hc h.summ_q u) (kser_periodic c)
      hH0 hys hpc
    have hR : HTBoundE (fun u => -pot (kser fun k => c k - q k) ys u) (ncB σ init.length) (H / 2) :=
      htBoundE_mono hsec (by unfold ncB; linarith)
    -- bands
    have hband : ∀ j, ∑ k ∈ Finset.Ico (K1 * 2 ^ j - 1) (2 * (K1 * 2 ^ j) - 1), term c k ys ≤
        ncU a b σ init.length + ncV a b c q K0 * M / (K1 * 2 ^ j) := by
      intro j
      have hKj : 1 ≤ K1 * 2 ^ j := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hK0j : K0 + 1 ≤ K1 * 2 ^ j := by
        have : K0 + 1 ≤ K1 := by rw [hK1]; unfold ncK1; omega
        exact this.trans (Nat.le_mul_of_pos_right _ (by positivity))
      have hb := band_energy_le (c := c) h.summ_d ys hBpos (by positivity) hR h.ha hb0
        (K1 * 2 ^ j) hKj (fun k _ _ => h.hup k)
        (fun k hk _ => by
          have hq0 : q k = 0 := h.hq k (by omega)
          rw [hq0, sub_zero]; exact h.hlo k)
      have hKpos : (0 : ℝ) < ((K1 * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast hKj
      calc ∑ k ∈ Finset.Ico (K1 * 2 ^ j - 1) (2 * (K1 * 2 ^ j) - 1), term c k ys
          ≤ b / (4 * a ^ 2) * ((280 * (8 * ((K1 * 2 ^ j : ℕ) : ℝ)) * ncB σ init.length ^ 2 +
              700 * (H / 2) ^ 2) / (8 * ((K1 * 2 ^ j : ℕ) : ℝ))) := hb
        _ = ncU a b σ init.length + ncV a b c q K0 * M / (K1 * 2 ^ j) := by
            have hs : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0
            have hH2 : (H / 2) ^ 2 = ncLam c q K0 ^ 2 * M / 4 := by
              rw [hH, div_pow, mul_pow, hs]; ring
            rw [hH2]
            unfold ncU ncV
            push_cast
            have ha2 : (0 : ℝ) < a ^ 2 := by have := h.ha; positivity
            field_simp
            ring
    have hbands : ∑ j ∈ Finset.range (ncJ n), ∑ k ∈ Finset.Ico (K1 * 2 ^ j - 1)
        (2 * (K1 * 2 ^ j) - 1), term c k ys ≤ ncU a b σ init.length * ncJ n + M / 2 := by
      have hV0 : 0 ≤ ncV a b c q K0 := by unfold ncV; have := h.ha; positivity
      have hK1V : 4 * ncV a b c q K0 ≤ K1 := by
        rw [hK1]; unfold ncK1; push_cast
        have := Nat.le_ceil (4 * ncV a b c q K0); linarith
      have hK1pos : (0 : ℝ) < K1 := by exact_mod_cast hK1one
      have hgeo : ∀ J, ∑ j ∈ Finset.range J, (1 : ℝ) / (2 : ℝ) ^ j ≤ 2 := by
        intro J
        have : ∑ j ∈ Finset.range J, (1 : ℝ) / (2 : ℝ) ^ j = 2 - 2 / 2 ^ J := by
          induction J with
          | zero => norm_num
          | succ J ih => rw [Finset.sum_range_succ, ih, pow_succ]; field_simp; ring
        rw [this]; have : (0 : ℝ) ≤ 2 / 2 ^ J := by positivity
        linarith
      calc _ ≤ ∑ j ∈ Finset.range (ncJ n),
            (ncU a b σ init.length + ncV a b c q K0 * M / (K1 * 2 ^ j)) :=
            Finset.sum_le_sum fun j _ => hband j
        _ = ncU a b σ init.length * ncJ n +
              ncV a b c q K0 * M / K1 * ∑ j ∈ Finset.range (ncJ n), (1 : ℝ) / (2 : ℝ) ^ j := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              Finset.mul_sum]
            congr 1
            · ring
            · apply Finset.sum_congr rfl; intro j _; field_simp
        _ ≤ ncU a b σ init.length * ncJ n + ncV a b c q K0 * M / K1 * 2 := by
            gcongr; exact hgeo _
        _ ≤ _ := by
            have : ncV a b c q K0 * M / K1 * 2 ≤ M / 2 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ hK1pos (by norm_num)]
              nlinarith
            linarith
    -- low modes
    have hlow : ∑ k ∈ Finset.range (K1 - 1), term c k ys ≤ ncC1 a b c q K0 * (f0 ^ 2 / 4) := by
      unfold ncC1
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k _
      have := term_le_depth hc h.cpos hx k
      have hck := h.cpos k
      calc term c k ys ≤ 4 / c k * P ^ 2 := this
        _ ≤ 4 / c k * (f0 ^ 2 / 4) := mul_le_mul_of_nonneg_left hPsq (by positivity)
    -- tail
    have htail : ∑' i, term c (i + (K1 * 2 ^ ncJ n - 1)) ys ≤ 8 * b := by
      have ht := tail_le hpos h.hup ys (K1 * 2 ^ ncJ n - 1)
      have hKJ : 1 ≤ K1 * 2 ^ ncJ n := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hcast : ((K1 * 2 ^ ncJ n - 1 : ℕ) : ℝ) + 1 = (K1 : ℝ) * 2 ^ ncJ n := by
        rw [Nat.cast_sub hKJ]; push_cast; ring
      rw [hcast] at ht
      have hlenn : (ys.length : ℝ) ^ 2 ≤ 2 ^ ncJ n := by
        have : (ys.length : ℝ) ≤ n := by exact_mod_cast hlen'
        exact (pow_le_pow_left₀ (by positivity) this 2).trans (pow_ncJ_ge n)
      have hK1r : (1 : ℝ) ≤ K1 := by exact_mod_cast hK1one
      have hden : (0 : ℝ) < (K1 : ℝ) * 2 ^ ncJ n := by positivity
      refine ht.trans ?_
      rw [div_le_iff₀ hden]
      nlinarith [mul_le_mul hK1r (le_refl ((2 : ℝ) ^ ncJ n)) (by positivity) (by positivity)]
    have hsplit := energy_split hc hpos ys K1 hK1one (ncJ n)
    have hEys' : energyF (kser c) ys ≤ ncC1 a b c q K0 * (f0 ^ 2 / 4) +
        (ncU a b σ init.length * ncJ n + M / 2) + 8 * b := by
      rw [hsplit]; linarith
    calc energyF (kser c) (x :: ys) = energyF (kser c) ys + f0 + 2 * P := hcons
      _ ≤ M := by
          rw [hM] at hEys' ⊢
          unfold ncM at hEys' ⊢
          nlinarith [mul_nonneg (sq_nonneg (init.length : ℝ)) hf0nn]

/-- **Logarithmic energy beyond convexity.** -/
theorem nc_energy_log {a b σ : ℝ} {K0 : ℕ} (h : NCKernel a b σ K0 c q) {init xs : List ℝ}
    (hxs : GreedyFrom (kser c) init xs) :
    energyF (kser c) xs ≤ ncM a b σ c q K0 init.length xs.length :=
  nc_record h xs.length hxs le_rfl xs hxs (List.suffix_refl _)

lemma abs_cs_comb (x y θ : ℝ) : |x * cos θ + y * sin θ| ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
  apply Real.abs_le_sqrt
  have := sin_sq_add_cos_sq θ
  nlinarith [sq_nonneg (x * sin θ - y * cos θ)]

/-- **The potential is controlled by the energy:** `|P_n(t)| ≤ √(f(0) E_n)`. -/
theorem pot_le_sqrt_energy (hc : Summable fun k => |c k|) (hpos : ∀ k, 0 ≤ c k)
    (xs : List ℝ) (t : ℝ) :
    |pot (kser c) xs t| ≤ Real.sqrt (ncF0 c * energyF (kser c) xs) := by
  set X : ℕ → ℝ := fun k => CS k xs ^ 2 + SN k xs ^ 2 with hX
  have hX0 : ∀ k, 0 ≤ X k := fun k => by positivity
  have hXb : ∀ k, Real.sqrt (X k) ≤ 2 * xs.length := by
    intro k
    have h1 := abs_CS_le k xs; have h2 := abs_SN_le k xs
    have hle : X k ≤ (2 * (xs.length : ℝ)) ^ 2 := by
      simp only [hX]
      nlinarith [abs_nonneg (CS k xs), abs_nonneg (SN k xs), sq_abs (CS k xs), sq_abs (SN k xs)]
    calc Real.sqrt (X k) ≤ Real.sqrt ((2 * (xs.length : ℝ)) ^ 2) := Real.sqrt_le_sqrt hle
      _ = 2 * xs.length := Real.sqrt_sq (by positivity)
  have hs2 : Summable fun k => 2 * c k := (summable_two_mul hc).of_abs
  have hw : Summable fun k => 2 * c k * Real.sqrt (X k) := by
    refine Summable.of_nonneg_of_le (fun k => by have := hpos k; positivity) (fun k => ?_)
      (hs2.mul_right (2 * (xs.length : ℝ)))
    exact mul_le_mul_of_nonneg_left (hXb k) (by have := hpos k; positivity)
  have hA := summable_mul_bdd (summable_two_mul hc) (fun k => abs_CS_le k xs)
  have hB := summable_mul_bdd (summable_two_mul hc) (fun k => abs_SN_le k xs)
  rw [pot_kser hc xs t]
  unfold tser
  beta_reduce
  have hterm : ∀ k, |2 * c k * CS k xs * cos (om k * t) + 2 * c k * SN k xs * sin (om k * t)| ≤
      2 * c k * Real.sqrt (X k) := by
    intro k
    have e : 2 * c k * CS k xs * cos (om k * t) + 2 * c k * SN k xs * sin (om k * t) =
        (2 * c k) * (CS k xs * cos (om k * t) + SN k xs * sin (om k * t)) := by ring
    rw [e, abs_mul, abs_of_nonneg (by have := hpos k; positivity)]
    exact mul_le_mul_of_nonneg_left (abs_cs_comb _ _ _) (by have := hpos k; positivity)
  have h1 : |∑' k, (2 * c k * CS k xs * cos (om k * t) + 2 * c k * SN k xs * sin (om k * t))|
      ≤ ∑' k, 2 * c k * Real.sqrt (X k) := by
    have hsum := Fourier.summable_term hA hB t
    have habs : Summable fun k =>
        |2 * c k * CS k xs * cos (om k * t) + 2 * c k * SN k xs * sin (om k * t)| :=
      Summable.of_nonneg_of_le (fun k => abs_nonneg _) hterm hw
    calc _ ≤ ∑' k, |2 * c k * CS k xs * cos (om k * t) + 2 * c k * SN k xs * sin (om k * t)| := by
          have hn := norm_tsum_le_tsum_norm
            (f := fun k => 2 * c k * CS k xs * cos (om k * t) + 2 * c k * SN k xs * sin (om k * t))
            (by simpa only [Real.norm_eq_abs] using habs)
          simpa only [Real.norm_eq_abs] using hn
      _ ≤ _ := habs.tsum_le_tsum hterm hw
  have h2 : ∑' k, 2 * c k * Real.sqrt (X k) ≤
      Real.sqrt (ncF0 c) * Real.sqrt (energyF (kser c) xs) := by
    apply Real.tsum_le_of_sum_range_le (fun k => by have := hpos k; positivity)
    intro N
    have hcs := Real.sum_sqrt_mul_sqrt_le (Finset.range N) (f := fun k => 2 * c k)
      (g := fun k => term c k xs) (fun k => by have := hpos k; positivity)
      (fun k => term_nonneg hpos k xs)
    have e : ∀ k, Real.sqrt (2 * c k) * Real.sqrt (term c k xs) = 2 * c k * Real.sqrt (X k) := by
      intro k
      unfold term
      rw [← Real.sqrt_mul (by have := hpos k; positivity),
        show 2 * c k * (2 * c k * (CS k xs ^ 2 + SN k xs ^ 2)) = (2 * c k) ^ 2 * X k by
          simp only [hX]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by have := hpos k; positivity)]
    simp_rw [e] at hcs
    refine hcs.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · exact Real.sqrt_le_sqrt (hs2.sum_le_tsum _ (fun k _ => by have := hpos k; positivity))
    · apply Real.sqrt_le_sqrt
      rw [energy_eq_tsum_term hc]
      exact (summable_termE hc hpos xs).sum_le_tsum _ (fun k _ => term_nonneg hpos k xs)
  have hf0 : 0 ≤ ncF0 c := by unfold ncF0; exact tsum_nonneg fun k => by have := hpos k; positivity
  rw [Real.sqrt_mul hf0]
  exact h1.trans h2

/-- **Potential bound beyond convexity:** `|P_n| = O(√log n)`. -/
theorem nc_pot_log {a b σ : ℝ} {K0 : ℕ} (h : NCKernel a b σ K0 c q) {init xs : List ℝ}
    (hxs : GreedyFrom (kser c) init xs) (t : ℝ) :
    |pot (kser c) xs t| ≤ Real.sqrt (ncF0 c * ncM a b σ c q K0 init.length xs.length) := by
  refine (pot_le_sqrt_energy h.summ h.cnonneg xs t).trans (Real.sqrt_le_sqrt ?_)
  exact mul_le_mul_of_nonneg_left (nc_energy_log h hxs)
    (tsum_nonneg fun k => by have := h.cnonneg k; positivity)

end Fourier
end GreedyDiscrepancy
