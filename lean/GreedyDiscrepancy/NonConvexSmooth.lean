import GreedyDiscrepancy.NonConvexExample

/-!
# Logarithmic energy with a smooth perturbation

The perturbation coefficients have a summable absolute third moment. The full energy
controls the chord gaps of the perturbation potential, and the convex remainder controls
the dyadic bands through its high-frequency lower bound.
-/

set_option warningAsError true

namespace GreedyDiscrepancy
namespace Fourier

open Real Circle

variable {a b σ : ℝ} {c q : ℕ → ℝ}

/-- Two-sided Fourier bounds and a convex remainder after a smooth perturbation. -/
structure NCKernelS (a b σ : ℝ) (c q : ℕ → ℝ) : Prop where
  ha : 0 < a
  hlo : ∀ k : ℕ, a / ((k : ℝ) + 1) ^ 2 ≤ c k
  hup : ∀ k : ℕ, c k ≤ b / ((k : ℝ) + 1) ^ 2
  hq : Summable fun k : ℕ => |q k| * ((k : ℝ) + 1) ^ 3
  hF : Kernel (kser fun k => c k - q k) σ

/-- The polynomial hypothesis implies the smooth hypothesis for the same decomposition. -/
theorem NCKernel.toSmooth {K0 : ℕ} (h : NCKernel a b σ K0 c q) : NCKernelS a b σ c q where
  ha := h.ha
  hlo := h.hlo
  hup := h.hup
  hq := by
    apply summable_of_ne_finset_zero (s := Finset.range K0)
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    simp [h.hq k hk]
  hF := h.hF

/-- The absolute third moment bounds every summand used to select the band cutoff. -/
noncomputable def ncsK0 (a : ℝ) (q : ℕ → ℝ) : ℕ :=
  ⌈2 * (∑' k : ℕ, |q k| * ((k : ℝ) + 1) ^ 3) / a⌉₊

namespace NCKernelS

variable (h : NCKernelS a b σ c q)
include h

private lemma cpos (k : ℕ) : 0 < c k :=
  lt_of_lt_of_le (by have := h.ha; positivity) (h.hlo k)

private lemma cnonneg (k : ℕ) : 0 ≤ c k := (h.cpos k).le

private lemma summ : Summable fun k => |c k| := summable_c_of_le h.hup h.cnonneg

private lemma b_nonneg : 0 ≤ b := by
  have h0 : c 0 ≤ b := by simpa using h.hup 0
  exact (h.cnonneg 0).trans h0

private lemma summ_q : Summable fun k => |q k| := by
  refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) h.hq
  exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))

private lemma summ_d : Summable fun k => |c k - q k| :=
  Summable.of_nonneg_of_le (fun k => abs_nonneg (c k - q k)) (fun k => abs_sub (c k) (q k))
    (h.summ.add h.summ_q)

lemma abs_q_mul_sq_le {k : ℕ} (hk : ncsK0 a q ≤ k) :
    |q k| * ((k : ℝ) + 1) ^ 2 ≤ a / 2 := by
  have hw := h.hq.le_tsum k (fun i _ => by positivity)
  have hceil := Nat.le_ceil (2 * (∑' i : ℕ, |q i| * ((i : ℝ) + 1) ^ 3) / a)
  change 2 * (∑' i : ℕ, |q i| * ((i : ℝ) + 1) ^ 3) / a ≤ (ncsK0 a q : ℝ) at hceil
  have hk' : (ncsK0 a q : ℝ) ≤ k := by exact_mod_cast hk
  have habs := (div_le_iff₀ h.ha).mp (hceil.trans hk')
  apply (le_of_mul_le_mul_right ?_ (by positivity : 0 < (k : ℝ) + 1))
  nlinarith [h.ha]

lemma remainder_lower {k : ℕ} (hk : ncsK0 a q ≤ k) :
    (a / 2) / ((k : ℝ) + 1) ^ 2 ≤ c k - q k := by
  have hq := h.abs_q_mul_sq_le hk
  have hden : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
  have hq' := (le_div_iff₀ hden).mpr hq
  have hlo := h.hlo k
  rw [show a / ((k : ℝ) + 1) ^ 2 = 2 * ((a / 2) / ((k : ℝ) + 1) ^ 2) by ring] at hlo
  linarith [le_abs_self (q k)]

end NCKernelS

/-! ## Curvature of the perturbation potential -/

private noncomputable def ncsLamTerm (c q : ℕ → ℝ) (k : ℕ) : ℝ :=
  4 * |q k| * om k ^ 2 / Real.sqrt (2 * c k)

/-- The curvature factor multiplying the square root of the full energy. -/
noncomputable def ncsLam (c q : ℕ → ℝ) : ℝ := ∑' k, ncsLamTerm c q k

private lemma ncsLam_nonneg : 0 ≤ ncsLam c q := tsum_nonneg fun k => by
  unfold ncsLamTerm
  positivity

lemma ncs_summable_lam (h : NCKernelS a b σ c q) :
    Summable fun k => 4 * |q k| * om k ^ 2 / Real.sqrt (2 * c k) := by
  have ha := h.ha
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (h.hq.mul_left (4 * (2 * π) ^ 2 / Real.sqrt (2 * a)))
  have hm : 0 < (k : ℝ) + 1 := by positivity
  have hs : Real.sqrt (2 * a) / ((k : ℝ) + 1) ≤ Real.sqrt (2 * c k) := by
    rw [← Real.sqrt_sq hm.le, ← Real.sqrt_div (by positivity : 0 ≤ 2 * a)]
    apply Real.sqrt_le_sqrt
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (h.hlo k) (by norm_num : (0 : ℝ) ≤ 2)
  calc
    _ ≤ 4 * |q k| * om k ^ 2 / (Real.sqrt (2 * a) / ((k : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hs
    _ = _ := by unfold om; field_simp

private lemma chordGap_tsum {g : ℕ → ℝ → ℝ} {l x r : ℝ}
    (hl : Summable fun k => g k l) (hx : Summable fun k => g k x)
    (hr : Summable fun k => g k r) :
    Summable (fun k => chordGap (g k) l x r) ∧
      chordGap (fun t => ∑' k, g k t) l x r = ∑' k, chordGap (g k) l x r := by
  have hnum := (hl.mul_left (r - x)).add (hr.mul_left (x - l))
  have hdiv := hnum.div_const (r - l)
  refine ⟨hdiv.sub hx, ?_⟩
  unfold chordGap
  rw [hdiv.tsum_sub hx, tsum_div_const,
    (hl.mul_left (r - x)).tsum_add (hr.mul_left (x - l)), tsum_mul_left, tsum_mul_left]

private noncomputable def ncsCurvTerm (q : ℕ → ℝ) (ys : List ℝ) (k : ℕ) : ℝ :=
  (|2 * q k * CS k ys| + |2 * q k * SN k ys|) * om k ^ 2

private lemma ncsCurvTerm_le (h : NCKernelS a b σ c q) (ys : List ℝ) (k : ℕ) :
    ncsCurvTerm q ys k ≤ ncsLamTerm c q k * Real.sqrt (energyF (kser c) ys) := by
  let E := energyF (kser c) ys
  have hck := h.cpos k
  have hterm : term c k ys ≤ E := by
    dsimp [E]
    rw [energy_eq_tsum_term h.summ]
    exact (summable_termE h.summ h.cnonneg ys).le_tsum k (fun j _ => term_nonneg h.cnonneg j ys)
  have hspos : 0 < Real.sqrt (2 * c k) := by positivity
  have hbound : ∀ z, z ^ 2 ≤ CS k ys ^ 2 + SN k ys ^ 2 →
      |z| ≤ Real.sqrt E / Real.sqrt (2 * c k) := by
    intro z hz
    rw [le_div_iff₀ hspos, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg z)]
    exact Real.sqrt_le_sqrt (by unfold term at hterm; nlinarith)
  have hcs := hbound (CS k ys) (by nlinarith [sq_nonneg (SN k ys)])
  have hsn := hbound (SN k ys) (by nlinarith [sq_nonneg (CS k ys)])
  unfold ncsCurvTerm ncsLamTerm
  simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ (2 * |q k| * (Real.sqrt E / Real.sqrt (2 * c k)) +
        2 * |q k| * (Real.sqrt E / Real.sqrt (2 * c k))) * om k ^ 2 := by gcongr
    _ = _ := by ring

/-- The summable curvature series bounds the perturbation potential's chord gaps. -/
theorem ncs_pcurv (h : NCKernelS a b σ c q) (ys : List ℝ) :
    PCurv (kser q) ys (ncsLam c q * Real.sqrt (energyF (kser c) ys)) := by
  intro l x r hl hr _
  let A : ℕ → ℝ := fun k => 2 * q k * CS k ys
  let B : ℕ → ℝ := fun k => 2 * q k * SN k ys
  let g : ℕ → ℝ → ℝ := fun k t => A k * cos (om k * t) + B k * sin (om k * t)
  let E := energyF (kser c) ys
  have hA : Summable fun k => |A k| :=
    summable_mul_bdd (summable_two_mul h.summ_q) (fun k => abs_CS_le k ys)
  have hB : Summable fun k => |B k| :=
    summable_mul_bdd (summable_two_mul h.summ_q) (fun k => abs_SN_le k ys)
  have hg (t : ℝ) : Summable (fun k => g k t) := summable_term hA hB t
  have hpot : (fun t => pot (kser q) ys t) = fun t => ∑' k, g k t :=
    funext (pot_kser h.summ_q ys)
  obtain ⟨hs, heq⟩ := chordGap_tsum (g := g) (l := l) (x := x) (r := r) (hg l) (hg x) (hg r)
  have hdom : Summable (fun k => ncsLamTerm c q k * Real.sqrt E) :=
    (ncs_summable_lam h).mul_right _
  have hcurv : Summable (ncsCurvTerm q ys) :=
    Summable.of_nonneg_of_le (fun k => by unfold ncsCurvTerm; positivity) (ncsCurvTerm_le h ys) hdom
  rw [hpot, heq]
  calc
    (∑' k, chordGap (g k) l x r) ≤ ∑' k, ncsCurvTerm q ys k / 2 * ((x - l) * (r - x)) :=
      hs.tsum_le_tsum (fun k => chordGap_trig (A k) (B k) (om k) hl hr)
        ((hcurv.div_const 2).mul_right _)
    _ = (∑' k, ncsCurvTerm q ys k) / 2 * ((x - l) * (r - x)) := by
      rw [tsum_mul_right, tsum_div_const]
    _ ≤ (ncsLam c q * Real.sqrt E) / 2 * ((x - l) * (r - x)) := by
      have hle : (∑' k, ncsCurvTerm q ys k) ≤ ∑' k, ncsLamTerm c q k * Real.sqrt E :=
        hcurv.tsum_le_tsum (ncsCurvTerm_le h ys) hdom
      rw [tsum_mul_right] at hle
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle (by norm_num))
        (mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hr.le))

/-! ## The record bound -/

/-- The coefficient of the energy-dependent part of each dyadic band bound. -/
noncomputable def ncsV (a b : ℝ) (c q : ℕ → ℝ) : ℝ :=
  b / (4 * (a / 2) ^ 2) * (700 * ncsLam c q ^ 2 / 32)

/-- The first dyadic band starts beyond the cutoff and absorbs the curvature error. -/
noncomputable def ncsK1 (a b : ℝ) (c q : ℕ → ℝ) : ℕ :=
  ncsK0 a q + 1 + ⌈4 * ncsV a b c q⌉₊

/-- The multiplier bounding the low-frequency energy by the squared minimum depth. -/
noncomputable def ncsC1 (a b : ℝ) (c q : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (ncsK1 a b c q - 1), 4 / c k

/-- The energy bound, affine in `Nat.log 2 n` via `ncJ n = 2 * Nat.log 2 n + 2`. -/
noncomputable def ncsM (a b σ : ℝ) (c q : ℕ → ℝ) (m n : ℕ) : ℝ :=
  2 * (ncsC1 a b c q * ncF0 c ^ 2 / 4 + ncU (a / 2) b σ m * ncJ n + 8 * b + ncF0 c) +
    2 * (m : ℝ) ^ 2 * ncF0 c

theorem ncsM_eq_affine (a b σ : ℝ) (c q : ℕ → ℝ) (m n : ℕ) :
    ncsM a b σ c q m n =
      (ncsC1 a b c q * ncF0 c ^ 2 / 2 + 4 * ncU (a / 2) b σ m + 16 * b +
        2 * (1 + (m : ℝ) ^ 2) * ncF0 c) +
      (4 * ncU (a / 2) b σ m) * (Nat.log 2 n : ℝ) := by
  unfold ncsM ncJ
  push_cast
  ring

/-- **The record argument.** Every greedy list of length at most `n`, and every greedy ancestor,
has energy at most `ncsM … n`. -/
theorem ncs_record (h : NCKernelS a b σ c q) {init : List ℝ} (n : ℕ) :
    ∀ {xs : List ℝ}, GreedyFrom (kser c) init xs → xs.length ≤ n →
      ∀ zs, GreedyFrom (kser c) init zs → zs <:+ xs →
        energyF (kser c) zs ≤ ncsM a b σ c q init.length n := by
  set M := ncsM a b σ c q init.length n with hM
  set f0 := ncF0 c with hf0
  have hc := h.summ
  have hpos := h.cnonneg
  have hb0 := h.b_nonneg
  have hf0nn : 0 ≤ f0 := tsum_nonneg fun k => by have := hpos k; positivity
  have hσ := h.hF.sigma_nonneg
  have hBpos : 0 < ncB σ init.length := by unfold ncB; positivity
  have hU0 : 0 ≤ ncU (a / 2) b σ init.length := by unfold ncU; have := h.ha; positivity
  have hC10 : 0 ≤ ncsC1 a b c q := Finset.sum_nonneg fun k _ => by have := h.cpos k; positivity
  have hM0 : 0 ≤ M := by rw [hM]; unfold ncsM; positivity
  have hLam0 : 0 ≤ ncsLam c q := ncsLam_nonneg
  intro xs hxs
  induction hxs with
  | base =>
    intro _ zs hzs hsuf
    have hpre := greedy_init_suffix hzs
    have hzeq : zs = init := hsuf.eq_of_length (le_antisymm hsuf.length_le hpre.length_le)
    subst hzeq
    calc energyF (kser c) zs ≤ 2 * (zs.length : ℝ) ^ 2 * f0 := energy_le_init hc hpos zs
      _ ≤ M := by
        rw [hM]; unfold ncsM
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
    set K1 := ncsK1 a b c q with hK1
    have hK1one : 1 ≤ K1 := by rw [hK1]; unfold ncsK1; omega
    set H := ncsLam c q * Real.sqrt M with hH
    have hH0 : 0 ≤ H := by positivity
    have hpc : ∀ zs, GreedyFrom (kser c) init zs → zs <:+ ys → PCurv (kser q) zs H := by
      intro zs hz hs
      apply pcurv_mono (ncs_pcurv h zs)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (IH zs hz hs)) hLam0
    have hsec := secantH_greedy h.hF (fun u => kser_add_sub hc h.summ_q u) (kser_periodic c)
      hH0 hys hpc
    have hR : HTBoundE (fun u => -pot (kser fun k => c k - q k) ys u) (ncB σ init.length) (H / 2) :=
      htBoundE_mono hsec (by unfold ncB; linarith)
    -- bands
    have hband : ∀ j, ∑ k ∈ Finset.Ico (K1 * 2 ^ j - 1) (2 * (K1 * 2 ^ j) - 1), term c k ys ≤
        ncU (a / 2) b σ init.length + ncsV a b c q * M / (K1 * 2 ^ j) := by
      intro j
      have hKj : 1 ≤ K1 * 2 ^ j := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hK0j : ncsK0 a q + 1 ≤ K1 * 2 ^ j := by
        have hK0K1 : ncsK0 a q + 1 ≤ K1 := by rw [hK1]; unfold ncsK1; omega
        exact hK0K1.trans (Nat.le_mul_of_pos_right _ (by positivity))
      have hb := band_energy_le (c := c) h.summ_d ys hBpos (by positivity) hR
        (show 0 < a / 2 by linarith [h.ha]) hb0 (K1 * 2 ^ j) hKj
        (fun k _ _ => h.hup k) (fun k hk _ => h.remainder_lower (by omega))
      have hKpos : (0 : ℝ) < ((K1 * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast hKj
      calc ∑ k ∈ Finset.Ico (K1 * 2 ^ j - 1) (2 * (K1 * 2 ^ j) - 1), term c k ys
          ≤ b / (4 * (a / 2) ^ 2) * ((280 * (8 * ((K1 * 2 ^ j : ℕ) : ℝ)) * ncB σ init.length ^ 2 +
              700 * (H / 2) ^ 2) / (8 * ((K1 * 2 ^ j : ℕ) : ℝ))) := hb
        _ = ncU (a / 2) b σ init.length + ncsV a b c q * M / (K1 * 2 ^ j) := by
            have hs : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0
            have hH2 : (H / 2) ^ 2 = ncsLam c q ^ 2 * M / 4 := by
              rw [hH, div_pow, mul_pow, hs]; ring
            rw [hH2]
            unfold ncU ncsV
            push_cast
            have ha2 : (0 : ℝ) < a ^ 2 := by have := h.ha; positivity
            field_simp
            ring
    have hbands : ∑ j ∈ Finset.range (ncJ n), ∑ k ∈ Finset.Ico (K1 * 2 ^ j - 1)
        (2 * (K1 * 2 ^ j) - 1), term c k ys ≤ ncU (a / 2) b σ init.length * ncJ n + M / 2 := by
      have hV0 : 0 ≤ ncsV a b c q := by unfold ncsV; have := h.ha; positivity
      have hK1V : 4 * ncsV a b c q ≤ K1 := by
        rw [hK1]; unfold ncsK1; push_cast
        have := Nat.le_ceil (4 * ncsV a b c q); linarith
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
            (ncU (a / 2) b σ init.length + ncsV a b c q * M / (K1 * 2 ^ j)) :=
            Finset.sum_le_sum fun j _ => hband j
        _ = ncU (a / 2) b σ init.length * ncJ n +
              ncsV a b c q * M / K1 * ∑ j ∈ Finset.range (ncJ n), (1 : ℝ) / (2 : ℝ) ^ j := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              Finset.mul_sum]
            congr 1
            · ring
            · apply Finset.sum_congr rfl; intro j _; field_simp
        _ ≤ ncU (a / 2) b σ init.length * ncJ n + ncsV a b c q * M / K1 * 2 := by
            gcongr; exact hgeo _
        _ ≤ _ := by
            have : ncsV a b c q * M / K1 * 2 ≤ M / 2 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ hK1pos (by norm_num)]
              nlinarith
            linarith
    -- low modes
    have hlow : ∑ k ∈ Finset.range (K1 - 1), term c k ys ≤ ncsC1 a b c q * (f0 ^ 2 / 4) := by
      unfold ncsC1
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
    have hEys' : energyF (kser c) ys ≤ ncsC1 a b c q * (f0 ^ 2 / 4) +
        (ncU (a / 2) b σ init.length * ncJ n + M / 2) + 8 * b := by
      rw [hsplit]; linarith
    calc energyF (kser c) (x :: ys) = energyF (kser c) ys + f0 + 2 * P := hcons
      _ ≤ M := by
          rw [hM] at hEys' ⊢
          unfold ncsM at hEys' ⊢
          nlinarith [mul_nonneg (sq_nonneg (init.length : ℝ)) hf0nn]

/-- **Logarithmic energy beyond convexity.** -/
theorem ncs_energy_log (h : NCKernelS a b σ c q) {init xs : List ℝ}
    (hxs : GreedyFrom (kser c) init xs) :
    energyF (kser c) xs ≤ ncsM a b σ c q init.length xs.length :=
  ncs_record h xs.length hxs le_rfl xs hxs (List.suffix_refl _)

/-- **Potential bound beyond convexity:** `|P_n| = O(√log n)`. -/
theorem ncs_pot_log (h : NCKernelS a b σ c q) {init xs : List ℝ}
    (hxs : GreedyFrom (kser c) init xs) (t : ℝ) :
    |pot (kser c) xs t| ≤ Real.sqrt (ncF0 c * ncsM a b σ c q init.length xs.length) := by
  refine (pot_le_sqrt_energy h.summ h.cnonneg xs t).trans (Real.sqrt_le_sqrt ?_)
  exact mul_le_mul_of_nonneg_left (ncs_energy_log h hxs)
    (tsum_nonneg fun k => by have := h.cnonneg k; positivity)

/-! ## Bernoulli examples -/

/-- The perturbation has a coefficient at every positive frequency when `η > 0`. -/
noncomputable def ncsQ5 (η : ℝ) (k : ℕ) : ℝ := η / ((k : ℝ) + 1) ^ 5

/-- The coefficients of `B2 + kser (ncsQ5 η)`. -/
noncomputable def ncsC5 (η : ℝ) (k : ℕ) : ℝ := cB2 k + ncsQ5 η k

theorem ncs_q5_pos {η : ℝ} (hη : 0 < η) (k : ℕ) : 0 < ncsQ5 η k := by
  unfold ncsQ5
  positivity

theorem ncs_q5_not_finitely_supported {η : ℝ} (hη : 0 < η) :
    ¬ ∃ K0 : ℕ, ∀ k : ℕ, K0 ≤ k → ncsQ5 η k = 0 := by
  rintro ⟨K0, hK0⟩
  exact (ncs_q5_pos hη K0).ne' (hK0 K0 le_rfl)

private lemma ncs_c5_sub (η : ℝ) : (fun k => ncsC5 η k - ncsQ5 η k) = cB2 := by
  funext k
  exact add_sub_cancel_right _ _

/-- A Bernoulli kernel plus a perturbation with inverse fifth-power coefficients. -/
theorem ncs_kernel_B2_q5 {η : ℝ} (hη : 0 ≤ η) :
    NCKernelS (1 / (2 * π ^ 2)) (1 / (2 * π ^ 2) + η) 1 (ncsC5 η) (ncsQ5 η) where
  ha := by positivity
  hlo := by
    intro k
    unfold ncsC5 cB2
    rw [div_div]
    exact le_add_of_nonneg_right (by unfold ncsQ5; positivity)
  hup := by
    intro k
    unfold ncsC5 cB2 ncsQ5
    rw [add_div, div_div]
    apply add_le_add_right
    apply div_le_div_of_nonneg_left hη (by positivity)
    have hm : 1 ≤ (k : ℝ) + 1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg k)
    exact pow_le_pow_right₀ hm (by norm_num)
  hq := by
    have hs : Summable fun k : ℕ => η / ((k : ℝ) + 1) ^ 2 := by
      have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      simpa [div_eq_mul_inv] using hs.mul_left η
    refine hs.congr fun k => ?_
    unfold ncsQ5
    rw [abs_of_nonneg (by positivity)]
    have hm : 0 < (k : ℝ) + 1 := by positivity
    field_simp
  hF := by
    rw [ncs_c5_sub, show kser cB2 = B2 from funext kser_B2]
    exact B2_kernel

theorem ncs_kser_B2_q5 {η : ℝ} (hη : 0 ≤ η) (t : ℝ) :
    kser (ncsC5 η) t = B2 t + ∑' k : ℕ, 2 * (η / ((k : ℝ) + 1) ^ 5) * cos (om k * t) := by
  have h := ncs_kernel_B2_q5 hη
  rw [kser_add_sub h.summ h.summ_q, ncs_c5_sub, kser_B2]
  simp [kser, tser, ncsQ5]


/-- The Bernoulli decomposition with this perturbation cannot satisfy the old support condition. -/
theorem ncs_q5_not_NCKernel {η : ℝ} (hη : 0 < η) (K0 : ℕ) :
    ¬ NCKernel a b σ K0 (ncsC5 η) (ncsQ5 η) :=
  fun h => ncs_q5_not_finitely_supported hη ⟨K0, h.hq⟩

private lemma ncs_q5_tail_le : (∑' k : ℕ, ncsQ5 1 (k + 1)) ≤ 1 / 16 := by
  apply Real.tsum_le_of_sum_range_le (fun k => (ncs_q5_pos (by norm_num) (k + 1)).le)
  intro N
  have hterm (k : ℕ) : ncsQ5 1 (k + 1) ≤
      (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) / 16 := by
    unfold ncsQ5
    push_cast
    let m : ℝ := (k : ℝ) + 2
    have hm : 2 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hm1 : 0 < m - 1 := by linarith
    have hm0 : 0 < m := by linarith
    change 1 / (((k : ℝ) + 1) + 1) ^ 5 ≤ _
    rw [show ((k : ℝ) + 1) + 1 = m by dsimp [m]; ring,
      show (k : ℝ) + 1 = m - 1 by dsimp [m]; ring]
    change 1 / m ^ 5 ≤ (1 / (m - 1) - 1 / m) / 16
    have hpow : 16 * (m - 1) ≤ m ^ 4 := by
      calc 16 * (m - 1) ≤ 4 * m ^ 2 := by nlinarith [sq_nonneg (m - 2)]
        _ ≤ m ^ 4 := by
          nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ m ^ 2 by nlinarith) (sq_nonneg m)]
    rw [div_sub_div _ _ hm1.ne' hm0.ne']
    rw [show 1 * m - (m - 1) * 1 = 1 by ring, div_div]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    nlinarith [mul_le_mul_of_nonneg_right hpow hm0.le]
  have htel (N : ℕ) :
      (∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) / 16) =
        (1 - 1 / ((N : ℝ) + 1)) / 16 := by
    induction N with
    | zero => norm_num
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        rw [show (N : ℝ) + 1 + 1 = (N : ℝ) + 2 by ring]
        ring
  calc
    _ ≤ ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) / 16 :=
      Finset.sum_le_sum fun k _ => hterm k
    _ = _ := htel N
    _ ≤ _ := by linarith [show 0 ≤ 1 / ((N : ℝ) + 1) by positivity]

private lemma ncs_q5_first_mode (t : ℝ) :
    |kser (ncsC5 1) t - (B2 t + 2 * cos (2 * π * t))| ≤ 1 / 8 := by
  have h := ncs_kernel_B2_q5 (η := 1) (by norm_num)
  let g : ℕ → ℝ := fun k => 2 * ncsQ5 1 k * cos (om k * t)
  have hrewrite : kser (ncsC5 1) t = B2 t + ∑' k, g k := ncs_kser_B2_q5 (by norm_num) t
  have habs : Summable fun k => |g k| :=
    summable_mul_bdd (summable_two_mul h.summ_q) (fun k => abs_cos_le_one _)
  have htail := (summable_nat_add_iff 1).mpr habs
  have hzero : g 0 = 2 * cos (2 * π * t) := by norm_num [g, ncsQ5, om]
  rw [hrewrite, habs.of_abs.tsum_eq_zero_add, hzero,
    show B2 t + (2 * cos (2 * π * t) + ∑' k : ℕ, g (k + 1)) - (B2 t + 2 * cos (2 * π * t)) =
      ∑' k : ℕ, g (k + 1) by ring]
  calc
    _ ≤ ∑' k : ℕ, |g (k + 1)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (f := fun k : ℕ => g (k + 1))
          (by simpa only [Real.norm_eq_abs] using htail))
    _ ≤ ∑' k : ℕ, 2 * ncsQ5 1 (k + 1) := by
      apply htail.tsum_le_tsum _ ((summable_nat_add_iff 1).mpr (summable_two_mul h.summ_q).of_abs)
      intro k
      dsimp [g]
      have hq0 : 0 ≤ 2 * ncsQ5 1 (k + 1) :=
        mul_nonneg (by norm_num) (ncs_q5_pos (η := 1) (by norm_num) (k + 1)).le
      rw [abs_mul, abs_of_nonneg hq0]
      exact mul_le_of_le_one_right hq0 (abs_cos_le_one _)
    _ ≤ _ := by rw [tsum_mul_left]; linarith [ncs_q5_tail_le]

/-- The inverse fifth-power example with `η = 1` violates the midpoint inequality. -/
theorem ncs_B2_q5_not_convex :
    ¬ ConvexOn ℝ (Set.Icc 0 1) (kser (ncsC5 1)) := by
  intro hconv
  have hmid := hconv.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 / 3 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add] at hmid
  rw [show (1 / 2 : ℝ) * (1 / 3) = 1 / 6 by norm_num] at hmid
  have h0 := (abs_le.mp (ncs_q5_first_mode 0)).2
  have h1 := (abs_le.mp (ncs_q5_first_mode (1 / 6))).1
  have h2 := (abs_le.mp (ncs_q5_first_mode (1 / 3))).2
  rw [mul_zero, cos_zero, B2_eq_on (by norm_num) (by norm_num)] at h0
  rw [show 2 * π * (1 / 6) = π / 3 by ring, cos_pi_div_three,
    B2_eq_on (by norm_num) (by norm_num)] at h1
  rw [show 2 * π * (1 / 3) = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three,
    B2_eq_on (by norm_num) (by norm_num)] at h2
  linarith

end Fourier
end GreedyDiscrepancy
