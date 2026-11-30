import GreedyDiscrepancy.EnergyLog
import GreedyDiscrepancy.CircleUniform

/-!
# Logarithmic energy for uniformly convex circle kernels

A one-sided slope bound for the Bernoulli potential controls its energy through the dyadic Haar
sum and a short-cell estimate. For a uniformly convex kernel, the chord invariant transfers to
the Bernoulli potential by a contraction on translated slope increments. The same corner
approximants compare the energy of the given kernel with Bernoulli energy.
-/

set_option warningAsError true

namespace GreedyDiscrepancy
namespace Circle

open MeasureTheory

/-! ## Energy from a one-sided slope bound -/

/-- The one-sided slope bound controls the number of points in a short arc. -/
lemma arcCount_le_of_HTBound {xs : List ℝ} {B' : ℝ} (hQ : Cover.HTBound (Qp xs) B')
    (a w : ℝ) (hw0 : 0 < w) (hw : w ≤ 1 / 2) (hnw : (xs.length : ℝ) * w ≤ 1) :
    (arcCount xs a w : ℝ) ≤ 2 * B' + 2 := by
  let t := a + w / 2
  have hup := hQ (t - w) t (t + w) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  unfold Cover.sl at hup
  rw [show t + w - t = w by ring, show t - (t - w) = w by ring,
    ← sub_div, div_le_iff₀ hw0] at hup
  have hlow := d2_sum_ge xs t w hw0 hw
  have hnear : (arcCount xs a w : ℝ) ≤ (xs.countP (near w t) : ℝ) := by
    exact_mod_cast arc_le_near xs a w hw0 hw
  have hcount : (xs.countP (near w t) : ℝ) ≤ 2 * B' + 2 * (xs.length * w) := by
    apply le_of_mul_le_mul_left _ (show 0 < w / 2 by positivity)
    nlinarith only [hup, hlow]
  linarith

/-- On a short cell, compare the right slope with the grid slope. -/
lemma Kp_cell_of_HTBound {xs : List ℝ} {B' : ℝ} (hQ : Cover.HTBound (Qp xs) B')
    (a w t : ℝ) (hw0 : 0 < w) (hw : w ≤ 1 / 2) (hnw : (xs.length : ℝ) * w ≤ 1)
    (ht : a ≤ t) (ht2 : t ≤ a + w) :
    |Kp xs t - (Qp xs (a + w) - Qp xs a) / w| ≤ 2 * B' + 3 := by
  have hcnt := arcCount_le_of_HTBound hQ a w hw0 hw hnw
  have hinc := Qp_right_eq xs a w hw0.le (by linarith)
  have hg0 := gainR_nonneg xs a w
  have hg1 := gainR_le xs a w hw0.le
  have hK := Kp_arc xs a (t - a) (by linarith) (by linarith)
  rw [show a + (t - a) = t by ring] at hK
  have hmono : (arcCount xs a (t - a) : ℝ) ≤ arcCount xs a w := by
    exact_mod_cast arcCount_mono xs a (by linarith : t - a ≤ w)
  have hc0 : (0 : ℝ) ≤ arcCount xs a (t - a) := by positivity
  have hn0 : (0 : ℝ) ≤ xs.length := by positivity
  have hnl : (xs.length : ℝ) * (t - a) ≤ 1 := by nlinarith
  have hS : (Qp xs (a + w) - Qp xs a) / w = Kp xs a - xs.length * w / 2 + gainR xs a w / w := by
    rw [hinc]; field_simp
  have hgw : gainR xs a w / w ≤ arcCount xs a w := by
    rw [div_le_iff₀ hw0]; linarith
  have hgw0 : 0 ≤ gainR xs a w / w := div_nonneg hg0 hw0.le
  rw [hS, abs_le]
  constructor <;> nlinarith

/-- The squared grid slopes and the short-cell error bound the integral of `Kp²`. -/
lemma integral_Kp_sq_le_of_HTBound {xs : List ℝ} {B' : ℝ} (hQ : Cover.HTBound (Qp xs) B')
    (J : ℕ) (hJ : 1 ≤ J) (hn : (xs.length : ℝ) ≤ 2 ^ J) :
    ∫ t in (0 : ℝ)..1, Kp xs t ^ 2 ≤ 2 * Haar.F (Qp xs) J + 2 * (2 * B' + 3) ^ 2 := by
  set N : ℝ := (2 : ℝ) ^ J with hNdef
  have hN0 : 0 < N := by positivity
  have hN2 : 2 ≤ N := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hJ
  set C : ℝ := 2 * B' + 3
  set S : ℕ → ℝ := fun i => (Qp xs (((i : ℝ) + 1) / N) - Qp xs ((i : ℝ) / N)) / (1 / N)
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := fun i : ℕ => (i : ℝ) / N) (n := 2 ^ J) (f := fun t => Kp xs t ^ 2)
    (fun k _ => Kp_sq_ii xs _ _)
  simp only [Nat.cast_zero, zero_div, Nat.cast_pow, Nat.cast_ofNat] at hsplit
  rw [show (2 : ℝ) ^ J / N = 1 by rw [hNdef, div_self hN0.ne']] at hsplit
  rw [← hsplit]
  have hcell : ∀ i ∈ Finset.range (2 ^ J),
      ∫ t in ((i : ℕ) : ℝ) / N..(((i + 1 : ℕ)) : ℝ) / N, Kp xs t ^ 2
        ≤ 1 / N * (2 * S i ^ 2 + 2 * C ^ 2) := by
    intro i _
    have hab : ((i : ℕ) : ℝ) / N ≤ ((i + 1 : ℕ) : ℝ) / N := by
      push_cast; exact div_le_div_of_nonneg_right (by linarith) hN0.le
    have hlen : ((i + 1 : ℕ) : ℝ) / N - (i : ℝ) / N = 1 / N := by push_cast; field_simp; ring
    calc ∫ t in ((i : ℕ) : ℝ) / N..(((i + 1 : ℕ)) : ℝ) / N, Kp xs t ^ 2
        ≤ ∫ _t in ((i : ℕ) : ℝ) / N..(((i + 1 : ℕ)) : ℝ) / N, (2 * S i ^ 2 + 2 * C ^ 2) := by
          apply intervalIntegral.integral_mono_on hab (Kp_sq_ii xs _ _) intervalIntegrable_const
          intro t ht
          have hb := Kp_cell_of_HTBound hQ ((i : ℝ) / N) (1 / N) t (by positivity)
            (by rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith)
            (by rw [mul_one_div, div_le_one hN0]; linarith) ht.1
            (by have := ht.2; push_cast at this; rw [← add_div] at *; linarith [this])
          rw [show (i : ℝ) / N + 1 / N = ((i : ℝ) + 1) / N by rw [← add_div]] at hb
          rw [abs_le] at hb
          have : Kp xs t ^ 2 ≤ 2 * S i ^ 2 + 2 * (Kp xs t - S i) ^ 2 := by
            nlinarith [sq_nonneg (Kp xs t - 2 * S i)]
          have hC : (Kp xs t - S i) ^ 2 ≤ C ^ 2 := by
            simp only [S]; nlinarith
          linarith
      _ = 1 / N * (2 * S i ^ 2 + 2 * C ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
  calc ∑ i ∈ Finset.range (2 ^ J), ∫ t in ((i : ℕ) : ℝ) / N..(((i + 1 : ℕ)) : ℝ) / N, Kp xs t ^ 2
      ≤ ∑ i ∈ Finset.range (2 ^ J), 1 / N * (2 * S i ^ 2 + 2 * C ^ 2) := Finset.sum_le_sum hcell
    _ = 2 * Haar.F (Qp xs) J + 2 * C ^ 2 := by
      unfold Haar.F
      simp only [S]
      rw [Finset.mul_sum]
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      push_cast
      have h1 : ((2 : ℝ) ^ J) * (1 / N * (2 * C ^ 2)) = 2 * C ^ 2 := by
        rw [hNdef]; field_simp
      rw [h1]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hNdef]
      field_simp

/-- Bernoulli energy of any list satisfying the one-sided slope bound. -/
theorem energy_le_of_HTBound {xs : List ℝ} {B' : ℝ} (hQ : Cover.HTBound (Qp xs) B')
    (hB : 0 < B') (J : ℕ) (hJ : 1 ≤ J) (hn : (xs.length : ℝ) ≤ 2 ^ J) :
    energy xs ≤ 110 * J * B' ^ 2 + 4 * (2 * B' + 3) ^ 2 := by
  have hF := F_le (Qp xs) B' (Qp_per xs) hQ hB J
  have hI := integral_Kp_sq_le_of_HTBound hQ J hJ hn
  rw [b2_energy_eq]
  linarith

/-! ## Transferring the slope bound to the Bernoulli potential -/

/-- Adjacent slope difference centred at `t`, with fixed left and right arms. -/
private noncomputable def slopeIncrement (F : ℝ → ℝ) (u v t : ℝ) : ℝ :=
  (F (t + v) - F t) / v - (F t - F (t - u)) / u

private lemma slopeIncrement_add_smul (F G : ℝ → ℝ) (k u v t : ℝ) :
    slopeIncrement (fun x => F x + k * G x) u v t =
      slopeIncrement F u v t + k * slopeIncrement G u v t := by
  simp only [slopeIncrement]
  ring

private lemma circle_slopeIncrement_le {f : ℝ → ℝ} {σ : ℝ} (hf : Kernel f σ)
    {init xs : List ℝ} (hxs : GreedyFrom f init xs) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hlen : u + v ≤ 1) (h1 : u ≤ 2 * v) (h2 : v ≤ 2 * u)
    (t : ℝ) :
    slopeIncrement (fun x => -pot f xs x) u v t ≤ 2 * σ * (3 + 9 * init.length / 8) := by
  let F : ℝ → ℝ := fun x => -pot f xs x
  let s := Real.sqrt (u * v)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = u * v := Real.sq_sqrt (by positivity)
  have hσ := hf.sigma_nonneg
  have hch := circle_chord hf hxs (t - u) t (t + v) (by linarith) (by linarith)
    (by linarith) (by linarith)
  change chordGap F (t - u) t (t + v) ≤ _ at hch
  unfold chordGap at hch
  rw [show t + v - t = v by ring, show t - (t - u) = u by ring,
    show t + v - (t - u) = u + v by ring] at hch
  have hweighted : v * F (t - u) + u * F (t + v) ≤
      (σ / 2 * init.length * (u + v) + 2 * σ * s + F t) * (u + v) :=
    (div_le_iff₀ (by positivity)).mp (by linarith only [hch])
  have hratio : 2 * (u + v) ^ 2 ≤ 9 * (u * v) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have hslope : u + v ≤ 3 * s := by
    nlinarith [sq_nonneg (u + v - 3 * s), sq_nonneg (u + v + 3 * s)]
  have hlin : (u + v) * s ≤ 3 * (u * v) := by
    nlinarith only [mul_le_mul_of_nonneg_right hslope hs0, hs2]
  have hquad := mul_le_mul_of_nonneg_left hratio
    (show 0 ≤ σ / 4 * init.length by positivity)
  have hroot := mul_le_mul_of_nonneg_left hlin (show 0 ≤ 2 * σ by positivity)
  change slopeIncrement F u v t ≤ _
  unfold slopeIncrement
  rw [div_sub_div _ _ hv.ne' hu.ne', div_le_iff₀ (by positivity)]
  nlinarith only [hweighted, hquad, hroot]

private lemma shiftSum_slopeIncrement_le (xs : List ℝ) (u v M : ℝ)
    (hM : ∀ t, slopeIncrement (Qp xs) u v t ≤ M) :
    ∀ {L : List (ℝ × ℝ)}, Adm L → ∀ t, slopeIncrement (shiftSum xs L) u v t ≤ wsum L * M
  | [], _, t => by simp [shiftSum, wsum, slopeIncrement]
  | (a, s) :: L, ⟨ha, _, _, hL⟩, t => by
    have hshift : slopeIncrement (fun x => Qp xs (x - s)) u v t =
        slopeIncrement (Qp xs) u v (t - s) := by
      simp only [slopeIncrement, show t + v - s = t - s + v by ring,
        show t - u - s = t - s - u by ring]
    simp only [shiftSum, wsum, slopeIncrement_add_smul, hshift, add_mul]
    exact add_le_add (shiftSum_slopeIncrement_le xs u v M hM hL t)
      (mul_le_mul_of_nonneg_left (hM (t - s)) ha)

/-- Remove an error bounded by `E / N` for every positive integer `N`. -/
private lemma le_of_nat_approx {a b E : ℝ} (hE : 0 ≤ E)
    (h : ∀ N : ℕ, 0 < N → a ≤ b + E / N) : a ≤ b := by
  by_contra! hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (E / (a - b))
  have hd : 0 < a - b := sub_pos.mpr hlt
  have hNp : (0 : ℝ) < N := (div_nonneg hE hd.le).trans_lt hN
  have herr : E / N < a - b := by
    rw [div_lt_iff₀ hNp]
    have := (div_lt_iff₀ hd).mp hN
    simpa [mul_comm] using this
  linarith only [h N (by exact_mod_cast hNp), herr]

private lemma slopeIncrement_g_ge {g : ℝ → ℝ} {σ : ℝ} (hg : Kernel g σ)
    (xs : List ℝ) {u v M : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hM : ∀ t, slopeIncrement (Qp xs) u v t ≤ M) (t : ℝ) :
    2 * σ * (slopeIncrement (Qp xs) u v t - M) ≤
      slopeIncrement (fun x => -pot g xs x) u v t := by
  have hσ := hg.sigma_nonneg
  let E : ℝ := 6 * xs.length * σ * (1 / u + 1 / v)
  apply le_of_nat_approx (E := E) (by dsimp [E]; positivity)
  intro N hN
  let L := cl g N (N - 1)
  let I := pqK 0 L
  let C := g 0 - I 0
  let e : ℝ := xs.length * (3 * σ / N)
  have hAdm : Adm L := adm_cl hg hN (N - 1) le_rfl
  have hw : wsum L ≤ 2 * σ := wsum_cl_le hg hN
  have hshift := shiftSum_slopeIncrement_le xs u v M hM hAdm t
  have hrep : slopeIncrement (fun x => -pot I xs x) u v t =
      wsum L * slopeIncrement (Qp xs) u v t - slopeIncrement (shiftSum xs L) u v t := by
    simp only [I, slopeIncrement, negpot_pqK, zero_add]
    ring
  have hI : 2 * σ * (slopeIncrement (Qp xs) u v t - M) ≤
      slopeIncrement (fun x => -pot I xs x) u v t := by
    rw [hrep]
    have hneg := sub_nonpos.mpr (hM t)
    have := mul_le_mul_of_nonpos_right hw hneg
    linarith only [this, hshift]
  -- The constant part of the potential error cancels from each chord slope.
  have hclose (x : ℝ) : |pot g xs x - (pot I xs x + xs.length * C)| ≤ e :=
    pot_close (interp_close hg hN) xs x
  have hright : (-pot I xs (t + v) - -pot I xs t) / v ≤
      (-pot g xs (t + v) - -pot g xs t) / v + 2 * e / v := by
    rw [← add_div, div_le_div_iff_of_pos_right hv]
    linarith only [(abs_le.mp (hclose (t + v))).2, (abs_le.mp (hclose t)).1]
  have hleft : (-pot g xs t - -pot g xs (t - u)) / u ≤
      (-pot I xs t - -pot I xs (t - u)) / u + 2 * e / u := by
    rw [← add_div, div_le_div_iff_of_pos_right hu]
    linarith only [(abs_le.mp (hclose t)).1, (abs_le.mp (hclose (t - u))).2]
  have herr : 2 * e / u + 2 * e / v = E / N := by
    dsimp [E, e]
    ring
  unfold slopeIncrement at hI ⊢
  linarith only [hI, hright, hleft, herr]

private lemma slopeIncrement_Qp_max (xs : List ℝ) (u v : ℝ) :
    ∃ t₀, ∀ t, slopeIncrement (Qp xs) u v t ≤ slopeIncrement (Qp xs) u v t₀ := by
  have hQ : Continuous (Qp xs) := ((pot_continuous B2_continuous xs).neg).div_const 2
  let D := slopeIncrement (Qp xs) u v
  have hD : Continuous D := by
    unfold D slopeIncrement
    fun_prop
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hD.continuousOn
  refine ⟨t₀, fun t => ?_⟩
  have hshift (x : ℝ) (k : ℤ) : D (x + k) = D x := by
    simp only [D, slopeIncrement, show x + (k : ℝ) + v = x + v + k by ring,
      show x + (k : ℝ) - u = x - u + k by ring, Qp_int_shift]
  change D t ≤ D t₀
  rw [← Int.fract_add_floor t, hshift]
  exact hmax (show Int.fract t ∈ Set.Icc (0 : ℝ) 1 from
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)

/-- The Bernoulli potential of a uniformly convex greedy sequence satisfies the slope bound. -/
theorem uc_Qp_HT {f : ℝ → ℝ} {σ c : ℝ} (hf : Kernel f σ) (hc : 0 < c)
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun u => f u - c / 2 * B2 u))
    {init xs : List ℝ} (hxs : GreedyFrom f init xs) :
    Cover.HTBound (Qp xs) (2 * σ * (3 + 9 * init.length / 8) / c) := by
  intro a t b hat htb hba h1 h2
  let u := t - a
  let v := b - t
  have hu : 0 < u := sub_pos.mpr hat
  have hv : 0 < v := sub_pos.mpr htb
  let g := fun x => f x - c / 2 * B2 x
  have hg : Kernel g σ := uc_kernel_g hf hc.le hconv
  obtain ⟨t₀, hmax⟩ := slopeIncrement_Qp_max xs u v
  have hch := circle_slopeIncrement_le hf hxs hu hv
    (show u + v ≤ 1 by dsimp [u, v]; linarith only [hba]) h1 h2 t₀
  -- At a maximising translate the remainder contributes a nonnegative slope increment.
  have hres := slopeIncrement_g_ge hg xs hu hv hmax t₀
  rw [sub_self, mul_zero] at hres
  have hs : (fun x => -pot f xs x) = fun x => -pot g xs x + c * Qp xs x := by
    funext x
    have hsplit : f = fun y => g y + c / 2 * B2 y := by funext y; dsimp [g]; ring
    simp only [Qp]
    nth_rw 1 [hsplit]
    rw [pot_add, pot_smul]
    ring
  rw [hs, slopeIncrement_add_smul] at hch
  have ht₀ : slopeIncrement (Qp xs) u v t₀ ≤ 2 * σ * (3 + 9 * init.length / 8) / c := by
    apply (le_div_iff₀ hc).mpr
    linarith only [hch, hres]
  have ht := (hmax t).trans ht₀
  simpa only [slopeIncrement, u, v, Cover.sl, add_sub_cancel, sub_sub_cancel] using ht

private lemma uc_sigma_pos {f : ℝ → ℝ} {σ c : ℝ} (hf : Kernel f σ) (hc : 0 < c)
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun u => f u - c / 2 * B2 u)) : 0 < σ := by
  let g := fun u => f u - c / 2 * B2 u
  have hg : Kernel g σ := uc_kernel_g hf hc.le hconv
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hmid := hg.convex.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by simp)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by simp) hhalf hhalf (by norm_num)
  have hper : g 1 = g 0 := by simpa only [zero_add] using hg.periodic 0
  norm_num [smul_eq_mul] at hmid
  rw [hper] at hmid
  dsimp [g] at hmid
  rw [B2_eq_on (u := 1 / 2) (by norm_num) (by norm_num), B2_eq_on le_rfl zero_le_one] at hmid
  have hlow := hf.slope0 (1 / 2) (by norm_num) (by norm_num)
  linarith only [hmid, hlow, hc]

/-- Logarithmic Bernoulli energy for points chosen greedily with a uniformly convex kernel. -/
theorem uc_b2_energy_log {f : ℝ → ℝ} {σ c : ℝ} (hf : Kernel f σ) (hc : 0 < c)
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun u => f u - c / 2 * B2 u))
    {init xs : List ℝ} (hxs : GreedyFrom f init xs) (J : ℕ) (hJ : 1 ≤ J)
    (hn : (xs.length : ℝ) ≤ 2 ^ J) :
    energy xs ≤
      110 * J * (2 * σ * (3 + 9 * init.length / 8) / c) ^ 2 +
        4 * (4 * σ * (3 + 9 * init.length / 8) / c + 3) ^ 2 := by
  have hσ := uc_sigma_pos hf hc hconv
  have h := energy_le_of_HTBound (uc_Qp_HT hf hc hconv hxs) (by positivity) J hJ hn
  convert h using 1
  ring

/-! ## Comparing the kernel energy with Bernoulli energy -/

/-- Energy `Σᵢ Σⱼ f(xᵢ − xⱼ)` of a list for the kernel `f`. -/
noncomputable def energyF (f : ℝ → ℝ) (xs : List ℝ) : ℝ :=
  (xs.map fun x => pot f xs x).sum

@[simp] lemma energyF_B2 (xs : List ℝ) : energyF B2 xs = energy xs := rfl

private lemma energyF_add_smul (f g : ℝ → ℝ) (k : ℝ) (xs : List ℝ) :
    energyF (fun x => f x + k * g x) xs = energyF f xs + k * energyF g xs := by
  simp only [energyF, pot_add, pot_smul, List.sum_map_add, List.sum_map_mul_left]

private lemma integral_periodic_sub {F : ℝ → ℝ} (hF : Function.Periodic F 1) (s : ℝ) :
    (∫ t in (0 : ℝ)..1, F (t - s)) = ∫ t in (0 : ℝ)..1, F t := by
  rw [intervalIntegral.integral_comp_sub_right]
  simpa only [zero_sub, add_comm (a := -s), ← sub_eq_add_neg, zero_add] using
    hF.intervalIntegral_add_eq (-s) 0

private lemma Kp_periodic (xs : List ℝ) : Function.Periodic (Kp xs) 1 := by
  intro t
  simp only [Kp_eq_saw, show ∀ x : ℝ, t + 1 - x = t - x + ((1 : ℤ) : ℝ) by
    intro x; push_cast; ring, saw_add_int]

private lemma energyF_B2_shift (xs : List ℝ) (s : ℝ) :
    energyF (fun x => B2 (x - s)) xs =
      2 * ∫ t in (0 : ℝ)..1, Kp xs t * Kp xs (t - s) := by
  have hshift (t : ℝ) : Kp (xs.map fun x => x + s) t = Kp xs (t - s) := by
    simp only [Kp_eq_saw, List.map_map, Function.comp_def, sub_add_eq_sub_sub,
      show ∀ x : ℝ, t - x - s = t - s - x by intro x; ring]
  simp_rw [← hshift]
  rw [integral_Kp_mul]
  simp only [energyF, pot, List.map_map, Function.comp_def, sub_add_eq_sub_sub, sum_map_half]
  ring

private lemma abs_integral_Kp_shift_le (xs : List ℝ) (s : ℝ) :
    |∫ t in (0 : ℝ)..1, Kp xs t * Kp xs (t - s)| ≤ ∫ t in (0 : ℝ)..1, Kp xs t ^ 2 := by
  let F := Kp xs
  let G := fun t => F (t - s)
  have hF : IntervalIntegrable (fun t => F t ^ 2) volume 0 1 := Kp_sq_ii xs 0 1
  have hG : IntervalIntegrable (fun t => G t ^ 2) volume 0 1 := by
    simpa only [G, F, neg_add_cancel, sub_add_cancel] using
      (Kp_sq_ii xs (-s) (1 - s)).comp_sub_right s
  have hprod : IntervalIntegrable (fun t => F t * G t) volume 0 1 := by
    refine ii_of_bound ((Kp_meas xs).mul ((Kp_meas xs).comp (measurable_id.sub_const s)))
      ((xs.length / 2 : ℝ) ^ 2) (fun t => ?_) 0 1
    rw [abs_mul, pow_two]
    exact mul_le_mul (abs_Kp_le xs t) (abs_Kp_le xs (t - s)) (abs_nonneg _) (by positivity)
  have hper : Function.Periodic (fun t => F t ^ 2) 1 := fun t => by
    change F (t + 1) ^ 2 = F t ^ 2
    rw [show F (t + 1) = F t from Kp_periodic xs t]
  have hsame : (∫ t in (0 : ℝ)..1, G t ^ 2) = ∫ t in (0 : ℝ)..1, F t ^ 2 :=
    integral_periodic_sub hper s
  calc
    |∫ t in (0 : ℝ)..1, F t * G t| ≤ ∫ t in (0 : ℝ)..1, |F t * G t| :=
      intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (F t ^ 2 + G t ^ 2) / 2 := by
      apply intervalIntegral.integral_mono_on zero_le_one hprod.abs ((hF.add hG).div_const 2)
      intro t _
      rw [abs_mul]
      nlinarith only [sq_nonneg (|F t| - |G t|), sq_abs (F t), sq_abs (G t)]
    _ = _ := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add hF hG, hsame]
      change ((∫ t in (0 : ℝ)..1, F t ^ 2) + (∫ t in (0 : ℝ)..1, F t ^ 2)) / 2 = _
      rw [← two_mul, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma energyF_corner_bounds (s : ℝ) (xs : List ℝ) :
    0 ≤ energyF (corner s) xs ∧ energyF (corner s) xs ≤ energy xs := by
  have hkernel : corner s = fun x => (1 / 2 : ℝ) * B2 x + (-1 / 2 : ℝ) * B2 (x - s) := by
    funext x
    unfold corner
    ring
  have henergy : energyF (corner s) xs =
      energy xs / 2 - ∫ t in (0 : ℝ)..1, Kp xs t * Kp xs (t - s) := by
    rw [hkernel, energyF_add_smul, energyF_B2_shift]
    simp only [energyF, pot_smul, List.sum_map_mul_left]
    change 1 / 2 * energy xs + -1 / 2 * (2 * ∫ t in (0 : ℝ)..1, Kp xs t * Kp xs (t - s)) = _
    ring
  have ⟨hlo, hhi⟩ := abs_le.mp (abs_integral_Kp_shift_le xs s)
  rw [henergy, b2_energy_eq]
  exact ⟨by linarith only [hhi], by linarith only [hlo]⟩

private lemma energyF_pqK_zero_le (xs : List ℝ) : ∀ {L : List (ℝ × ℝ)}, Adm L →
    energyF (pqK 0 L) xs ≤ wsum L * energy xs
  | [], _ => by simp [pqK, wsum, energyF, pot]
  | (a, s) :: L, ⟨ha, _, _, hL⟩ => by
    simp only [pqK, wsum, energyF_add_smul, add_mul]
    exact add_le_add (energyF_pqK_zero_le xs hL)
      (mul_le_mul_of_nonneg_left (energyF_corner_bounds s xs).2 ha)

private lemma corner_continuous (s : ℝ) : Continuous (corner s) :=
  (B2_continuous.sub (B2_continuous.comp (continuous_id.sub continuous_const))).div_const 2

private lemma corner_integral (s : ℝ) : ∫ t in (0 : ℝ)..1, corner s t = 0 := by
  have hshift : Continuous (fun t => B2 (t - s)) :=
    B2_continuous.comp (continuous_id.sub continuous_const)
  unfold corner
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (B2_continuous.intervalIntegrable _ _)
      (hshift.intervalIntegrable _ _),
    integral_periodic_sub B2_add_one, sub_self, zero_div]

private lemma pqK_zero_continuous_mean (L : List (ℝ × ℝ)) :
    Continuous (pqK 0 L) ∧ (∫ x in (0 : ℝ)..1, pqK 0 L x) = 0 := by
  induction L with
  | nil => simp [pqK, continuous_const]
  | cons p L ih =>
    obtain ⟨a, s⟩ := p
    obtain ⟨hcont, hmean⟩ := ih
    have hcorner : Continuous (fun x => a * corner s x) :=
      continuous_const.mul (corner_continuous s)
    refine ⟨hcont.add hcorner, ?_⟩
    simp only [pqK]
    rw [intervalIntegral.integral_add (hcont.intervalIntegrable _ _) (hcorner.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hmean, corner_integral, mul_zero, add_zero]

private lemma energyF_close {f g : ℝ → ℝ} {C ε : ℝ}
    (h : ∀ x, |f x - (g x + C)| ≤ ε) (xs : List ℝ) :
    |energyF f xs - (energyF g xs + (xs.length : ℝ) ^ 2 * C)| ≤ (xs.length : ℝ) ^ 2 * ε := by
  have hpot := pot_close (g := fun x => pot f xs (-x)) (I := fun x => pot g xs (-x))
    (C := xs.length * C) (ε := xs.length * ε) (fun x => pot_close h xs (-x)) xs 0
  simpa only [pot, zero_sub, neg_neg, energyF, pow_two, mul_assoc] using hpot

/-- For any list, a continuous mean-zero uniformly convex kernel has energy at most
`(c/2 + 2σ)` times the Bernoulli energy. -/
theorem uc_energyF_le {f : ℝ → ℝ} {σ c : ℝ} (hf : Kernel f σ) (hc : 0 < c)
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun u => f u - c / 2 * B2 u))
    (hcont : Continuous f) (hmean : ∫ u in (0 : ℝ)..1, f u = 0) (xs : List ℝ) :
    energyF f xs ≤ (c / 2 + 2 * σ) * energy xs := by
  let g := fun u => f u - c / 2 * B2 u
  have hg : Kernel g σ := uc_kernel_g hf hc.le hconv
  have hσ := hf.sigma_nonneg
  have hB2cont : Continuous (fun u => c / 2 * B2 u) := continuous_const.mul B2_continuous
  have hgcont : Continuous g := hcont.sub hB2cont
  have hgmean : ∫ u in (0 : ℝ)..1, g u = 0 := by
    unfold g
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) (hB2cont.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hmean, B2_integral, mul_zero, sub_zero]
  have henergy : 0 ≤ energy xs := by
    rw [b2_energy_eq]
    exact mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg_of_forall zero_le_one (fun t => sq_nonneg (Kp xs t)))
  have hgenergy : energyF g xs ≤ 2 * σ * energy xs := by
    apply le_of_nat_approx (E := 6 * σ * (xs.length : ℝ) ^ 2) (by positivity)
    intro N hN
    let L := cl g N (N - 1)
    let I := pqK 0 L
    let C := g 0 - I 0
    let ε := 3 * σ / N
    have hclose : ∀ v, |g v - (I v + C)| ≤ ε := interp_close hg hN
    obtain ⟨hIcont, hImean⟩ := pqK_zero_continuous_mean L
    have hIconst : IntervalIntegrable (fun t => I t + C) volume 0 1 :=
      (hIcont.add continuous_const).intervalIntegrable 0 1
    have hdiff := (hgcont.intervalIntegrable 0 1).sub hIconst
    -- Both kernels have mean zero, so integrating the error bounds the constant offset.
    have hCint : ∫ t in (0 : ℝ)..1, (g t - (I t + C)) = -C := by
      rw [intervalIntegral.integral_sub (hgcont.intervalIntegrable _ _) hIconst,
        intervalIntegral.integral_add (hIcont.intervalIntegrable _ _) intervalIntegrable_const,
        hgmean, hImean, zero_add]
      simp
    have hC : |C| ≤ ε := calc
      |C| = |∫ t in (0 : ℝ)..1, (g t - (I t + C))| := by rw [hCint, abs_neg]
      _ ≤ ∫ t in (0 : ℝ)..1, |g t - (I t + C)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _t in (0 : ℝ)..1, ε :=
        intervalIntegral.integral_mono_on zero_le_one hdiff.abs intervalIntegrable_const
          (fun t _ => hclose t)
      _ = ε := by simp
    have hI : energyF I xs ≤ 2 * σ * energy xs :=
      (energyF_pqK_zero_le xs (adm_cl hg hN _ le_rfl)).trans
        (mul_le_mul_of_nonneg_right (wsum_cl_le hg hN) henergy)
    have he := (abs_le.mp (energyF_close hclose xs)).2
    have hC' := mul_le_mul_of_nonneg_left ((le_abs_self C).trans hC) (sq_nonneg (xs.length : ℝ))
    have heq : 2 * (xs.length : ℝ) ^ 2 * ε = 6 * σ * (xs.length : ℝ) ^ 2 / N := by
      dsimp [ε]
      ring
    linarith only [hI, he, hC', heq]
  have hsplit : f = fun u => g u + c / 2 * B2 u := by
    funext u
    dsimp [g]
    ring
  calc
    energyF f xs = energyF g xs + c / 2 * energy xs := by
      nth_rw 1 [hsplit]
      rw [energyF_add_smul, energyF_B2]
    _ ≤ _ := by linarith only [hgenergy]

/-- Logarithmic energy for greedy sequences of continuous mean-zero uniformly convex kernels. -/
theorem uc_energy_log {f : ℝ → ℝ} {σ c : ℝ} (hf : Kernel f σ) (hc : 0 < c)
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun u => f u - c / 2 * B2 u))
    (hcont : Continuous f) (hmean : ∫ u in (0 : ℝ)..1, f u = 0)
    {init xs : List ℝ} (hxs : GreedyFrom f init xs) (J : ℕ) (hJ : 1 ≤ J)
    (hn : (xs.length : ℝ) ≤ 2 ^ J) :
    energyF f xs ≤ (c / 2 + 2 * σ) *
      (110 * J * (2 * σ * (3 + 9 * init.length / 8) / c) ^ 2 +
        4 * (4 * σ * (3 + 9 * init.length / 8) / c + 3) ^ 2) := by
  have hσ := hf.sigma_nonneg
  exact (uc_energyF_le hf hc hconv hcont hmean xs).trans
    (mul_le_mul_of_nonneg_left (uc_b2_energy_log hf hc hconv hxs J hJ hn) (by positivity))

end Circle
end GreedyDiscrepancy
