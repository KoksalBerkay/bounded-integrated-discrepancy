import GreedyDiscrepancy.CircleKernels

/-!
# Logarithmic discrepancy for uniformly convex kernels

Let `f` satisfy (K) with `σ`, and suppose `f − (c/2) B₂` is convex on `[0,1]` for some `c > 0`
(for `f` twice differentiable on `(0,1)` this says `f'' ≥ c`). Then every greedy `f`-sequence
from an arbitrary initial list of `m` points has arc discrepancy `O_{σ,c}((m+1) log n)`
(`uc_arc_discrepancy`), with the same constant as for piecewise quadratic kernels.

Proof: write `f = (c/2) B₂ + g`. The convex kernel `g` is approximated, uniformly on `[0,1]` to
within `3σ/N`, by its piecewise linear interpolant on the grid `ℤ/N`, which is an explicit
combination `Σ a_j κ_{j/N}` of corner kernels with `Σ a_j ≤ 2σ` (`interp_eq`). For such
combinations the discrete slopes satisfy the contraction inequality of `CircleKernels`; letting
`N → ∞` gives it for `g` (`slope_g_ge`, `slope_g_le`), and the argument concludes as before.
-/

namespace GreedyDiscrepancy
namespace Circle

/-! ## Lipschitz bound for (K) kernels -/

lemma kernel_slope_bounds {g : ℝ → ℝ} {σ : ℝ} (hg : Kernel g σ) {u v : ℝ}
    (hu0 : 0 ≤ u) (huv : u < v) (hv1 : v ≤ 1) :
    -σ * (v - u) ≤ g v - g u ∧ g v - g u ≤ σ * (v - u) := by
  have hcv := hg.convex
  have hσ := hg.sigma_nonneg
  have hg1 : g 1 = g 0 := by simpa using hg.periodic 0
  constructor
  · -- slope(u,v) ≥ slope(0,u) ≥ -σ
    rcases hu0.lt_or_eq with hu | rfl
    · have hm := hcv.slope_mono_adjacent (x := 0) (y := u) (z := v)
        ⟨le_rfl, zero_le_one⟩ ⟨by linarith, hv1⟩ hu huv
      have h0 := hg.slope0 u hu0 (by linarith)
      rw [sub_zero, div_le_div_iff₀ hu (by linarith)] at hm
      nlinarith
    · have := hg.slope0 v (by linarith) hv1
      linarith
  · -- slope(u,v) ≤ slope(v,1) ≤ σ
    rcases hv1.lt_or_eq with hv | rfl
    · have hm := hcv.slope_mono_adjacent (x := u) (y := v) (z := 1)
        ⟨hu0, by linarith⟩ ⟨zero_le_one, le_rfl⟩ huv hv
      have h1 := hg.slope1 (1 - v) (by linarith) (by linarith)
      rw [show (1 : ℝ) - (1 - v) = v by ring] at h1
      rw [div_le_div_iff₀ (by linarith) (by linarith)] at hm
      nlinarith
    · have := hg.slope1 (1 - u) (by linarith) (by linarith)
      rw [show (1 : ℝ) - (1 - u) = u by ring] at this
      linarith

lemma kernel_lip {g : ℝ → ℝ} {σ : ℝ} (hg : Kernel g σ) {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : |g u - g v| ≤ σ * |u - v| := by
  rcases lt_trichotomy u v with h | rfl | h
  · obtain ⟨h1, h2⟩ := kernel_slope_bounds hg hu0 h hv1
    rw [abs_sub_comm, abs_of_neg (by linarith : u - v < 0), abs_le]
    constructor <;> linarith
  · simp
  · obtain ⟨h1, h2⟩ := kernel_slope_bounds hg hv0 h hu1
    rw [abs_of_pos (by linarith : 0 < u - v), abs_le]
    constructor <;> linarith

/-! ## Grid interpolation by corner kernels -/

section Grid

variable (g : ℝ → ℝ) (N : ℕ)

/-- `Σ_{j=1}^{k} F j`. -/
def sumTo (F : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => sumTo F k + F (k + 1)

noncomputable def gv (i : ℕ) : ℝ := g ((i : ℝ) / N)
noncomputable def dd (j : ℕ) : ℝ := (N : ℝ) * (gv g N j - gv g N (j - 1))
noncomputable def aa (j : ℕ) : ℝ := dd g N (j + 1) - dd g N j

/-- Corner data `(a_j, j/N)` for `j = 1..k`. -/
noncomputable def cl : ℕ → List (ℝ × ℝ)
  | 0 => []
  | k + 1 => (aa g N (k + 1), ((k + 1 : ℕ) : ℝ) / N) :: cl k

variable {g N}

lemma dd_div (hN : 0 < N) (j : ℕ) (_hj : 1 ≤ j) : dd g N j / N = gv g N j - gv g N (j - 1) := by
  have : (N : ℝ) ≠ 0 := by positivity
  simp only [dd]; field_simp

lemma sumTo_dd (_hN : 0 < N) (k : ℕ) : sumTo (dd g N) k = N * (gv g N k - gv g N 0) := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih =>
    simp only [sumTo, ih, dd, Nat.add_sub_cancel]
    ring

/-- Summation by parts for the linear part. -/
lemma sumTo_P (hN : 0 < N) (k : ℕ) :
    sumTo (fun j => aa g N j * ((j : ℝ) / N - 1)) k
      = ((k : ℝ) / N - 1) * dd g N (k + 1) + dd g N 1 - (gv g N k - gv g N 0) := by
  have hNr : (N : ℝ) ≠ 0 := by positivity
  induction k with
  | zero => simp [sumTo]
  | succ k ih =>
    rw [sumTo, ih]
    have ha : aa g N (k + 1) = dd g N (k + 1 + 1) - dd g N (k + 1) := rfl
    rw [ha]
    have hd : dd g N (k + 1) = N * (gv g N (k + 1) - gv g N k) := by
      simp only [dd, Nat.add_sub_cancel]
    rw [hd]
    push_cast
    field_simp
    ring

/-- The ramp part, before reaching `i`. -/
lemma sumTo_R_le (hN : 0 < N) (i k : ℕ) (hk : k ≤ i) :
    sumTo (fun j => aa g N j * max (((i : ℝ) - j) / N) 0) k
      = (((i : ℝ) - k) / N) * dd g N (k + 1) - ((i : ℝ) / N) * dd g N 1 + (gv g N k - gv g N 0) := by
  have hNr : (N : ℝ) ≠ 0 := by positivity
  have hNp : (0 : ℝ) < N := by positivity
  induction k with
  | zero => simp [sumTo]
  | succ k ih =>
    have ih' := ih (by omega)
    rw [sumTo, ih']
    have ha : aa g N (k + 1) = dd g N (k + 1 + 1) - dd g N (k + 1) := rfl
    rw [ha]
    have hmax : max (((i : ℝ) - ((k + 1 : ℕ) : ℝ)) / N) 0 = ((i : ℝ) - ((k + 1 : ℕ) : ℝ)) / N := by
      apply max_eq_left
      apply div_nonneg _ hNp.le
      have : ((k + 1 : ℕ) : ℝ) ≤ i := by exact_mod_cast hk
      linarith
    rw [hmax]
    have hd : dd g N (k + 1) = N * (gv g N (k + 1) - gv g N k) := by
      simp only [dd, Nat.add_sub_cancel]
    rw [hd]
    push_cast
    field_simp
    ring

lemma sumTo_R_ge (i k : ℕ) (hk : i ≤ k) :
    sumTo (fun j => aa g N j * max (((i : ℝ) - j) / N) 0) k
      = sumTo (fun j => aa g N j * max (((i : ℝ) - j) / N) 0) i := by
  induction k with
  | zero =>
    have : i = 0 := by omega
    subst this; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk with h | h
    · rw [h]
    · have ih' := ih (by omega)
      simp only [sumTo, ih']
      have : max (((i : ℝ) - ((k + 1 : ℕ) : ℝ)) / N) 0 = 0 := by
        apply max_eq_right
        apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
        have : (i : ℝ) ≤ k := by exact_mod_cast (by omega : i ≤ k)
        push_cast; linarith
      rw [this, mul_zero, add_zero]

/-- `κ_s(u) − κ_s(0) = u(s − 1) + max(u − s, 0)` on `[0,1]`. -/
lemma corner_sub_zero {s u : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    corner s u - corner s 0 = u * (s - 1) + max (u - s) 0 := by
  rw [corner_eq_on hs0 hs1 h0 h1, corner_zero hs0 hs1]
  rcases le_total u s with h | h
  · rw [max_eq_left (by nlinarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by nlinarith), max_eq_left (by linarith)]; ring

lemma pqK_zero_cl (k : ℕ) (u : ℝ) :
    pqK 0 (cl g N k) u = sumTo (fun j => aa g N j * corner ((j : ℝ) / N) u) k := by
  induction k with
  | zero => simp [cl, pqK, sumTo]
  | succ k ih => simp only [cl, pqK, sumTo, ih]

lemma sumTo_sub (F G : ℕ → ℝ) (k : ℕ) : sumTo F k - sumTo G k = sumTo (fun j => F j - G j) k := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih => simp only [sumTo]; linarith

lemma sumTo_congr {F G : ℕ → ℝ} (k : ℕ) (h : ∀ j, 1 ≤ j → j ≤ k → F j = G j) :
    sumTo F k = sumTo G k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumTo]
    rw [ih (fun j h1 h2 => h j h1 (by omega)), h (k + 1) (by omega) le_rfl]

lemma sumTo_add (F G : ℕ → ℝ) (k : ℕ) : sumTo (fun j => F j + G j) k = sumTo F k + sumTo G k := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih => simp only [sumTo, ih]; ring

lemma sumTo_mul_const (F : ℕ → ℝ) (c : ℝ) (k : ℕ) : sumTo (fun j => c * F j) k = c * sumTo F k := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih => simp only [sumTo, ih]; ring

/-- **Interpolation.** For `i ≤ N` the corner combination agrees with `g` at `i/N`,
up to the constant `g 0 − pqK 0 L 0`. -/
lemma interp_eq (hN : 0 < N) (hper : g 1 = g 0) (i : ℕ) (hi : i ≤ N) :
    pqK 0 (cl g N (N - 1)) ((i : ℝ) / N) - pqK 0 (cl g N (N - 1)) 0 = g ((i : ℝ) / N) - g 0 := by
  have hNp : (0 : ℝ) < N := by positivity
  have hNr : (N : ℝ) ≠ 0 := ne_of_gt hNp
  rw [pqK_zero_cl, pqK_zero_cl, sumTo_sub]
  have hu0 : (0 : ℝ) ≤ (i : ℝ) / N := by positivity
  have hu1 : (i : ℝ) / N ≤ 1 := by
    rw [div_le_one hNp]; exact_mod_cast hi
  -- rewrite each term with `corner_sub_zero`
  have hterm : ∀ j, 1 ≤ j → j ≤ N - 1 →
      aa g N j * corner ((j : ℝ) / N) ((i : ℝ) / N) - aa g N j * corner ((j : ℝ) / N) 0
        = ((i : ℝ) / N) * (aa g N j * ((j : ℝ) / N - 1))
          + aa g N j * max (((i : ℝ) - j) / N) 0 := by
    intro j hj1 hj2
    have hs0 : (0 : ℝ) ≤ (j : ℝ) / N := by positivity
    have hs1 : (j : ℝ) / N ≤ 1 := by
      rw [div_le_one hNp]; exact_mod_cast (by omega : j ≤ N)
    rw [← mul_sub, corner_sub_zero hs0 hs1 hu0 hu1]
    have : (i : ℝ) / N - (j : ℝ) / N = ((i : ℝ) - j) / N := by ring
    rw [this]; ring
  rw [sumTo_congr (N - 1) hterm, sumTo_add, sumTo_mul_const, sumTo_P hN]
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hNsucc : N - 1 + 1 = N := by omega
  rw [hNsucc]
  -- the ramp part
  have hR : sumTo (fun j => aa g N j * max (((i : ℝ) - j) / N) 0) (N - 1)
      = gv g N i - gv g N 0 - ((i : ℝ) / N) * dd g N 1 := by
    rcases Nat.lt_or_ge i N with hiN | hiN
    · rw [sumTo_R_ge i (N - 1) (by omega), sumTo_R_le hN i i le_rfl, sub_self, zero_div,
        zero_mul]
      ring
    · have : i = N := by omega
      subst this
      rw [sumTo_R_le hN i (i - 1) (by omega)]
      have hi1 : i - 1 + 1 = i := by omega
      rw [hi1]
      have hc : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hc]
      have hd : dd g i i = i * (gv g i i - gv g i (i - 1)) := rfl
      rw [hd]
      field_simp
      ring
  rw [hR]
  have hgN : gv g N N = gv g N 0 := by
    simp only [gv, div_self hNr]; simp [hper]
  have hdN : dd g N N = N * (gv g N N - gv g N (N - 1)) := rfl
  rw [hdN, hgN, hN1]
  simp only [gv, Nat.cast_zero, zero_div]
  field_simp
  ring

end Grid

/-! ## Properties of the corner data -/

section Data

variable {g : ℝ → ℝ} {σ : ℝ} {N : ℕ}

lemma aa_nonneg (hg : Kernel g σ) (hN : 0 < N) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ N - 1) :
    0 ≤ aa g N j := by
  have hNp : (0 : ℝ) < N := by positivity
  have hjr : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1]; simp
  have hjN : (j : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : j + 1 ≤ N)
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hx : ((j : ℝ) - 1) / N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hNp.le, by rw [div_le_one hNp]; linarith⟩
  have hy : ((j : ℝ) + 1) / N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hNp.le, by rw [div_le_one hNp]; linarith⟩
  have hc := hg.convex.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at hc
  have hmid : 1 / 2 * (((j : ℝ) - 1) / N) + 1 / 2 * (((j : ℝ) + 1) / N) = (j : ℝ) / N := by
    field_simp; ring
  rw [hmid] at hc
  simp only [aa, dd, gv, Nat.add_sub_cancel, hjr]
  push_cast
  nlinarith

lemma adm_cl (hg : Kernel g σ) (hN : 0 < N) : ∀ k, k ≤ N - 1 → Adm (cl g N k)
  | 0, _ => trivial
  | k + 1, hk => by
    have hNp : (0 : ℝ) < N := by positivity
    refine ⟨aa_nonneg hg hN (k + 1) (by omega) hk, by positivity, ?_, adm_cl hg hN k (by omega)⟩
    rw [div_le_one hNp]; exact_mod_cast (by omega : k + 1 ≤ N)

lemma wsum_cl (k : ℕ) : wsum (cl g N k) = dd g N (k + 1) - dd g N 1 := by
  induction k with
  | zero => simp [cl, wsum]
  | succ k ih => simp only [cl, wsum, ih, aa]; ring

lemma abs_dd_le (hg : Kernel g σ) (hN : 0 < N) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ N) :
    |dd g N j| ≤ σ := by
  have hNp : (0 : ℝ) < N := by positivity
  have hjr : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1]; simp
  have hjN : (j : ℝ) ≤ N := by exact_mod_cast hj2
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hl := kernel_lip hg (u := (j : ℝ) / N) (v := ((j : ℝ) - 1) / N)
    (div_nonneg (by linarith) hNp.le) (by rw [div_le_one hNp]; linarith)
    (div_nonneg (by linarith) hNp.le) (by rw [div_le_one hNp]; linarith)
  have e : (j : ℝ) / N - ((j : ℝ) - 1) / N = 1 / N := by field_simp; ring
  rw [e, abs_of_pos (show (0 : ℝ) < 1 / N by positivity)] at hl
  simp only [dd, gv, hjr]
  rw [abs_mul, abs_of_pos hNp]
  calc (N : ℝ) * |g ((j : ℝ) / N) - g (((j : ℝ) - 1) / N)| ≤ N * (σ * (1 / N)) :=
        mul_le_mul_of_nonneg_left hl hNp.le
    _ = σ := by field_simp

lemma wsum_cl_le (hg : Kernel g σ) (hN : 0 < N) : wsum (cl g N (N - 1)) ≤ 2 * σ := by
  rw [wsum_cl, show N - 1 + 1 = N by omega]
  have h1 := abs_dd_le hg hN N (by omega) le_rfl
  have h2 := abs_dd_le hg hN 1 le_rfl (by omega)
  rw [abs_le] at h1 h2
  linarith

end Data

/-! ## Uniform approximation -/

lemma corner_lip {s u v : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : |corner s u - corner s v| ≤ |u - v| := by
  rw [corner_eq_on hs0 hs1 hu0 hu1, corner_eq_on hs0 hs1 hv0 hv1]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [show u * (s - 1) + (s - s ^ 2) / 2 - (v * (s - 1) + (s - s ^ 2) / 2) = (u - v) * (s - 1) by ring,
      abs_mul]
    have : |s - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (u - v)]
  · rw [show u * s - (s ^ 2 + s) / 2 - (v * s - (s ^ 2 + s) / 2) = (u - v) * s by ring, abs_mul]
    have : |s| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (u - v)]

lemma pqK_zero_lip : ∀ {L : List (ℝ × ℝ)}, Adm L → ∀ {u v : ℝ}, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
    |pqK 0 L u - pqK 0 L v| ≤ wsum L * |u - v|
  | [], _, u, v, _, _, _, _ => by simp [pqK, wsum]
  | (a, s) :: L, ⟨ha, hs0, hs1, hL⟩, u, v, hu0, hu1, hv0, hv1 => by
    have ih := pqK_zero_lip hL hu0 hu1 hv0 hv1
    have hc := corner_lip hs0 hs1 hu0 hu1 hv0 hv1
    simp only [pqK, wsum]
    calc |pqK 0 L u + a * corner s u - (pqK 0 L v + a * corner s v)|
        = |(pqK 0 L u - pqK 0 L v) + a * (corner s u - corner s v)| := by ring_nf
      _ ≤ |pqK 0 L u - pqK 0 L v| + |a * (corner s u - corner s v)| := abs_add_le _ _
      _ ≤ wsum L * |u - v| + a * |u - v| := by
          rw [abs_mul, abs_of_nonneg ha]
          nlinarith [mul_le_mul_of_nonneg_left hc ha]
      _ = (wsum L + a) * |u - v| := by ring

/-- The interpolant `I = pqK 0 L + (g 0 − pqK 0 L 0)` is within `3σ/N` of `g` everywhere. -/
lemma interp_close {g : ℝ → ℝ} {σ : ℝ} (hg : Kernel g σ) {N : ℕ} (hN : 0 < N) (v : ℝ) :
    |g v - (pqK 0 (cl g N (N - 1)) v + (g 0 - pqK 0 (cl g N (N - 1)) 0))| ≤ 3 * σ / N := by
  set L := cl g N (N - 1)
  have hAdm := adm_cl hg hN (N - 1) le_rfl
  have hw0 := wsum_nonneg hAdm
  have hw := wsum_cl_le hg hN
  have hNp : (0 : ℝ) < N := by positivity
  have hσ := hg.sigma_nonneg
  have hper : g 1 = g 0 := by simpa using hg.periodic 0
  have hKL := pqK_kernel (le_refl (0 : ℝ)) hAdm
  -- reduce to w = fract v ∈ [0,1)
  set w := Int.fract v
  have hw0' := Int.fract_nonneg v
  have hw1' := Int.fract_lt_one v
  have hfl := Int.fract_add_floor v
  have hgv : g v = g w := by
    rw [← hg.int_shift w ⌊v⌋, show w + (⌊v⌋ : ℝ) = v by simp only [w]; linarith]
  have hIv : pqK 0 L v = pqK 0 L w := by
    rw [← hKL.int_shift w ⌊v⌋, show w + (⌊v⌋ : ℝ) = v by simp only [w]; linarith]
  rw [hgv, hIv]
  -- grid point below w
  set i := ⌊w * N⌋₊
  have hi1 : (i : ℝ) ≤ w * N := Nat.floor_le (by positivity)
  have hi2 : w * N < i + 1 := Nat.lt_floor_add_one _
  have hiN : i ≤ N := by
    have : (i : ℝ) < N := by nlinarith
    exact_mod_cast this.le
  have hi0 : (0 : ℝ) ≤ (i : ℝ) / N := by positivity
  have hi1' : (i : ℝ) / N ≤ 1 := by rw [div_le_one hNp]; exact_mod_cast hiN
  have hdist : |w - (i : ℝ) / N| ≤ 1 / N := by
    have e : w - (i : ℝ) / N = (w * N - i) / N := by field_simp
    rw [e, abs_div, abs_of_pos hNp, div_le_div_iff_of_pos_right hNp, abs_le]
    constructor <;> linarith
  have hint := interp_eq hN hper i hiN
  have hlipI := pqK_zero_lip hAdm hw0' hw1'.le hi0 hi1'
  have hlipg := kernel_lip hg hw0' hw1'.le hi0 hi1'
  -- combine
  have e : g w - (pqK 0 L w + (g 0 - pqK 0 L 0))
      = (g w - g ((i : ℝ) / N)) - (pqK 0 L w - pqK 0 L ((i : ℝ) / N)) := by
    linarith
  rw [e]
  calc |(g w - g ((i : ℝ) / N)) - (pqK 0 L w - pqK 0 L ((i : ℝ) / N))|
      ≤ |g w - g ((i : ℝ) / N)| + |pqK 0 L w - pqK 0 L ((i : ℝ) / N)| := abs_sub _ _
    _ ≤ σ * |w - (i : ℝ) / N| + wsum L * |w - (i : ℝ) / N| := add_le_add hlipg hlipI
    _ ≤ σ * (1 / N) + 2 * σ * (1 / N) := by
        have h1 := mul_le_mul_of_nonneg_left hdist hσ
        have h2 : wsum L * |w - (i : ℝ) / N| ≤ 2 * σ * (1 / N) :=
          mul_le_mul hw hdist (abs_nonneg _) (by linarith)
        linarith
    _ = 3 * σ / N := by ring

lemma pot_close {g I : ℝ → ℝ} {ε C : ℝ} (h : ∀ v, |g v - (I v + C)| ≤ ε) (xs : List ℝ) (t : ℝ) :
    |pot g xs t - (pot I xs t + xs.length * C)| ≤ xs.length * ε := by
  induction xs with
  | nil => simp [pot_nil]
  | cons x xs ih =>
    simp only [pot_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have := h (t - x)
    calc |g (t - x) + pot g xs t - (I (t - x) + pot I xs t + ((xs.length : ℝ) + 1) * C)|
        = |(g (t - x) - (I (t - x) + C)) + (pot g xs t - (pot I xs t + xs.length * C))| := by
          ring_nf
      _ ≤ |g (t - x) - (I (t - x) + C)| + |pot g xs t - (pot I xs t + xs.length * C)| :=
          abs_add_le _ _
      _ ≤ ε + xs.length * ε := add_le_add this ih
      _ = ((xs.length : ℝ) + 1) * ε := by ring

/-! ## The contraction inequality for a general convex kernel -/

/-- For a (K) kernel `g` and `M ≥ sup ΔQ`: `Δ(−pot_g)(t) ≥ 2σ(ΔQ(t) − M)`. -/
lemma slope_g_ge {g : ℝ → ℝ} {σ : ℝ} (hg : Kernel g σ) (xs : List ℝ) {h M : ℝ} (hh : 0 < h)
    (hM : ∀ s, dslope (Qp xs) h s ≤ M) (t : ℝ) :
    2 * σ * (dslope (Qp xs) h t - M) ≤ dslope (fun u => -pot g xs u) h t := by
  have hσ := hg.sigma_nonneg
  set n : ℝ := (xs.length : ℝ)
  have hn : 0 ≤ n := by positivity
  have key : ∀ N : ℕ, 0 < N →
      2 * σ * (dslope (Qp xs) h t - M) - 6 * n * σ / (N * h) ≤ dslope (fun u => -pot g xs u) h t := by
    intro N hN
    set L := cl g N (N - 1)
    have hAdm := adm_cl hg hN (N - 1) le_rfl
    have hw0 := wsum_nonneg hAdm
    have hw := wsum_cl_le hg hN
    have hNp : (0 : ℝ) < N := by positivity
    set C := g 0 - pqK 0 L 0
    have hcl := pot_close (I := pqK 0 L) (C := C) (interp_close hg hN) xs
    have h1 := hcl (t + h)
    have h2 := hcl t
    rw [abs_le] at h1 h2
    -- the discrete slope of the interpolant
    have hrep : dslope (fun u => -pot (pqK 0 L) xs u) h t
        = wsum L * dslope (Qp xs) h t - (shiftSum xs L (t + h) - shiftSum xs L t) / h := by
      simp only [dslope, negpot_pqK 0 xs L]
      field_simp; ring
    have hsh := shiftSum_dslope_le xs h M hh hM hAdm t
    have hI : wsum L * (dslope (Qp xs) h t - M) ≤ dslope (fun u => -pot (pqK 0 L) xs u) h t := by
      rw [hrep]; nlinarith
    have hneg : dslope (Qp xs) h t - M ≤ 0 := by linarith [hM t]
    have hI2 : 2 * σ * (dslope (Qp xs) h t - M) ≤ wsum L * (dslope (Qp xs) h t - M) := by
      nlinarith
    -- compare discrete slopes of g and the interpolant
    have hcmp : dslope (fun u => -pot (pqK 0 L) xs u) h t - 6 * n * σ / (N * h)
        ≤ dslope (fun u => -pot g xs u) h t := by
      simp only [dslope]
      have e : 6 * n * σ / (N * h) = (2 * (n * (3 * σ / N))) / h := by field_simp; ring
      rw [e, div_sub_div_same, div_le_div_iff_of_pos_right hh]
      linarith
    linarith
  by_contra hcon
  push Not at hcon
  set δ := 2 * σ * (dslope (Qp xs) h t - M) - dslope (fun u => -pot g xs u) h t
  have hδ : 0 < δ := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (6 * n * σ / (h * δ))
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast this
  have hk := key N hN0
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN0
  have : 6 * n * σ / (N * h) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hN
    nlinarith
  linarith

/-- The symmetric inequality: `Δ(−pot_g)(t) ≤ 2σ(ΔQ(t) − M')` for `M' ≤ inf ΔQ`. -/
lemma slope_g_le {g : ℝ → ℝ} {σ : ℝ} (hg : Kernel g σ) (xs : List ℝ) {h M : ℝ} (hh : 0 < h)
    (hM : ∀ s, M ≤ dslope (Qp xs) h s) (t : ℝ) :
    dslope (fun u => -pot g xs u) h t ≤ 2 * σ * (dslope (Qp xs) h t - M) := by
  have hσ := hg.sigma_nonneg
  set n : ℝ := (xs.length : ℝ)
  have hn : 0 ≤ n := by positivity
  have key : ∀ N : ℕ, 0 < N →
      dslope (fun u => -pot g xs u) h t ≤ 2 * σ * (dslope (Qp xs) h t - M) + 6 * n * σ / (N * h) := by
    intro N hN
    set L := cl g N (N - 1)
    have hAdm := adm_cl hg hN (N - 1) le_rfl
    have hw0 := wsum_nonneg hAdm
    have hw := wsum_cl_le hg hN
    have hNp : (0 : ℝ) < N := by positivity
    set C := g 0 - pqK 0 L 0
    have hcl := pot_close (I := pqK 0 L) (C := C) (interp_close hg hN) xs
    have h1 := hcl (t + h)
    have h2 := hcl t
    rw [abs_le] at h1 h2
    have hrep : dslope (fun u => -pot (pqK 0 L) xs u) h t
        = wsum L * dslope (Qp xs) h t - (shiftSum xs L (t + h) - shiftSum xs L t) / h := by
      simp only [dslope, negpot_pqK 0 xs L]
      field_simp; ring
    have hsh := shiftSum_dslope_ge xs h M hh hM hAdm t
    have hI : dslope (fun u => -pot (pqK 0 L) xs u) h t ≤ wsum L * (dslope (Qp xs) h t - M) := by
      rw [hrep]; nlinarith
    have hpos : 0 ≤ dslope (Qp xs) h t - M := by linarith [hM t]
    have hI2 : wsum L * (dslope (Qp xs) h t - M) ≤ 2 * σ * (dslope (Qp xs) h t - M) := by
      nlinarith
    have hcmp : dslope (fun u => -pot g xs u) h t
        ≤ dslope (fun u => -pot (pqK 0 L) xs u) h t + 6 * n * σ / (N * h) := by
      simp only [dslope]
      have e : 6 * n * σ / (N * h) = (2 * (n * (3 * σ / N))) / h := by field_simp; ring
      rw [e, ← add_div, div_le_div_iff_of_pos_right hh]
      linarith
    linarith
  by_contra hcon
  push Not at hcon
  set δ := dslope (fun u => -pot g xs u) h t - 2 * σ * (dslope (Qp xs) h t - M)
  have hδ : 0 < δ := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (6 * n * σ / (h * δ))
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast this
  have hk := key N hN0
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN0
  have : 6 * n * σ / (N * h) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hN
    nlinarith
  linarith

/-! ## Main theorem -/

lemma B2_le_zero_val {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : B2 w ≤ B2 0 := by
  rw [B2_eq_on h0 h1, B2_eq_on le_rfl zero_le_one]; nlinarith

lemma uc_kernel_g {f : ℝ → ℝ} {σ c : ℝ} (hf : Kernel f σ) (hc : 0 ≤ c)
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun u => f u - c / 2 * B2 u)) :
    Kernel (fun u => f u - c / 2 * B2 u) σ where
  periodic := by intro u; simp only [hf.periodic, B2_add_one]
  convex := hconv
  slope0 := by
    intro w h0 h1
    have := hf.slope0 w h0 h1
    have hb := B2_le_zero_val h0 h1
    nlinarith
  slope1 := by
    intro w h0 h1
    have := hf.slope1 w h0 h1
    have hb := B2_le_zero_val (w := 1 - w) (by linarith) (by linarith)
    nlinarith

/-- **Logarithmic discrepancy for uniformly convex kernels.** Let `f` satisfy (K) with `σ`, and let
`f − (c/2) B₂` be convex on `[0,1]` for some `c > 0` (for `f` twice differentiable on `(0,1)`:
`f'' ≥ c`). For every greedy `f`-sequence started from an arbitrary list of `m` points and every
`n ≤ 2^J`, every arc `(α, α+ℓ]` contains `nℓ ± 2((2σ(m+2)(1 + J/2) + 2σ(1 + m/2))/c + 1/4)` of
the points. -/
theorem uc_arc_discrepancy {f : ℝ → ℝ} {σ c : ℝ} (hf : Kernel f σ) (hc : 0 < c)
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun u => f u - c / 2 * B2 u))
    {init xs : List ℝ} (hxs : GreedyFrom f init xs) (J : ℕ)
    (hn : (xs.length : ℝ) ≤ 2 ^ J) (α ℓ : ℝ) (h0 : 0 ≤ ℓ) (h1 : ℓ < 1) :
    |(arcCount xs α ℓ : ℝ) - xs.length * ℓ| ≤
      2 * ((2 * σ * (init.length + 2) * (1 + J / 2) + 2 * (σ * (1 + init.length / 2))) / c
        + 1 / 4) := by
  have hσ0 : 0 ≤ σ := hf.sigma_nonneg
  set g : ℝ → ℝ := fun u => f u - c / 2 * B2 u with hgdef
  have hg : Kernel g σ := uc_kernel_g hf hc.le hconv
  set m : ℝ := (init.length : ℝ)
  set n : ℝ := (xs.length : ℝ)
  set Qf : ℝ → ℝ := fun u => -pot f xs u
  set h : ℝ := 1 / 2 ^ (J + 1) with hh
  have hpos : 0 < h := by positivity
  have hhalf : h ≤ 1 / 2 := half_scale J
  have hJ : (1 / 2 : ℝ) = 2 ^ J * h := by rw [hh, pow_succ]; field_simp
  have hJ' : 1 - (1 / 2 : ℝ) = 2 ^ J * h := by rw [← hJ]; norm_num
  have hnh := two_pow_bound J hn
  rw [← hh] at hnh
  set c' : ℝ := 2 * σ * (m + 2)
  set osc : ℝ := σ * (1 + m / 2)
  -- the split `−pot_f = c Q + (−pot_g)`
  have hsplit : ∀ u, Qf u = c * Qp xs u + -pot g xs u := by
    intro u
    have hf_eq : f = fun u => c / 2 * B2 u + g u := by funext u; simp only [g]; ring
    have := pot_add (fun u => c / 2 * B2 u) g xs u
    have h2 := pot_smul B2 (c / 2) xs u
    simp only [Qf, Qp]
    rw [hf_eq, this, h2]; ring
  have hds : ∀ t, dslope Qf h t = c * dslope (Qp xs) h t + dslope (fun u => -pot g xs u) h t := by
    intro t; simp only [dslope, hsplit]; field_simp; ring
  -- second differences and oscillation of Q_f
  have hSD : ∀ τ, SecondDiffBoundCE (fun u => Qf (u + τ)) c' 0 := by
    intro τ t k hk hk0 hk1
    have hm0 : (0 : ℝ) ≤ m := by positivity
    rcases hk.eq_or_lt with rfl | hkpos
    · simp only [add_zero, sub_zero, mul_zero]; linarith
    have hcg := circle_chord hf hxs (t - k + τ) (t + τ) (t + k + τ)
      (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [chordGap] at hcg
    have e1 : t + k + τ - (t + τ) = k := by ring
    have e2 : t + τ - (t - k + τ) = k := by ring
    have e3 : t + k + τ - (t - k + τ) = 2 * k := by ring
    rw [e1, e2, e3, Real.sqrt_mul_self hkpos.le] at hcg
    have key : (k * -pot f xs (t - k + τ) + k * -pot f xs (t + k + τ)) / (2 * k)
        = (-pot f xs (t - k + τ) + -pot f xs (t + k + τ)) / 2 := by field_simp
    rw [key] at hcg
    simp only [Qf]
    nlinarith
  have hosc : ∀ u v, Qf u - Qf v ≤ osc := by
    intro u v
    have := circle_osc hf hxs u v
    simp only [Qf, osc]; nlinarith
  set Λ : ℝ := c' * (1 + J / 2) + 2 * osc with hΛdef
  have hΛ : ∀ τ, |dslope Qf h τ| ≤ Λ := by
    intro τ
    rw [abs_le]
    constructor
    · set G : ℝ → ℝ := fun u => Qf (u + (τ + h - 1 / 2))
      have hbase : G (1 / 2) - G (1 / 2 - h) ≤ h * (-(-dslope Qf h τ + 1 / 2) + 1 / 2) := by
        simp only [G, dslope]
        rw [show (1 / 2 : ℝ) + (τ + h - 1 / 2) = τ + h by ring,
          show 1 / 2 - h + (τ + h - 1 / 2) = τ by ring]
        field_simp; linarith
      have hd := dyadic_right_E G c' 0 (hSD _) (1 / 2) h _ J hpos hJ' (by linarith) hbase
      have ho := hosc (τ + h) (τ + h + 1 / 2)
      simp only [G] at hd
      rw [show (1 : ℝ) + (τ + h - 1 / 2) = τ + h + 1 / 2 by ring,
        show (1 / 2 : ℝ) + (τ + h - 1 / 2) = τ + h by ring, zero_mul, add_zero] at hd
      nlinarith [hΛdef]
    · set G : ℝ → ℝ := fun u => Qf (u + (τ - 1 / 2))
      have hbase : h * ((dslope Qf h τ + 1 / 2) - 1 / 2) ≤ G (1 / 2 + h) - G (1 / 2) := by
        simp only [G, dslope]
        rw [show 1 / 2 + h + (τ - 1 / 2) = τ + h by ring,
          show (1 / 2 : ℝ) + (τ - 1 / 2) = τ by ring]
        field_simp; linarith
      have hd := dyadic_left_E G c' 0 (hSD _) (1 / 2) h _ J hpos hJ (by linarith) hbase
      have ho := hosc τ (τ - 1 / 2)
      simp only [G] at hd
      rw [show (1 / 2 : ℝ) + (τ - 1 / 2) = τ by ring,
        show (0 : ℝ) + (τ - 1 / 2) = τ - 1 / 2 by ring, zero_mul, sub_zero] at hd
      nlinarith [hΛdef]
  -- contraction to the slopes of Q
  have hQb : ∀ u v, Qp xs u - Qp xs v ≤ (1 + n / 2) / 2 := by
    intro u v
    have := Qp_osc (init := xs) (xs := xs) GreedyFrom.base v u
    linarith
  have hbdd : BddAbove (Set.range (dslope (Qp xs) h)) := by
    refine ⟨(1 + n / 2) / 2 / h, ?_⟩
    rintro _ ⟨u, rfl⟩
    simp only [dslope]
    exact div_le_div_of_nonneg_right (hQb _ _) hpos.le
  have hbddB : BddBelow (Set.range (dslope (Qp xs) h)) := by
    refine ⟨-((1 + n / 2) / 2 / h), ?_⟩
    rintro _ ⟨u, rfl⟩
    simp only [dslope]
    have := div_le_div_of_nonneg_right
      (show -((1 + n / 2) / 2) ≤ Qp xs (u + h) - Qp xs u by linarith [hQb u (u + h)]) hpos.le
    rwa [neg_div] at this
  set M := sSup (Set.range (dslope (Qp xs) h))
  set N := sInf (Set.range (dslope (Qp xs) h))
  have hM : ∀ s, dslope (Qp xs) h s ≤ M := fun s => le_csSup hbdd ⟨s, rfl⟩
  have hN : ∀ s, N ≤ dslope (Qp xs) h s := fun s => csInf_le hbddB ⟨s, rfl⟩
  have hA : 0 < c + 2 * σ := by linarith
  have hup : M ≤ Λ / c := by
    by_contra hcon0; push Not at hcon0
    have hcon : Λ < M * c := by
      have := mul_lt_mul_of_pos_right hcon0 hc
      rwa [div_mul_cancel₀ _ (ne_of_gt hc)] at this
    have hgap : 0 < (M * c - Λ) / (c + 2 * σ) := div_pos (by linarith) hA
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
      (show M - (M * c - Λ) / (c + 2 * σ) < M by linarith)
    have h1 := (abs_le.mp (hΛ u)).2
    rw [hds u] at h1
    have h2 := slope_g_ge hg xs hpos hM u
    have h3 : (c + 2 * σ) * (M - (M * c - Λ) / (c + 2 * σ)) < (c + 2 * σ) * dslope (Qp xs) h u :=
      mul_lt_mul_of_pos_left hu hA
    have h4 : (c + 2 * σ) * (M - (M * c - Λ) / (c + 2 * σ)) = (c + 2 * σ) * M - (M * c - Λ) := by
      rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hA)]
    nlinarith
  have hlo : -(Λ / c) ≤ N := by
    by_contra hcon0; push Not at hcon0
    have hcon : Λ < -N * c := by
      have := mul_lt_mul_of_pos_right hcon0 hc
      rw [neg_mul, div_mul_cancel₀ _ (ne_of_gt hc)] at this
      linarith
    have hgap : 0 < (-N * c - Λ) / (c + 2 * σ) := div_pos (by linarith) hA
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
      (show N < N + (-N * c - Λ) / (c + 2 * σ) by linarith)
    have h1 := (abs_le.mp (hΛ u)).1
    rw [hds u] at h1
    have h2 := slope_g_le hg xs hpos hN u
    have h3 : (c + 2 * σ) * dslope (Qp xs) h u < (c + 2 * σ) * (N + (-N * c - Λ) / (c + 2 * σ)) :=
      mul_lt_mul_of_pos_left hu hA
    have h4 : (c + 2 * σ) * (N + (-N * c - Λ) / (c + 2 * σ)) = (c + 2 * σ) * N + (-N * c - Λ) := by
      rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hA)]
    nlinarith
  have hQ : ∀ t, |dslope (Qp xs) h t| ≤ Λ / c := by
    intro t; rw [abs_le]; exact ⟨by linarith [hN t], by linarith [hM t]⟩
  -- from discrete slopes to K⁺ and K⁻
  have hKp : ∀ t, Kp xs t ≤ Λ / c + n * h / 2 := by
    intro t
    have hr := Qp_right xs t h hpos.le (by linarith)
    have := (abs_le.mp (hQ t)).2
    simp only [dslope] at this
    rw [div_le_iff₀ hpos] at this
    have : h * Kp xs t ≤ h * (Λ / c + n * h / 2) := by nlinarith
    exact le_of_mul_le_mul_left this hpos
  have hKm : ∀ t, -(Λ / c + n * h / 2) ≤ Km xs t := by
    intro t
    have hl := Qp_left xs t h hpos.le (by linarith)
    have := (abs_le.mp (hQ (t - h))).1
    simp only [dslope, sub_add_cancel] at this
    rw [le_div_iff₀ hpos] at this
    have : h * (-(Λ / c + n * h / 2)) ≤ h * Km xs t := by nlinarith
    exact le_of_mul_le_mul_left this hpos
  have hnh4 : n * h / 2 ≤ 1 / 4 := by linarith
  have B : ∀ t, |Kp xs t| ≤ Λ / c + 1 / 4 := by
    intro t
    rw [abs_le]
    exact ⟨by linarith [hKm t, Km_le_Kp xs t], by linarith [hKp t]⟩
  rw [← Kp_arc xs α ℓ h0 h1]
  have a := B (α + ℓ)
  have b := B α
  rw [abs_le] at a b ⊢
  constructor <;> linarith

end Circle
end GreedyDiscrepancy
