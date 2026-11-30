import GreedyDiscrepancy.CircleExtras

/-!
# Logarithmic discrepancy beyond `B₂`: piecewise quadratic kernels

A *corner kernel* is `κ_s(u) = (B₂(u) − B₂(u − s))/2` (`0 ≤ s ≤ 1`); on `[0,1]` it is the maximum
of two affine functions, with a convex corner at `s`, and it has a downward kink at `0`.
For `c > 0`, weights `a_j ≥ 0` and corners `s_j ∈ [0,1]`, the kernel

  `f = (c/2) B₂ + Σ_j a_j κ_{s_j}`

is piecewise quadratic with curvature `c` between finitely many convex corners. Every such `f`
satisfies (K) with `σ = c/2 + Σ a_j`.

Main result (`pq_arc_discrepancy`): every greedy `f`-sequence from an arbitrary initial list of `m`
points has arc discrepancy `O((m+1) log n)`, with an explicit constant. The proof writes
`Q_f = −pot_f = A·Q − Σ a_j Q(· − s_j)` with `Q = −pot_{B₂}/2` and `A = c + Σ a_j`. The dyadic
argument bounds the discrete slopes of `Q_f`, and a contraction argument, which uses that the
shifted terms are averaged with total weight `A − c`, transfers the bound to the discrete slopes of
`Q`, hence to arc counts.
-/

namespace GreedyDiscrepancy
namespace Circle

/-! ## Kernel closure properties -/

lemma Kernel.add {f g : ℝ → ℝ} {σ τ : ℝ} (hf : Kernel f σ) (hg : Kernel g τ) :
    Kernel (fun u => f u + g u) (σ + τ) where
  periodic := by intro u; simp [hf.periodic, hg.periodic]
  convex := hf.convex.add hg.convex
  slope0 := by
    intro w h0 h1; have := hf.slope0 w h0 h1; have := hg.slope0 w h0 h1; nlinarith
  slope1 := by
    intro w h0 h1; have := hf.slope1 w h0 h1; have := hg.slope1 w h0 h1; nlinarith

lemma Kernel.smul {f : ℝ → ℝ} {σ a : ℝ} (hf : Kernel f σ) (ha : 0 ≤ a) :
    Kernel (fun u => a * f u) (a * σ) where
  periodic := by intro u; simp [hf.periodic]
  convex := by
    have := hf.convex.smul ha
    simpa [smul_eq_mul] using this
  slope0 := by
    intro w h0 h1; have := mul_le_mul_of_nonneg_left (hf.slope0 w h0 h1) ha; nlinarith
  slope1 := by
    intro w h0 h1; have := mul_le_mul_of_nonneg_left (hf.slope1 w h0 h1) ha; nlinarith

lemma Kernel.zero : Kernel (fun _ => (0 : ℝ)) 0 where
  periodic := by intro u; rfl
  convex := convexOn_const 0 (convex_Icc 0 1)
  slope0 := by intro w _ _; simp
  slope1 := by intro w _ _; simp

/-! ## Corner kernels -/

/-- The corner kernel `κ_s = (B₂ − B₂(· − s))/2`. -/
noncomputable def corner (s u : ℝ) : ℝ := (B2 u - B2 (u - s)) / 2

lemma corner_eq_on {s u : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    corner s u = max (u * (s - 1) + (s - s ^ 2) / 2) (u * s - (s ^ 2 + s) / 2) := by
  unfold corner
  rw [B2_eq_on h0 h1]
  rcases lt_or_ge u s with h | h
  · have hb : B2 (u - s) = (u - s + 1) ^ 2 - (u - s + 1) + 1 / 6 := by
      rw [← B2_add_one, B2_eq_on (by linarith) (by linarith)]
    rw [hb, max_eq_left (by nlinarith)]; ring
  · have hb : B2 (u - s) = (u - s) ^ 2 - (u - s) + 1 / 6 := B2_eq_on (by linarith) (by linarith)
    rw [hb, max_eq_right (by nlinarith)]; ring

lemma corner_zero {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : corner s 0 = (s - s ^ 2) / 2 := by
  rw [corner_eq_on hs0 hs1 le_rfl zero_le_one, max_eq_left (by nlinarith)]; ring

lemma corner_kernel {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : Kernel (corner s) 1 where
  periodic := by
    intro u; unfold corner
    rw [B2_add_one, show u + 1 - s = (u - s) + 1 by ring, B2_add_one]
  convex := by
    have hc : ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
        (fun u => max (u * (s - 1) + (s - s ^ 2) / 2) (u * s - (s ^ 2 + s) / 2)) := by
      refine ⟨convex_Icc 0 1, ?_⟩
      intro a _ b _ p q hp hq hpq
      simp only [smul_eq_mul]
      have l1 := le_max_left (a * (s - 1) + (s - s ^ 2) / 2) (a * s - (s ^ 2 + s) / 2)
      have l2 := le_max_right (a * (s - 1) + (s - s ^ 2) / 2) (a * s - (s ^ 2 + s) / 2)
      have l3 := le_max_left (b * (s - 1) + (s - s ^ 2) / 2) (b * s - (s ^ 2 + s) / 2)
      have l4 := le_max_right (b * (s - 1) + (s - s ^ 2) / 2) (b * s - (s ^ 2 + s) / 2)
      refine max_le ?_ ?_
      · nlinarith [mul_le_mul_of_nonneg_left l1 hp, mul_le_mul_of_nonneg_left l3 hq]
      · nlinarith [mul_le_mul_of_nonneg_left l2 hp, mul_le_mul_of_nonneg_left l4 hq]
    refine hc.congr ?_
    intro u hu
    exact (corner_eq_on hs0 hs1 hu.1 hu.2).symm
  slope0 := by
    intro w h0 h1
    rw [corner_zero hs0 hs1, corner_eq_on hs0 hs1 h0 h1]
    have := le_max_left (w * (s - 1) + (s - s ^ 2) / 2) (w * s - (s ^ 2 + s) / 2)
    nlinarith [mul_nonneg h0 hs0]
  slope1 := by
    intro w h0 h1
    rw [corner_zero hs0 hs1, corner_eq_on hs0 hs1 (by linarith) (by linarith)]
    have := le_max_right ((1 - w) * (s - 1) + (s - s ^ 2) / 2) ((1 - w) * s - (s ^ 2 + s) / 2)
    nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - s)]

/-! ## Piecewise quadratic kernels -/

/-- `(c/2) B₂ + Σ a κ_s` for a list of pairs `(a, s)`. -/
noncomputable def pqK (c : ℝ) : List (ℝ × ℝ) → ℝ → ℝ
  | [] => fun u => c / 2 * B2 u
  | (a, s) :: L => fun u => pqK c L u + a * corner s u

/-- Total corner weight. -/
def wsum : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (a, _) :: L => wsum L + a

/-- Admissible corner data. -/
def Adm : List (ℝ × ℝ) → Prop
  | [] => True
  | (a, s) :: L => 0 ≤ a ∧ 0 ≤ s ∧ s ≤ 1 ∧ Adm L

lemma wsum_nonneg : ∀ {L : List (ℝ × ℝ)}, Adm L → 0 ≤ wsum L
  | [], _ => le_rfl
  | (a, _) :: L, ⟨ha, _, _, hL⟩ => by simp only [wsum]; have := wsum_nonneg hL; linarith

lemma pqK_kernel {c : ℝ} (hc : 0 ≤ c) :
    ∀ {L : List (ℝ × ℝ)}, Adm L → Kernel (pqK c L) (c / 2 + wsum L)
  | [], _ => by
    have := B2_kernel.smul (a := c / 2) (by linarith)
    simpa [pqK, wsum] using this
  | (a, s) :: L, ⟨ha, hs0, hs1, hL⟩ => by
    have h1 := pqK_kernel hc hL
    have h2 := (corner_kernel hs0 hs1).smul ha
    have := h1.add h2
    simp only [pqK, wsum]
    convert this using 1
    ring

lemma pot_smul (f : ℝ → ℝ) (a : ℝ) (xs : List ℝ) (t : ℝ) :
    pot (fun u => a * f u) xs t = a * pot f xs t := by
  induction xs with
  | nil => simp [pot_nil]
  | cons x xs ih => simp only [pot_cons, ih]; ring

lemma pot_add (f g : ℝ → ℝ) (xs : List ℝ) (t : ℝ) :
    pot (fun u => f u + g u) xs t = pot f xs t + pot g xs t := by
  induction xs with
  | nil => simp [pot_nil]
  | cons x xs ih => simp only [pot_cons, ih]; ring

lemma pot_corner (s : ℝ) (xs : List ℝ) (t : ℝ) :
    pot (corner s) xs t = -Qp xs t + Qp xs (t - s) := by
  induction xs with
  | nil => simp [pot_nil, Qp]
  | cons x xs ih =>
    simp only [pot_cons, Qp] at ih ⊢
    rw [ih]; unfold corner
    rw [show t - x - s = t - s - x by ring]; ring

/-- The weighted shifted sum `Σ a_j Q(t − s_j)`. -/
noncomputable def shiftSum (xs : List ℝ) : List (ℝ × ℝ) → ℝ → ℝ
  | [] => fun _ => 0
  | (a, s) :: L => fun t => shiftSum xs L t + a * Qp xs (t - s)

/-- `−pot_f = A Q − Σ a_j Q(· − s_j)`, `A = c + Σ a_j`. -/
lemma negpot_pqK (c : ℝ) (xs : List ℝ) :
    ∀ (L : List (ℝ × ℝ)) (t : ℝ),
      -pot (pqK c L) xs t = (c + wsum L) * Qp xs t - shiftSum xs L t
  | [], t => by
    have := pot_smul B2 (c / 2) xs t
    simp only [pqK, wsum, shiftSum] at this ⊢
    rw [this]; simp only [Qp]; ring
  | (a, s) :: L, t => by
    have ih := negpot_pqK c xs L t
    have h1 := pot_add (pqK c L) (fun u => a * corner s u) xs t
    have h2 := pot_smul (corner s) a xs t
    simp only [pqK, wsum, shiftSum] at h1 ⊢
    rw [h1, h2, pot_corner]
    linarith

/-! ## Discrete slopes and the contraction -/

/-- Discrete slope at scale `h`. -/
noncomputable def dslope (F : ℝ → ℝ) (h t : ℝ) : ℝ := (F (t + h) - F t) / h

lemma shiftSum_dslope_le (xs : List ℝ) (h M : ℝ) (hh : 0 < h)
    (hM : ∀ s, dslope (Qp xs) h s ≤ M) :
    ∀ {L : List (ℝ × ℝ)}, Adm L → ∀ t, (shiftSum xs L (t + h) - shiftSum xs L t) / h ≤ wsum L * M
  | [], _, t => by simp [shiftSum, wsum]
  | (a, s) :: L, ⟨ha, _, _, hL⟩, t => by
    have ih := shiftSum_dslope_le xs h M hh hM hL t
    have hs := hM (t - s)
    simp only [dslope] at hs
    simp only [shiftSum, wsum]
    rw [show t + h - s = t - s + h by ring]
    have e : (shiftSum xs L (t + h) + a * Qp xs (t - s + h) - (shiftSum xs L t + a * Qp xs (t - s))) / h
        = (shiftSum xs L (t + h) - shiftSum xs L t) / h + a * ((Qp xs (t - s + h) - Qp xs (t - s)) / h) := by
      field_simp; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hs ha]

lemma shiftSum_dslope_ge (xs : List ℝ) (h M : ℝ) (hh : 0 < h)
    (hM : ∀ s, M ≤ dslope (Qp xs) h s) :
    ∀ {L : List (ℝ × ℝ)}, Adm L → ∀ t, wsum L * M ≤ (shiftSum xs L (t + h) - shiftSum xs L t) / h
  | [], _, t => by simp [shiftSum, wsum]
  | (a, s) :: L, ⟨ha, _, _, hL⟩, t => by
    have ih := shiftSum_dslope_ge xs h M hh hM hL t
    have hs := hM (t - s)
    simp only [dslope] at hs
    simp only [shiftSum, wsum]
    rw [show t + h - s = t - s + h by ring]
    have e : (shiftSum xs L (t + h) + a * Qp xs (t - s + h) - (shiftSum xs L t + a * Qp xs (t - s))) / h
        = (shiftSum xs L (t + h) - shiftSum xs L t) / h + a * ((Qp xs (t - s + h) - Qp xs (t - s)) / h) := by
      field_simp; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hs ha]

/-- **Contraction.** If the discrete slopes of `Q_f = A Q − Σ a_j Q(· − s_j)` are bounded by `Λ`,
then those of `Q` are bounded by `Λ/c`. -/
lemma contraction {xs : List ℝ} {L : List (ℝ × ℝ)} (hL : Adm L) {c h Λ : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hΛ : ∀ t, |dslope (fun u => -pot (pqK c L) xs u) h t| ≤ Λ) (t : ℝ) :
    |dslope (Qp xs) h t| ≤ Λ / c := by
  have hw := wsum_nonneg hL
  set A := c + wsum L
  -- the discrete slope of Q_f in terms of that of Q
  have hrep : ∀ u, dslope (fun u => -pot (pqK c L) xs u) h u
      = A * dslope (Qp xs) h u - (shiftSum xs L (u + h) - shiftSum xs L u) / h := by
    intro u
    simp only [dslope, negpot_pqK c xs L]
    field_simp; ring
  -- a priori bound: Q is bounded, so its discrete slopes are bounded
  have hQb : ∀ u v, Qp xs u - Qp xs v ≤ (1 + (xs.length : ℝ) / 2) / 2 := by
    intro u v
    have := Qp_osc (init := xs) (xs := xs) GreedyFrom.base v u
    linarith
  have hbdd : BddAbove (Set.range (dslope (Qp xs) h)) := by
    refine ⟨(1 + (xs.length : ℝ) / 2) / 2 / h, ?_⟩
    rintro _ ⟨u, rfl⟩
    simp only [dslope]
    exact div_le_div_of_nonneg_right (hQb _ _) hh.le
  have hbddB : BddBelow (Set.range (dslope (Qp xs) h)) := by
    refine ⟨-((1 + (xs.length : ℝ) / 2) / 2 / h), ?_⟩
    rintro _ ⟨u, rfl⟩
    simp only [dslope]
    have := div_le_div_of_nonneg_right
      (show -((1 + (xs.length : ℝ) / 2) / 2) ≤ Qp xs (u + h) - Qp xs u by linarith [hQb u (u + h)])
      hh.le
    rwa [neg_div] at this
  set M := sSup (Set.range (dslope (Qp xs) h))
  set N := sInf (Set.range (dslope (Qp xs) h))
  have hM : ∀ s, dslope (Qp xs) h s ≤ M := fun s => le_csSup hbdd ⟨s, rfl⟩
  have hN : ∀ s, N ≤ dslope (Qp xs) h s := fun s => csInf_le hbddB ⟨s, rfl⟩
  -- upper bound: M ≤ Λ/c
  have hA0 : A ≠ 0 := by positivity
  have hup : M ≤ Λ / c := by
    by_contra hcon0; push Not at hcon0
    have hcon : Λ < M * c := by
      have := mul_lt_mul_of_pos_right hcon0 hc
      rwa [div_mul_cancel₀ _ (ne_of_gt hc)] at this
    -- pick u with dslope Q at u close to M
    have hgap : 0 < (M * c - Λ) / A := div_pos (by linarith) (by positivity)
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
      (show M - (M * c - Λ) / A < M by linarith)
    have h1 := hΛ u
    rw [hrep u, abs_le] at h1
    have h2 := shiftSum_dslope_le xs h M hh hM hL u
    have hA : A * (M - (M * c - Λ) / A) = A * M - (M * c - Λ) := by
      rw [mul_sub, mul_div_cancel₀ _ hA0]
    have h3 : A * (M - (M * c - Λ) / A) < A * dslope (Qp xs) h u :=
      mul_lt_mul_of_pos_left hu (by positivity)
    have hwM : wsum L * M = A * M - c * M := by simp only [A]; ring
    nlinarith
  have hlo : -(Λ / c) ≤ N := by
    by_contra hcon0; push Not at hcon0
    have hcon : Λ < -N * c := by
      have := mul_lt_mul_of_pos_right hcon0 hc
      rw [neg_mul, div_mul_cancel₀ _ (ne_of_gt hc)] at this
      linarith
    have hgap : 0 < (-N * c - Λ) / A := div_pos (by linarith) (by positivity)
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
      (show N < N + (-N * c - Λ) / A by linarith)
    have h1 := hΛ u
    rw [hrep u, abs_le] at h1
    have h2 := shiftSum_dslope_ge xs h N hh hN hL u
    have h3 : A * dslope (Qp xs) h u < A * (N + (-N * c - Λ) / A) :=
      mul_lt_mul_of_pos_left hu (by positivity)
    have hA : A * (N + (-N * c - Λ) / A) = A * N + (-N * c - Λ) := by
      rw [mul_add, mul_div_cancel₀ _ hA0]
    have hwN : wsum L * N = A * N - c * N := by simp only [A]; ring
    nlinarith
  rw [abs_le]
  exact ⟨by linarith [hN t], by linarith [hM t]⟩

/-! ## Main theorem -/

/-- **Logarithmic discrepancy for piecewise quadratic kernels.** Let `f = (c/2)B₂ + Σ a_j κ_{s_j}`
with `c > 0`, `a_j ≥ 0`, `s_j ∈ [0,1]`, and `σ = c/2 + Σ a_j`. For every greedy `f`-sequence started
from an arbitrary list of `m` points and every `n ≤ 2^J`, every arc `(α, α+ℓ]` contains
`nℓ ± 2((2σ(m+2)(1 + J/2) + 2σ(1 + m/2))/c + 1/4)` of the points. -/
theorem pq_arc_discrepancy {c : ℝ} (hc : 0 < c) {L : List (ℝ × ℝ)} (hL : Adm L)
    {init xs : List ℝ} (hxs : GreedyFrom (pqK c L) init xs) (J : ℕ)
    (hn : (xs.length : ℝ) ≤ 2 ^ J) (α ℓ : ℝ) (h0 : 0 ≤ ℓ) (h1 : ℓ < 1) :
    |(arcCount xs α ℓ : ℝ) - xs.length * ℓ| ≤
      2 * ((2 * (c / 2 + wsum L) * (init.length + 2) * (1 + J / 2)
        + 2 * ((c / 2 + wsum L) * (1 + init.length / 2))) / c + 1 / 4) := by
  have hK := pqK_kernel hc.le hL
  set σ := c / 2 + wsum L with hσ
  have hσ0 : 0 ≤ σ := hK.sigma_nonneg
  set m : ℝ := (init.length : ℝ)
  set n : ℝ := (xs.length : ℝ)
  set Qf : ℝ → ℝ := fun u => -pot (pqK c L) xs u
  set h : ℝ := 1 / 2 ^ (J + 1) with hh
  have hpos : 0 < h := by positivity
  have hhalf : h ≤ 1 / 2 := half_scale J
  have hJ : (1 / 2 : ℝ) = 2 ^ J * h := by rw [hh, pow_succ]; field_simp
  have hJ' : 1 - (1 / 2 : ℝ) = 2 ^ J * h := by rw [← hJ]; norm_num
  have hnh := two_pow_bound J hn
  rw [← hh] at hnh
  set c' : ℝ := 2 * σ * (m + 2)
  set osc : ℝ := σ * (1 + m / 2)
  -- second differences and oscillation of Q_f
  have hSD : ∀ τ, SecondDiffBoundCE (fun u => Qf (u + τ)) c' 0 := by
    intro τ t k hk hk0 hk1
    have hm0 : (0 : ℝ) ≤ m := by positivity
    rcases hk.eq_or_lt with rfl | hkpos
    · simp only [add_zero, sub_zero, mul_zero]; linarith
    have hcg := circle_chord hK hxs (t - k + τ) (t + τ) (t + k + τ)
      (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [chordGap] at hcg
    have e1 : t + k + τ - (t + τ) = k := by ring
    have e2 : t + τ - (t - k + τ) = k := by ring
    have e3 : t + k + τ - (t - k + τ) = 2 * k := by ring
    rw [e1, e2, e3, Real.sqrt_mul_self hkpos.le] at hcg
    have key : (k * -pot (pqK c L) xs (t - k + τ) + k * -pot (pqK c L) xs (t + k + τ)) / (2 * k)
        = (-pot (pqK c L) xs (t - k + τ) + -pot (pqK c L) xs (t + k + τ)) / 2 := by field_simp
    rw [key] at hcg
    simp only [Qf]
    nlinarith
  have hosc : ∀ u v, Qf u - Qf v ≤ osc := by
    intro u v
    have := circle_osc hK hxs u v
    simp only [Qf, osc]; nlinarith
  set Λ : ℝ := c' * (1 + J / 2) + 2 * osc with hΛdef
  -- discrete slopes of Q_f are bounded by Λ
  have hΛ : ∀ τ, |dslope Qf h τ| ≤ Λ := by
    intro τ
    rw [abs_le]
    constructor
    · -- deficit, via the right-hand dyadic lemma at the point τ + h
      set G : ℝ → ℝ := fun u => Qf (u + (τ + h - 1 / 2))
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
    · -- excess, via the left-hand dyadic lemma at τ
      set G : ℝ → ℝ := fun u => Qf (u + (τ - 1 / 2))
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
  have hQ := fun t => contraction hL hc hpos hΛ t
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
