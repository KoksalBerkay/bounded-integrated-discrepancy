import GreedyDiscrepancy.LowerBound
import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.Order.Round
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Greedy energy sequences on the circle with a convex kernel

Setting of Brown–Steinerberger (arXiv:1908.11228): `f : ℝ → ℝ` is `1`-periodic and
`x_{n+1}` minimises the potential `Σ_k f(x − x_k)` over the circle. We assume that `f` is
convex on `[0,1]` with one-sided slopes at `0` and `1` bounded by `σ`:

  `f 0 − σ w ≤ f w`, `f 0 − σ w ≤ f (1 − w)` for `w ∈ [0,1]`.

Examples: the Bernoulli kernel `B₂(u) = u² − u + 1/6` (`σ = 1`), the chordal distance
`−|2 sin πu|` (`σ = 2π`).

Main results:
* `circle_chord`: the negated potential `Q = −Σ f(· − x_k)` satisfies the chord invariant
  `Γ_Q(a,t,b) ≤ B (b−a) + 2σ √((t−a)(b−t))` on every arc `a ≤ t ≤ b ≤ a+1`, where `B = σ m / 2`
  for an arbitrary initial list of `m` points (and `B = 0` from the empty start).
* `circle_osc`: hence `pot t − pot s ≤ σ (1 + m/2)` for all `s, t` and all later lists.
-/

namespace GreedyDiscrepancy
namespace Circle

/-- The potential `Σ_{x ∈ xs} f (t − x)`. -/
noncomputable def pot (f : ℝ → ℝ) (xs : List ℝ) (t : ℝ) : ℝ := (xs.map fun x => f (t - x)).sum

/-- A greedy step: `x` minimises the potential of `xs` over `ℝ` (equivalently over the circle). -/
def IsStep (f : ℝ → ℝ) (xs : List ℝ) (x : ℝ) : Prop := ∀ u, pot f xs x ≤ pot f xs u

/-- Hypotheses on the kernel. -/
structure Kernel (f : ℝ → ℝ) (σ : ℝ) : Prop where
  periodic : ∀ u, f (u + 1) = f u
  convex : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f
  slope0 : ∀ w, 0 ≤ w → w ≤ 1 → f 0 - σ * w ≤ f w
  slope1 : ∀ w, 0 ≤ w → w ≤ 1 → f 0 - σ * w ≤ f (1 - w)

/-- Lists obtained from an initial list `init` by greedy steps (newest point first). -/
inductive GreedyFrom (f : ℝ → ℝ) (init : List ℝ) : List ℝ → Prop
  | base : GreedyFrom f init init
  | step {xs : List ℝ} {x : ℝ} : GreedyFrom f init xs → IsStep f xs x → GreedyFrom f init (x :: xs)

lemma pot_nil (f : ℝ → ℝ) (t : ℝ) : pot f [] t = 0 := by simp [pot]

lemma pot_cons (f : ℝ → ℝ) (x : ℝ) (xs : List ℝ) (t : ℝ) :
    pot f (x :: xs) t = f (t - x) + pot f xs t := by simp [pot]

section Kernel

variable {f : ℝ → ℝ} {σ : ℝ}

lemma Kernel.nat_shift (hf : Kernel f σ) (u : ℝ) (n : ℕ) : f (u + n) = f u := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [← add_assoc, hf.periodic, ih]

lemma Kernel.int_shift (hf : Kernel f σ) (u : ℝ) (k : ℤ) : f (u + k) = f u := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using hf.nat_shift u n
  · have := hf.nat_shift (u + -(n : ℝ)) n
    push_cast
    rw [show u + -(n : ℝ) + n = u by ring] at this
    exact this.symm

lemma Kernel.sigma_nonneg (hf : Kernel f σ) : 0 ≤ σ := by
  have h := hf.slope0 1 zero_le_one le_rfl
  have h1 : f 1 = f 0 := by simpa using hf.periodic 0
  linarith

lemma pot_int_shift (hf : Kernel f σ) (xs : List ℝ) (t : ℝ) (k : ℤ) :
    pot f xs (t + k) = pot f xs t := by
  unfold pot
  congr 1
  apply List.map_congr_left
  intro x _
  have := hf.int_shift (t - x) k
  rw [← this]; ring_nf

/-- Chord inequality for a convex function on `[0,1]`. -/
lemma convex_chord (hf : Kernel f σ) {a t b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b)
    (hb : b ≤ 1) (hab : a < b) :
    f t ≤ ((b - t) * f a + (t - a) * f b) / (b - a) := by
  have hL : 0 < b - a := by linarith
  set θ := (b - t) / (b - a) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hL.le
  have hθ1 : 0 ≤ 1 - θ := by
    rw [hθ, one_sub_div (ne_of_gt hL)]; exact div_nonneg (by linarith) hL.le
  have hsum : θ + (1 - θ) = 1 := by ring
  have key := hf.convex.2 (⟨ha, by linarith⟩ : a ∈ Set.Icc (0 : ℝ) 1)
    (⟨by linarith, hb⟩ : b ∈ Set.Icc (0 : ℝ) 1) hθ0 hθ1 hsum
  simp only [smul_eq_mul] at key
  have hpt : θ * a + (1 - θ) * b = t := by
    rw [hθ]; field_simp; ring
  rw [hpt] at key
  have hrhs : θ * f a + (1 - θ) * f b = ((b - t) * f a + (t - a) * f b) / (b - a) := by
    rw [hθ]; field_simp; ring
  linarith

/-- On an arc whose interior contains no lift of `x`, the term `−f(· − x)` is concave,
so its chord gap is `≤ 0`. -/
lemma chordGap_term_concave (hf : Kernel f σ) {a t b x : ℝ} (m : ℤ)
    (hm1 : (m : ℝ) ≤ a - x) (hm2 : b - x ≤ m + 1) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    chordGap (fun u => -f (u - x)) a t b ≤ 0 := by
  have e : ∀ u, f (u - x) = f (u - x - m) := by
    intro u; have := hf.int_shift (u - x - m) m; rw [← this]; ring_nf
  have hc := convex_chord hf (a := a - x - m) (t := t - x - m) (b := b - x - m)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hL : 0 < b - a := by linarith
  unfold chordGap
  simp only [e]
  have h1 : (b - x - ↑m) - (t - x - ↑m) = b - t := by ring
  have h2 : (t - x - ↑m) - (a - x - ↑m) = t - a := by ring
  have h3 : (b - x - ↑m) - (a - x - ↑m) = b - a := by ring
  rw [h1, h2, h3] at hc
  have : ((b - t) * -f (a - x - ↑m) + (t - a) * -f (b - x - ↑m)) / (b - a)
      = -(((b - t) * f (a - x - ↑m) + (t - a) * f (b - x - ↑m)) / (b - a)) := by ring
  rw [this]; linarith

/-- At the inserted point the term `−f(· − x)` has a kink of size `≤ 2σ`. -/
lemma chordGap_term_kink (hf : Kernel f σ) {a x b : ℝ} (hax : a < x) (hxb : x < b)
    (hb : b ≤ a + 1) :
    chordGap (fun u => -f (u - x)) a x b ≤ 2 * σ * ((x - a) * (b - x)) / (b - a) := by
  have hL : 0 < b - a := by linarith
  have hA : f 0 - σ * (x - a) ≤ f (a - x) := by
    have h := hf.slope1 (x - a) (by linarith) (by linarith)
    have hper : f (a - x) = f (1 - (x - a)) := by
      have := hf.periodic (a - x); rw [← this]; ring_nf
    rw [hper]; exact h
  have hB : f 0 - σ * (b - x) ≤ f (b - x) := hf.slope0 (b - x) (by linarith) (by linarith)
  unfold chordGap
  simp only [sub_self]
  rw [div_sub' (ne_of_gt hL), div_le_div_iff_of_pos_right hL]
  nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ b - x),
    mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ x - a)]

/-- A single term has chord gap at most `σ (b−a)/2` on any arc of length `≤ 1`. -/
lemma chordGap_term_le (hf : Kernel f σ) {a t b x : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (hab : a < b) (hb : b ≤ a + 1) :
    chordGap (fun u => -f (u - x)) a t b ≤ σ * (b - a) / 2 := by
  have hσ := hf.sigma_nonneg
  by_cases hin : ∃ k : ℤ, a < x + k ∧ x + k < b
  · obtain ⟨k, hk1, hk2⟩ := hin
    set y := x + (k : ℝ)
    have hfun : (fun u => -f (u - x)) = fun u => -f (u - y) := by
      funext u
      rw [show u - x = (u - y) + k by simp only [y]; ring, hf.int_shift]
    rw [hfun]
    have hkink := chordGap_term_kink hf hk1 hk2 hb
    have hL : 0 < b - a := by linarith
    have hkink' : chordGap (fun u => -f (u - y)) a y b ≤ σ * (b - a) / 2 := by
      refine hkink.trans ?_
      rw [div_le_iff₀ hL]
      nlinarith [mul_nonneg hσ (sq_nonneg (y - a - (b - y)))]
    rcases le_total t y with hty | hyt
    · rw [chordGap_split_left _ hk1 hk2]
      have h1 := chordGap_term_concave hf (a := a) (t := t) (b := y) (x := y) (-1)
        (by push_cast; linarith) (by push_cast; linarith) hat hty hk1
      have hfr : (t - a) / (y - a) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      have hfr0 : 0 ≤ (t - a) / (y - a) := div_nonneg (by linarith) (by linarith)
      have hpos : 0 ≤ σ * (b - a) / 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hkink' hfr0]
    · rw [chordGap_split_right _ hk1 hk2]
      have h1 := chordGap_term_concave hf (a := y) (t := t) (b := b) (x := y) 0
        (by push_cast; linarith) (by push_cast; linarith) hyt htb hk2
      have hfr : (b - t) / (b - y) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      have hfr0 : 0 ≤ (b - t) / (b - y) := div_nonneg (by linarith) (by linarith)
      have hpos : 0 ≤ σ * (b - a) / 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hkink' hfr0]
  · push Not at hin
    set m : ℤ := ⌈b - x⌉ - 1
    have hm2 : b - x ≤ (m : ℝ) + 1 := by
      have := Int.le_ceil (b - x); push_cast [m]; linarith
    have hmlt : (m : ℝ) < b - x := by
      have := Int.ceil_lt_add_one (b - x); push_cast [m]; linarith
    have hm1 : (m : ℝ) ≤ a - x := by
      by_contra hcon; push Not at hcon
      have := hin m (by linarith); linarith
    have := chordGap_term_concave hf m hm1 hm2 hat htb hab
    have : 0 ≤ σ * (b - a) / 2 := by have := hf.sigma_nonneg; have : 0 < b - a := by linarith
                                     positivity
    linarith

end Kernel

/-- `chordGap` is additive. -/
lemma chordGap_add (F H : ℝ → ℝ) (a t b : ℝ) :
    chordGap (fun u => F u + H u) a t b = chordGap F a t b + chordGap H a t b := by
  unfold chordGap; ring

lemma negpot_cons (f : ℝ → ℝ) (x : ℝ) (xs : List ℝ) :
    (fun u => -pot f (x :: xs) u) = fun u => -pot f xs u + -f (u - x) := by
  funext u; rw [pot_cons]; ring

/-- The chord invariant on arcs of length `≤ 1`. -/
def ChordInv (f : ℝ → ℝ) (σ B : ℝ) (xs : List ℝ) : Prop :=
  ∀ a t b : ℝ, a ≤ t → t ≤ b → a < b → b ≤ a + 1 →
    chordGap (fun u => -pot f xs u) a t b ≤ B * (b - a) + 2 * σ * Real.sqrt ((t - a) * (b - t))

section Main

variable {f : ℝ → ℝ} {σ : ℝ}

lemma chordInv_nil (hf : Kernel f σ) : ChordInv f σ 0 [] := by
  intro a t b _ _ hab _
  have hσ := hf.sigma_nonneg
  have : chordGap (fun u => -pot f [] u) a t b = 0 := by
    unfold chordGap; simp [pot_nil]
  rw [this, zero_mul, zero_add]
  have := Real.sqrt_nonneg ((t - a) * (b - t))
  nlinarith

/-- Adding an arbitrary point costs at most `σ (b−a)/2`. -/
lemma chordInv_cons_any (hf : Kernel f σ) {B : ℝ} {xs : List ℝ} (x : ℝ)
    (h : ChordInv f σ B xs) : ChordInv f σ (B + σ / 2) (x :: xs) := by
  intro a t b hat htb hab hb
  rw [negpot_cons, chordGap_add]
  have h1 := h a t b hat htb hab hb
  have h2 := chordGap_term_le hf (x := x) hat htb hab hb
  nlinarith

lemma chordInv_of_list (hf : Kernel f σ) (init : List ℝ) :
    ChordInv f σ (σ / 2 * init.length) init := by
  induction init with
  | nil => simpa using chordInv_nil hf
  | cons x xs ih =>
    have := chordInv_cons_any hf x ih
    intro a t b hat htb hab hb
    have h := this a t b hat htb hab hb
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- The greedy step preserves the chord invariant (with the same `B`). -/
lemma chordInv_step (hf : Kernel f σ) {B : ℝ} {xs : List ℝ} {x : ℝ}
    (hB : 0 ≤ B) (h : ChordInv f σ B xs) (hx : IsStep f xs x) : ChordInv f σ B (x :: xs) := by
  intro a t b hat htb hab hb
  have hσ := hf.sigma_nonneg
  rw [negpot_cons, chordGap_add]
  by_cases hin : ∃ k : ℤ, a < x + k ∧ x + k < b
  · obtain ⟨k, hk1, hk2⟩ := hin
    set y := x + (k : ℝ) with hy
    have hfun : (fun u => -f (u - x)) = fun u => -f (u - y) := by
      funext u
      rw [show u - x = (u - y) + k by simp only [y]; ring, hf.int_shift]
    rw [hfun]
    -- the old potential at its minimiser
    have hmax : ∀ u, -pot f xs u ≤ -pot f xs y := by
      intro u
      have h1 := hx u
      have h2 := pot_int_shift hf xs x k
      linarith
    have hL : 0 < b - a := by linarith
    have hold : chordGap (fun u => -pot f xs u) a y b ≤ 0 := by
      unfold chordGap
      have hA := hmax a; have hB := hmax b
      rw [sub_nonpos, div_le_iff₀ hL]
      nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ b - y),
        mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ y - a)]
    have hkink := chordGap_term_kink hf hk1 hk2 hb
    -- combined new potential
    set Qn : ℝ → ℝ := fun u => -pot f xs u + -f (u - y) with hQn
    have hsplit_eq : ∀ a' t' b', chordGap Qn a' t' b' =
        chordGap (fun u => -pot f xs u) a' t' b' + chordGap (fun u => -f (u - y)) a' t' b' :=
      fun a' t' b' => chordGap_add _ _ a' t' b'
    have hcenter : chordGap Qn a y b ≤ 2 * σ * ((y - a) * (b - y)) / (b - a) := by
      rw [hsplit_eq]; linarith
    rw [← hsplit_eq]
    rcases le_total t y with hty | hyt
    · rw [chordGap_split_left Qn hk1 hk2]
      have hside : chordGap Qn a t y ≤ B * (b - a) + 2 * σ * Real.sqrt ((t - a) * (y - t)) := by
        rw [hsplit_eq]
        have h1 := h a t y hat hty hk1 (by linarith)
        have h2 := chordGap_term_concave hf (a := a) (t := t) (b := y) (x := y) (-1)
          (by push_cast; linarith) (by push_cast; linarith) hat hty hk1
        nlinarith [mul_le_mul_of_nonneg_left (by linarith : y - a ≤ b - a) hB]
      have hfr0 : 0 ≤ (t - a) / (y - a) := div_nonneg (by linarith) (by linarith)
      have hc2 : (t - a) / (y - a) * chordGap Qn a y b ≤
          2 * σ * ((t - a) * (b - y) / (b - a)) := by
        refine (mul_le_mul_of_nonneg_left hcenter hfr0).trans (le_of_eq ?_)
        field_simp [ne_of_gt (sub_pos.mpr hk1), ne_of_gt hL]
      have hsq := sqrt_chord_split (u := t - a) (v := y - t) (w := b - y)
        (by linarith) (by linarith) (by linarith) (by linarith)
      have hu : t - a + (y - t) + (b - y) = b - a := by ring
      have hv : y - t + (b - y) = b - t := by ring
      rw [hu, hv] at hsq
      nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 2 * σ)]
    · rw [chordGap_split_right Qn hk1 hk2]
      have hside : chordGap Qn y t b ≤ B * (b - a) + 2 * σ * Real.sqrt ((t - y) * (b - t)) := by
        rw [hsplit_eq]
        have h1 := h y t b hyt htb hk2 (by linarith)
        have h2 := chordGap_term_concave hf (a := y) (t := t) (b := b) (x := y) 0
          (by push_cast; linarith) (by push_cast; linarith) hyt htb hk2
        nlinarith [mul_le_mul_of_nonneg_left (by linarith : b - y ≤ b - a) hB]
      have hfr0 : 0 ≤ (b - t) / (b - y) := div_nonneg (by linarith) (by linarith)
      have hc2 : (b - t) / (b - y) * chordGap Qn a y b ≤
          2 * σ * ((b - t) * (y - a) / (b - a)) := by
        refine (mul_le_mul_of_nonneg_left hcenter hfr0).trans (le_of_eq ?_)
        field_simp [ne_of_gt (sub_pos.mpr hk2), ne_of_gt hL]
      have hsq := sqrt_chord_split (u := b - t) (v := t - y) (w := y - a)
        (by linarith) (by linarith) (by linarith) (by linarith)
      have hu : b - t + (t - y) + (y - a) = b - a := by ring
      have hv : t - y + (y - a) = t - a := by ring
      rw [hu, hv] at hsq
      have e1 : (b - t) * (t - y) = (t - y) * (b - t) := by ring
      have e2 : (b - t) * (t - a) = (t - a) * (b - t) := by ring
      rw [e1, e2] at hsq
      nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 2 * σ)]
  · push Not at hin
    set m : ℤ := ⌈b - x⌉ - 1
    have hm2 : b - x ≤ (m : ℝ) + 1 := by
      have := Int.le_ceil (b - x); push_cast [m]; linarith
    have hmlt : (m : ℝ) < b - x := by
      have := Int.ceil_lt_add_one (b - x); push_cast [m]; linarith
    have hm1 : (m : ℝ) ≤ a - x := by
      by_contra hcon; push Not at hcon
      have := hin m (by linarith); linarith
    have h1 := h a t b hat htb hab hb
    have h2 := chordGap_term_concave hf m hm1 hm2 hat htb hab
    linarith

/-- **Chord invariant on the circle.** For every list obtained from an arbitrary initial
list `init` by greedy steps, `Γ_Q(a,t,b) ≤ (σ m/2)(b−a) + 2σ √((t−a)(b−t))` on every arc of length
`≤ 1`, where `m = init.length` and `Q = −pot`. -/
theorem circle_chord (hf : Kernel f σ) {init xs : List ℝ} (hxs : GreedyFrom f init xs) :
    ChordInv f σ (σ / 2 * init.length) xs := by
  induction hxs with
  | base => exact chordInv_of_list hf init
  | step _ hx ih => exact chordInv_step hf (by have := hf.sigma_nonneg; positivity) ih hx

lemma sqrt_le_half {s t : ℝ} (h0 : s ≤ t) (h1 : t ≤ s + 1) :
    Real.sqrt ((t - s) * (s + 1 - t)) ≤ 1 / 2 := by
  have := sqrt_amgm (u := t - s) (v := s + 1 - t) (by linarith) (by linarith)
  linarith

/-- **Bounded potential.** For every list obtained from an initial list of `m` points by
greedy steps, the potential has oscillation at most `σ (1 + m/2)`. -/
theorem circle_osc (hf : Kernel f σ) {init xs : List ℝ} (hxs : GreedyFrom f init xs)
    (s t : ℝ) : pot f xs t - pot f xs s ≤ σ + σ / 2 * init.length := by
  have hinv := circle_chord hf hxs
  -- lift `t` into `[s, s+1)`
  set k : ℤ := ⌊t - s⌋
  set t' := t - k
  have hk1 : (k : ℝ) ≤ t - s := Int.floor_le _
  have hk2 : t - s < k + 1 := Int.lt_floor_add_one _
  have hpt : pot f xs t' = pot f xs t := by
    have := pot_int_shift hf xs t' k
    rw [← this]; simp only [t', sub_add_cancel]
  have hps : pot f xs (s + 1) = pot f xs s := by
    have := pot_int_shift hf xs s 1; simpa using this
  have hc := hinv s t' (s + 1) (by linarith) (by linarith) (by linarith) le_rfl
  have hgap : chordGap (fun u => -pot f xs u) s t' (s + 1) = pot f xs t' - pot f xs s := by
    unfold chordGap
    simp only [hps]
    field_simp
    ring
  rw [hgap, hpt, show s + 1 - s = (1 : ℝ) by ring, mul_one] at hc
  have hsq := sqrt_le_half (s := s) (t := t') (by linarith) (by linarith)
  have hσ := hf.sigma_nonneg
  nlinarith

/-- From the empty start (equivalently: any first point, since every point is a greedy
step for the empty list): oscillation at most `σ`. -/
theorem circle_osc_empty (hf : Kernel f σ) {xs : List ℝ} (hxs : GreedyFrom f [] xs)
    (s t : ℝ) : pot f xs t - pot f xs s ≤ σ := by
  simpa using circle_osc hf hxs s t

end Main


section MeanZero

variable {f : ℝ → ℝ} {σ : ℝ}

lemma pot_continuous (hc : Continuous f) (xs : List ℝ) : Continuous (pot f xs) := by
  induction xs with
  | nil =>
    have : pot f [] = fun _ => 0 := by funext t; exact pot_nil f t
    rw [this]; exact continuous_const
  | cons x xs ih =>
    have : pot f (x :: xs) = fun t => f (t - x) + pot f xs t := by
      funext t; exact pot_cons f x xs t
    rw [this]
    exact (hc.comp (continuous_id.sub continuous_const)).add ih

lemma integral_pot (hf : Kernel f σ) (hc : Continuous f) (h0 : ∫ u in (0 : ℝ)..1, f u = 0)
    (xs : List ℝ) : ∫ t in (0 : ℝ)..1, pot f xs t = 0 := by
  induction xs with
  | nil => simp [pot_nil]
  | cons x xs ih =>
    have hfun : pot f (x :: xs) = fun t => f (t - x) + pot f xs t := by
      funext t; exact pot_cons f x xs t
    have h1 : IntervalIntegrable (fun t => f (t - x)) MeasureTheory.volume 0 1 :=
      (hc.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (pot f xs) MeasureTheory.volume 0 1 :=
      (pot_continuous hc xs).intervalIntegrable _ _
    rw [hfun]
    show ∫ t in (0 : ℝ)..1, (f (t - x) + pot f xs t) = 0
    rw [intervalIntegral.integral_add h1 h2, ih, add_zero,
      intervalIntegral.integral_comp_sub_right (fun u => f u)]
    have hp : Function.Periodic f 1 := fun u => hf.periodic u
    have := hp.intervalIntegral_add_eq (-x) 0
    rw [show (1 : ℝ) - x = -x + 1 by ring, show (0 : ℝ) - x = -x by ring, this]
    simpa using h0

/-- **Answer to Brown–Steinerberger's Open Problem 2 for convex kernels.** If moreover `f` is
continuous with mean zero, then for every list obtained from an initial list of `m` points by
greedy steps, `|Σ_k f(t − x_k)| ≤ σ (1 + m/2)` for all `t`: the potential stays bounded. -/
theorem circle_pot_bounded (hf : Kernel f σ) (hc : Continuous f)
    (h0 : ∫ u in (0 : ℝ)..1, f u = 0) {init xs : List ℝ} (hxs : GreedyFrom f init xs) (t : ℝ) :
    |pot f xs t| ≤ σ + σ / 2 * init.length := by
  set C := σ + σ / 2 * init.length with hC
  have hint := integral_pot hf hc h0 xs
  have hii := (pot_continuous hc xs).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  rw [abs_le]
  constructor
  · by_contra hlt
    push Not at hlt
    have hup : ∀ s ∈ Set.Icc (0 : ℝ) 1, pot f xs s ≤ pot f xs t + C := by
      intro s _
      have := circle_osc hf hxs t s
      linarith [hC]
    have := intervalIntegral.integral_mono_on zero_le_one hii
      (intervalIntegrable_const (c := pot f xs t + C)) hup
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at this
    linarith
  · by_contra hlt
    push Not at hlt
    have hlo : ∀ s ∈ Set.Icc (0 : ℝ) 1, pot f xs t - C ≤ pot f xs s := by
      intro s _
      have := circle_osc hf hxs s t
      linarith [hC]
    have := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const (c := pot f xs t - C)) hii hlo
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at this
    linarith

/-- Greedy steps exist for continuous kernels (so the theorems above are not vacuous). -/
lemma exists_step (hf : Kernel f σ) (hc : Continuous f) (xs : List ℝ) : ∃ x, IsStep f xs x := by
  obtain ⟨x, _, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 zero_le_one)
    (pot_continuous hc xs).continuousOn
  refine ⟨x, fun u => ?_⟩
  have hu : pot f xs u = pot f xs (Int.fract u) := by
    have := pot_int_shift hf xs (Int.fract u) ⌊u⌋
    rw [Int.fract_add_floor] at this
    exact this
  rw [hu]
  exact isMinOn_iff.mp hmin _ ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩

/-- From every initial list there are greedy continuations of every length. -/
theorem exists_greedyFrom (hf : Kernel f σ) (hc : Continuous f) (init : List ℝ) (n : ℕ) :
    ∃ xs, GreedyFrom f init xs ∧ xs.length = init.length + n := by
  induction n with
  | zero => exact ⟨init, GreedyFrom.base, by simp⟩
  | succ n ih =>
    obtain ⟨xs, hxs, hlen⟩ := ih
    obtain ⟨x, hx⟩ := exists_step hf hc xs
    exact ⟨x :: xs, GreedyFrom.step hxs hx, by simp [hlen]; ring⟩

end MeanZero

end Circle
end GreedyDiscrepancy
