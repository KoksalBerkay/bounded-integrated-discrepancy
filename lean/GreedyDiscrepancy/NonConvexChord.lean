import GreedyDiscrepancy.CircleKernels
import GreedyDiscrepancy.DiscreteCover

/-!
# The chord estimate for a convex kernel plus a perturbation

Let `f = F + p`, where `F` is a convex kernel with slopes at most `σ` and `p` is an arbitrary
`1`-periodic function. Greedy steps for `f` need not preserve the chord estimate for `f`, but they
preserve a chord estimate for `R = −pot F` with an extra term `(H/2)(t−a)(b−t)`, provided the
potential of `p` has chord gaps at most `(H/2)(x−a)(b−x)` along the history (`chordH_greedy`).
The error terms add exactly under chord splitting, so no factor of the number of steps appears.

From it we get a one-sided secant bound with a linear error term (`secantH_greedy`).
-/

namespace GreedyDiscrepancy
namespace Circle

variable {F p f : ℝ → ℝ} {σ : ℝ}

/-- Chord gaps of the potential of `p` are at most `(H/2)(x−a)(b−x)`. -/
def PCurv (p : ℝ → ℝ) (ys : List ℝ) (H : ℝ) : Prop :=
  ∀ a x b : ℝ, a < x → x < b → b ≤ a + 1 →
    chordGap (fun u => pot p ys u) a x b ≤ H / 2 * ((x - a) * (b - x))

/-- The perturbed chord invariant for `R = −pot F`. -/
def ChordInvH (F : ℝ → ℝ) (σ B H : ℝ) (xs : List ℝ) : Prop :=
  ∀ a t b : ℝ, a ≤ t → t ≤ b → a < b → b ≤ a + 1 →
    chordGap (fun u => -pot F xs u) a t b ≤
      B * (b - a) + 2 * σ * Real.sqrt ((t - a) * (b - t)) + H / 2 * ((t - a) * (b - t))

lemma pot_add_fun (hf : ∀ u, f u = F u + p u) (xs : List ℝ) (t : ℝ) :
    pot f xs t = pot F xs t + pot p xs t := by
  induction xs with
  | nil => simp [pot_nil]
  | cons x xs ih => rw [pot_cons, pot_cons, pot_cons, ih, hf]; ring

lemma pot_int_shift_of_periodic (hper : ∀ u, f (u + 1) = f u) (xs : List ℝ) (t : ℝ) (k : ℤ) :
    pot f xs (t + k) = pot f xs t := by
  unfold pot
  congr 1
  apply List.map_congr_left
  intro x _
  rw [show t + k - x = (t - x) + k by ring]
  have := (Function.Periodic.int_mul hper k) (t - x)
  simpa using this

lemma chordInvH_of_list (hF : Kernel F σ) {H : ℝ} (hH : 0 ≤ H) (init : List ℝ) :
    ChordInvH F σ (σ / 2 * init.length) H init := by
  intro a t b hat htb hab hb
  have h := chordInv_of_list hF init a t b hat htb hab hb
  have : 0 ≤ H / 2 * ((t - a) * (b - t)) := by
    have := mul_nonneg (sub_nonneg.mpr hat) (sub_nonneg.mpr htb); positivity
  linarith

/-- The greedy step for `f = F + p` preserves the perturbed chord invariant for `F`. -/
lemma chordInvH_step (hF : Kernel F σ) (hf : ∀ u, f u = F u + p u)
    (hper : ∀ u, f (u + 1) = f u) {B H : ℝ} {xs : List ℝ} {x : ℝ}
    (hB : 0 ≤ B) (h : ChordInvH F σ B H xs) (hp : PCurv p xs H)
    (hx : IsStep f xs x) : ChordInvH F σ B H (x :: xs) := by
  intro a t b hat htb hab hb
  have hσ := hF.sigma_nonneg
  rw [negpot_cons, chordGap_add]
  by_cases hin : ∃ k : ℤ, a < x + k ∧ x + k < b
  · obtain ⟨k, hk1, hk2⟩ := hin
    set y := x + (k : ℝ) with hy
    have hfun : (fun u => -F (u - x)) = fun u => -F (u - y) := by
      funext u
      rw [show u - x = (u - y) + k by simp only [y]; ring, hF.int_shift]
    rw [hfun]
    have hmax : ∀ u, -pot f xs u ≤ -pot f xs y := by
      intro u
      have h1 := hx u
      have h2 := pot_int_shift_of_periodic hper xs x k
      linarith
    have hL : 0 < b - a := by linarith
    have holdf : chordGap (fun u => -pot f xs u) a y b ≤ 0 := by
      unfold chordGap
      have hA := hmax a; have hB' := hmax b
      rw [sub_nonpos, div_le_iff₀ hL]
      nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ b - y),
        mul_le_mul_of_nonneg_left hB' (by linarith : (0 : ℝ) ≤ y - a)]
    have hsplitF : chordGap (fun u => -pot F xs u) a y b =
        chordGap (fun u => -pot f xs u) a y b + chordGap (fun u => pot p xs u) a y b := by
      rw [← chordGap_add]; congr 1; funext u; rw [pot_add_fun hf]; ring
    have hold : chordGap (fun u => -pot F xs u) a y b ≤ H / 2 * ((y - a) * (b - y)) := by
      have := hp a y b hk1 hk2 hb; linarith
    have hkink := chordGap_term_kink hF hk1 hk2 hb
    set Qn : ℝ → ℝ := fun u => -pot F xs u + -F (u - y) with hQn
    have hsplit_eq : ∀ a' t' b', chordGap Qn a' t' b' =
        chordGap (fun u => -pot F xs u) a' t' b' + chordGap (fun u => -F (u - y)) a' t' b' :=
      fun a' t' b' => chordGap_add _ _ a' t' b'
    have hcenter : chordGap Qn a y b ≤
        H / 2 * ((y - a) * (b - y)) + 2 * σ * ((y - a) * (b - y)) / (b - a) := by
      rw [hsplit_eq]; linarith
    rw [← hsplit_eq]
    rcases le_total t y with hty | hyt
    · rw [chordGap_split_left Qn hk1 hk2]
      have hside : chordGap Qn a t y ≤ B * (b - a) + 2 * σ * Real.sqrt ((t - a) * (y - t))
          + H / 2 * ((t - a) * (y - t)) := by
        rw [hsplit_eq]
        have h1 := h a t y hat hty hk1 (by linarith)
        have h2 := chordGap_term_concave hF (a := a) (t := t) (b := y) (x := y) (-1)
          (by push_cast; linarith) (by push_cast; linarith) hat hty hk1
        nlinarith [mul_le_mul_of_nonneg_left (by linarith : y - a ≤ b - a) hB]
      have hfr0 : 0 ≤ (t - a) / (y - a) := div_nonneg (by linarith) (by linarith)
      have hc2 : (t - a) / (y - a) * chordGap Qn a y b ≤
          H / 2 * ((t - a) * (b - y)) + 2 * σ * ((t - a) * (b - y) / (b - a)) := by
        refine (mul_le_mul_of_nonneg_left hcenter hfr0).trans (le_of_eq ?_)
        field_simp [ne_of_gt (sub_pos.mpr hk1), ne_of_gt hL]
      have hsq := sqrt_chord_split (u := t - a) (v := y - t) (w := b - y)
        (by linarith) (by linarith) (by linarith) (by linarith)
      have hu : t - a + (y - t) + (b - y) = b - a := by ring
      have hv : y - t + (b - y) = b - t := by ring
      rw [hu, hv] at hsq
      have hH2 : H / 2 * ((t - a) * (y - t)) + H / 2 * ((t - a) * (b - y))
          = H / 2 * ((t - a) * (b - t)) := by ring
      nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 2 * σ)]
    · rw [chordGap_split_right Qn hk1 hk2]
      have hside : chordGap Qn y t b ≤ B * (b - a) + 2 * σ * Real.sqrt ((t - y) * (b - t))
          + H / 2 * ((t - y) * (b - t)) := by
        rw [hsplit_eq]
        have h1 := h y t b hyt htb hk2 (by linarith)
        have h2 := chordGap_term_concave hF (a := y) (t := t) (b := b) (x := y) 0
          (by push_cast; linarith) (by push_cast; linarith) hyt htb hk2
        nlinarith [mul_le_mul_of_nonneg_left (by linarith : b - y ≤ b - a) hB]
      have hfr0 : 0 ≤ (b - t) / (b - y) := div_nonneg (by linarith) (by linarith)
      have hc2 : (b - t) / (b - y) * chordGap Qn a y b ≤
          H / 2 * ((b - t) * (y - a)) + 2 * σ * ((b - t) * (y - a) / (b - a)) := by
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
      have hH2 : H / 2 * ((t - y) * (b - t)) + H / 2 * ((b - t) * (y - a))
          = H / 2 * ((t - a) * (b - t)) := by ring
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
    have h2 := chordGap_term_concave hF m hm1 hm2 hat htb hab
    linarith

/-- **Perturbed chord estimate.** If the potential of `p` has curvature at most `H` (in the chord
sense) along the greedy history, then the chord invariant for `F` holds with the extra term
`(H/2)(t−a)(b−t)`. -/
theorem chordH_greedy (hF : Kernel F σ) (hf : ∀ u, f u = F u + p u)
    (hper : ∀ u, f (u + 1) = f u) {H : ℝ} (hH : 0 ≤ H) {init xs : List ℝ}
    (hxs : GreedyFrom f init xs)
    (hp : ∀ ys, GreedyFrom f init ys → ys <:+ xs → PCurv p ys H) :
    ChordInvH F σ (σ / 2 * init.length) H xs := by
  induction hxs with
  | base => exact chordInvH_of_list hF hH init
  | @step ys x hys hx ih =>
    have hB : 0 ≤ σ / 2 * init.length := by have := hF.sigma_nonneg; positivity
    refine chordInvH_step hF hf hper hB (ih fun zs hz hsuf => hp zs hz
      (hsuf.trans (List.suffix_cons x ys))) (hp ys hys (List.suffix_cons x ys)) hx

/-- One-sided secant bound with a linear error. -/
def HTBoundE (G : ℝ → ℝ) (B D : ℝ) : Prop :=
  ∀ a t b : ℝ, a < t → t < b → b - a ≤ 1 → t - a ≤ 2 * (b - t) → b - t ≤ 2 * (t - a) →
    Cover.sl G t b - Cover.sl G a t ≤ B + D * (b - a)

/-- **Secant bound.** `R = −pot F` satisfies a one-sided secant bound with constant
`9B/2 + 5σ` and linear error `H/2`. -/
theorem secantH_greedy (hF : Kernel F σ) (hf : ∀ u, f u = F u + p u)
    (hper : ∀ u, f (u + 1) = f u) {H : ℝ} (hH : 0 ≤ H) {init xs : List ℝ}
    (hxs : GreedyFrom f init xs)
    (hp : ∀ ys, GreedyFrom f init ys → ys <:+ xs → PCurv p ys H) :
    HTBoundE (fun u => -pot F xs u) (9 / 4 * σ * init.length + 5 * σ) (H / 2) := by
  have hc := chordH_greedy hF hf hper hH hxs hp
  have hσ := hF.sigma_nonneg
  intro a t b hat htb hba h1 h2
  have hcg := hc a t b hat.le htb.le (by linarith) (by linarith)
  set u := t - a with hu
  set v := b - t with hv
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  rw [show b - a = u + v by ring] at hcg ⊢
  set s := Real.sqrt (u * v) with hs
  have hs2 : s ^ 2 = u * v := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set m : ℝ := (init.length : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  set G : ℝ → ℝ := fun u => -pot F xs u
  have hr : 2 * (u + v) ^ 2 ≤ 9 * (u * v) := by nlinarith
  have hsr : 2 * (u + v) ≤ 5 * s := by
    nlinarith [sq_nonneg (2 * (u + v) - 5 * s), sq_nonneg (2 * (u + v) + 5 * s)]
  -- chord form: v G(a) + u G(b) − (u+v) G(t) ≤ (u+v) * (bound)
  have hch : v * G a + u * G b - (u + v) * G t ≤
      (u + v) * (σ / 2 * m * (u + v) + 2 * σ * s + H / 2 * (u * v)) := by
    unfold chordGap at hcg
    have huv : 0 < u + v := by linarith
    rw [show b - t = v from rfl, show t - a = u from rfl, show b - a = u + v by ring] at hcg
    have := (div_le_iff₀ huv).mp (by linarith [hcg] :
      (v * G a + u * G b) / (u + v) ≤ σ / 2 * m * (u + v) + 2 * σ * s + H / 2 * (u * v) + G t)
    nlinarith
  have k1 : σ / 2 * m * (u + v) * (u + v) ≤ 9 / 4 * σ * m * (u * v) := by
    nlinarith [mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ σ * m)]
  have k2 : 2 * σ * s * (u + v) ≤ 5 * σ * (u * v) := by
    nlinarith [mul_le_mul_of_nonneg_left hsr (by positivity : (0 : ℝ) ≤ σ * s)]
  have key : u * (G b - G t) - v * (G t - G a) ≤
      (9 / 4 * σ * m + 5 * σ + H / 2 * (u + v)) * (v * u) := by nlinarith
  unfold Cover.sl
  rw [show b - t = v by rfl, show t - a = u by rfl, div_sub_div _ _ hv0.ne' hu0.ne',
    div_le_iff₀ (by positivity)]
  change (G b - G t) * u - v * (G t - G a) ≤ _
  nlinarith [key]

end Circle
end GreedyDiscrepancy
