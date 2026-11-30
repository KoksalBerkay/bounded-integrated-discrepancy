import GreedyDiscrepancy.TorusDecayChord
import Mathlib.Algebra.QuadraticDiscriminant

set_option warningAsError true

namespace GreedyDiscrepancy.Torus

open Circle MeasureTheory

/-- Double sum over two lists, with multiplicity. -/
noncomputable def pairTotal {α : Type*} (xs ys : List α) (G : α → α → ℝ) : ℝ :=
  (xs.map fun x => (ys.map (G x)).sum).sum

lemma pairTotal_add {α : Type*} (xs ys : List α) (G H : α → α → ℝ) :
    pairTotal xs ys (fun x y => G x y + H x y) = pairTotal xs ys G + pairTotal xs ys H := by
  simp only [pairTotal, sum_map_add]

lemma pairTotal_sub {α : Type*} (xs ys : List α) (G H : α → α → ℝ) :
    pairTotal xs ys (fun x y => G x y - H x y) = pairTotal xs ys G - pairTotal xs ys H := by
  simp only [pairTotal, sum_map_sub]

lemma pairTotal_mul {α : Type*} (xs ys : List α) (G : α → α → ℝ) (a : ℝ) :
    pairTotal xs ys (fun x y => a * G x y) = a * pairTotal xs ys G := by
  simp only [pairTotal, sum_map_mul_left]

lemma pairTotal_le {α : Type*} (xs ys : List α) {G H : α → α → ℝ}
    (h : ∀ x ∈ xs, ∀ y ∈ ys, G x y ≤ H x y) :
    pairTotal xs ys G ≤ pairTotal xs ys H := by
  exact sum_map_le xs fun x hx => sum_map_le ys (h x hx)

lemma pairTotal_cons {α : Type*} {G : α → α → ℝ} (hG : ∀ x y : α, G x y = G y x)
    (xs : List α) (x : α) :
    pairTotal (x :: xs) (x :: xs) G = pairTotal xs xs G + G x x + 2 * (xs.map (G x)).sum := by
  simp only [pairTotal, List.map_cons, List.sum_cons]
  rw [sum_map_add]
  have h : (fun y => G y x) = G x := funext fun y => hG y x
  rw [h]
  ring

lemma mean_pairTotal {α : Type*} (xs ys : List α) (G : α → α → ℝ → ℝ)
    (hg : ∀ x ∈ xs, ∀ y ∈ ys, IntervalIntegrable (G x y) volume 0 1) :
    mean (fun t => pairTotal xs ys (fun x y => G x y t)) =
      pairTotal xs ys (fun x y => mean (G x y)) := by
  have hi (x : α) (hx : x ∈ xs) (zs : List α) (hz : ∀ y ∈ zs, y ∈ ys) :
      IntervalIntegrable (fun t => (zs.map fun y => G x y t).sum) volume 0 1 := by
    induction zs with
    | nil => exact intervalIntegrable_const
    | cons y zs ih =>
      exact (hg x hx y (hz y (by simp))).add (ih fun z hm => hz z (by simp [hm]))
  unfold mean pairTotal
  rw [integral_sum_map xs (fun x t => (ys.map fun y => G x y t).sum)
    (fun x hx => hi x hx ys (fun _ hy => hy))]
  congr 1
  apply List.map_congr_left
  intro x hx
  exact integral_sum_map ys (G x) (hg x hx)

lemma pairTotal_rank_one {α : Type*} (xs : List α) (g : α → ℝ) :
    pairTotal xs xs (fun x y => g x * g y) = (xs.map g).sum^2 := by
  simp only [pairTotal, sum_map_mul_left, mul_comm _ (xs.map g).sum, pow_two]

/-- Polarized energy of weighted lists of atoms. -/
noncomputable def gram {α : Type*} (G : α → α → ℝ) (xs ys : List (α × ℝ)) : ℝ :=
  pairTotal xs ys (fun x y => x.2 * y.2 * G x.1 y.1)

/-- A positive semidefinite kernel on finite weighted lists. -/
def PositivePair {α : Type*} (G : α → α → ℝ) : Prop := ∀ xs, 0 ≤ gram G xs xs

lemma gram_map_weights {α : Type*} (G : α → α → ℝ) (xs ys : List (α × ℝ)) (w v : α → ℝ) :
    gram G (xs.map fun x => (x.1, w x.1 * x.2)) (ys.map fun y => (y.1, v y.1 * y.2)) =
      gram (fun x y => w x * v y * G x y) xs ys := by
  simp only [gram, pairTotal, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro x _
  congr 1
  apply List.map_congr_left
  intro y _
  ring

lemma gram_append_left {α : Type*} (G : α → α → ℝ) (xs ys zs : List (α × ℝ)) :
    gram G (xs ++ ys) zs = gram G xs zs + gram G ys zs := by
  simp only [gram, pairTotal, List.map_append, List.sum_append]

lemma gram_append_right {α : Type*} (G : α → α → ℝ) (xs ys zs : List (α × ℝ)) :
    gram G xs (ys ++ zs) = gram G xs ys + gram G xs zs := by
  simp only [gram, pairTotal, List.map_append, List.sum_append, sum_map_add]

lemma gram_swap {α : Type*} {G : α → α → ℝ} (hG : ∀ x y, G x y = G y x)
    (xs ys : List (α × ℝ)) : gram G xs ys = gram G ys xs := by
  induction xs with
  | nil => simp [gram, pairTotal]
  | cons x xs ih =>
    rw [show x :: xs = [x] ++ xs by rfl, gram_append_left, gram_append_right, ih]
    congr 1
    simp only [gram, pairTotal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    congr 1
    apply List.map_congr_left
    intro y _
    rw [hG x.1 y.1, mul_comm x.2 y.2]

lemma gram_scale_left {α : Type*} (G : α → α → ℝ) (xs ys : List (α × ℝ)) (c : ℝ) :
    gram G (xs.map fun x => (x.1, c * x.2)) ys = c * gram G xs ys := by
  simp only [gram, pairTotal, List.map_map, Function.comp_def, mul_assoc, sum_map_mul_left]

lemma gram_ones {α : Type*} (G : α → α → ℝ) (xs ys : List α) :
    gram G (xs.map fun x => (x, 1)) (ys.map fun y => (y, 1)) = pairTotal xs ys G := by
  simp only [gram, pairTotal, List.map_map, Function.comp_def, one_mul]

lemma PositivePair.cauchy {α : Type*} {G : α → α → ℝ} (h : PositivePair G)
    (hs : ∀ x y, G x y = G y x) (xs ys : List (α × ℝ)) :
    (gram G xs ys)^2 ≤ gram G xs xs * gram G ys ys := by
  have hp (t : ℝ) : 0 ≤ gram G xs xs * (t * t) + (2 * gram G xs ys) * t + gram G ys ys := by
    let ws := xs.map fun x => (x.1, t * x.2)
    have he := h (ws ++ ys)
    simp only [gram_append_left, gram_append_right] at he
    rw [gram_swap hs ys ws] at he
    simp only [ws, gram_scale_left] at he
    rw [gram_swap hs xs (xs.map fun x => (x.1, t * x.2)), gram_scale_left] at he
    linarith
  have hd := discrim_le_zero hp
  unfold discrim at hd
  nlinarith

private lemma b2_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    B2 x = x^2 - x + 1 / 6 := by
  rcases eq_or_lt_of_le hx1 with rfl | h
  · norm_num [B2]
  · simp only [B2, Int.fract_eq_self.mpr ⟨hx0, h⟩]

/-- Centered interval Green kernel. -/
noncomputable def arcCentered (L a x y : ℝ) : ℝ :=
  2 * arcGreen L a x y - arcQuadratic L a x - arcQuadratic L a y + L^3 / 6

lemma arcCentered_symm (L a x y : ℝ) : arcCentered L a x y = arcCentered L a y x := by
  unfold arcCentered
  rw [arcGreen_symm]
  ring

lemma arcCentered_continuous_comp {X : Type*} [TopologicalSpace X] {a x y : X → ℝ}
    {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1) (ha : Continuous a) (hx : Continuous x)
    (hy : Continuous y) : Continuous fun t => arcCentered L (a t) (x t) (y t) :=
  (((continuous_const.mul (arcGreen_continuous_comp hL hL' ha hx hy)).sub
    (arcQuadratic_continuous_comp hL.le hL' ha hx)).sub
    (arcQuadratic_continuous_comp hL.le hL' ha hy)).add continuous_const

/-- The interval feature can be written using two copies of the periodic sawtooth. -/
lemma arcCentered_saw {L : ℝ} (hL : 0 < L) (a x y : ℝ) :
    arcCentered L a x y = 2 * L * mean (fun t =>
      (saw (t - arcPosition L a x / L) - (1 - L) * saw t) *
      (saw (t - arcPosition L a y / L) - (1 - L) * saw t)) := by
  set s := arcPosition L a x
  set u := arcPosition L a y
  let c := 1 - L
  have hs := arcPosition_mem hL.le a x
  have hu := arcPosition_mem hL.le a y
  have H (a b : ℝ) : (∫ t in (0 : ℝ)..1, saw (t - a) * saw (t - b)) = B2 (a - b) / 2 :=
    integral_saw_pair a b
  have Hc (a b : ℝ) :
      IntervalIntegrable (fun t => saw (t - a) * saw (t - b)) volume 0 1 := ii_saw_prod a b _ _
  have he (t : ℝ) :
      (saw (t - s / L) - c * saw t) * (saw (t - u / L) - c * saw t) =
        (saw (t - s / L) * saw (t - u / L) - c * (saw (t - s / L) * saw (t - 0))) -
          (c * (saw (t - 0) * saw (t - u / L)) - c^2 * (saw (t - 0) * saw (t - 0))) := by
    rw [sub_zero]
    ring
  change 2 * (min s u - s * u / L) - s * (L - s) - u * (L - u) + L^3 / 6 =
    2 * L * mean (fun t => (saw (t - s / L) - c * saw t) * (saw (t - u / L) - c * saw t))
  simp_rw [he]
  unfold mean
  rw [intervalIntegral.integral_sub ((Hc _ _).sub ((Hc _ _).const_mul c))
      (((Hc _ _).const_mul c).sub ((Hc _ _).const_mul (c^2))),
    intervalIntegral.integral_sub (Hc _ _) ((Hc _ _).const_mul c),
    intervalIntegral.integral_sub ((Hc _ _).const_mul c) ((Hc _ _).const_mul (c^2))]
  simp_rw [intervalIntegral.integral_const_mul, H]
  rw [sub_zero, zero_sub, B2_neg, sub_self, show B2 (0 : ℝ) = 1 / 6 by norm_num [B2],
    b2_unit (div_nonneg hs.1 hL.le) ((div_le_one hL).mpr hs.2),
    b2_unit (div_nonneg hu.1 hL.le) ((div_le_one hL).mpr hu.2)]
  rcases le_total s u with h | h
  · rw [min_eq_left h, ← neg_sub (u / L) (s / L), B2_neg,
      b2_unit (sub_nonneg.mpr (div_le_div_of_nonneg_right h hL.le)) (by
        rw [← sub_div, div_le_one hL]
        linarith [hs.1, hu.2])]
    dsimp [c]
    field_simp [hL.ne']
    ring
  · rw [min_eq_right h, b2_unit (sub_nonneg.mpr (div_le_div_of_nonneg_right h hL.le)) (by
      rw [← sub_div, div_le_one hL]
      linarith [hu.1, hs.2])]
    dsimp [c]
    field_simp [hL.ne']
    ring

/-- A Gram kernel obtained by integrating rank-one real kernels is positive. -/
lemma positivePair_mean_feature {α : Type*} (v : α → ℝ → ℝ)
    (hv : ∀ x y, IntervalIntegrable (fun t => v x t * v y t) volume 0 1) :
    PositivePair (fun x y => mean (fun t => v x t * v y t)) := by
  intro xs
  have he (x y : α × ℝ) :
      x.2 * y.2 * mean (fun t => v x.1 t * v y.1 t) =
        mean (fun t => (x.2 * v x.1 t) * (y.2 * v y.1 t)) := by
    rw [← mean_mul]
    congr 1
    funext t
    ring
  unfold gram
  simp_rw [he]
  rw [← mean_pairTotal xs xs (fun x y t => (x.2 * v x.1 t) * (y.2 * v y.1 t)) (by
    intro x _ y _
    have h := (hv x.1 y.1).const_mul (x.2 * y.2)
    convert h using 1
    funext t
    ring)]
  exact intervalIntegral.integral_nonneg zero_le_one fun t _ => by
    rw [pairTotal_rank_one]
    exact sq_nonneg _

lemma positivePair_arcCentered {α : Type*} {L : ℝ} (hL : 0 < L) (a : ℝ) (u : α → ℝ) :
    PositivePair (fun x y => arcCentered L a (u x) (u y)) := by
  let v (x : α) (t : ℝ) := saw (t - arcPosition L a (u x) / L) - (1 - L) * saw (t - 0)
  have hv (x y : α) : IntervalIntegrable (fun t => v x t * v y t) volume 0 1 := by
    let s := arcPosition L a (u x) / L
    let r := arcPosition L a (u y) / L
    let c := 1 - L
    have H (p q : ℝ) := ii_saw_prod p q 0 1
    have he (t : ℝ) : v x t * v y t =
        (saw (t - s) * saw (t - r) - c * (saw (t - s) * saw (t - 0))) -
          (c * (saw (t - 0) * saw (t - r)) - c^2 * (saw (t - 0) * saw (t - 0))) := by
      dsimp only [v, s, r, c]
      ring
    simp_rw [he]
    exact ((H s r).sub ((H s 0).const_mul c)).sub
      (((H 0 r).const_mul c).sub ((H 0 0).const_mul (c^2)))
  intro xs
  unfold gram
  simp_rw [arcCentered_saw hL, ← show ∀ x y t, v x t * v y t =
    (saw (t - arcPosition L a (u x) / L) - (1 - L) * saw t) *
    (saw (t - arcPosition L a (u y) / L) - (1 - L) * saw t) by
      intro x y t
      simp only [v, sub_zero]]
  have he (a b c : ℝ) : a * b * (2 * L * c) = 2 * L * (a * b * c) := by ring
  simp_rw [he, pairTotal_mul]
  exact mul_nonneg (by positivity) (positivePair_mean_feature v hv xs)

lemma gram_add {α : Type*} (G H : α → α → ℝ) (xs ys : List (α × ℝ)) :
    gram (fun x y => G x y + H x y) xs ys = gram G xs ys + gram H xs ys := by
  simp only [gram, mul_add, pairTotal_add]

lemma gram_mul {α : Type*} (G : α → α → ℝ) (a : ℝ) (xs ys : List (α × ℝ)) :
    gram (fun x y => a * G x y) xs ys = a * gram G xs ys := by
  have he (b c : ℝ) : b * (a * c) = a * (b * c) := by ring
  simp only [gram, he, pairTotal_mul]

lemma PositivePair.add {α : Type*} {G H : α → α → ℝ} (hG : PositivePair G)
    (hH : PositivePair H) : PositivePair (fun x y => G x y + H x y) := by
  intro xs
  rw [gram_add]
  exact add_nonneg (hG xs) (hH xs)

lemma PositivePair.mul_nonneg_const {α : Type*} {G : α → α → ℝ} (hG : PositivePair G)
    {a : ℝ} (ha : 0 ≤ a) : PositivePair (fun x y => a * G x y) := by
  intro xs
  rw [gram_mul]
  exact mul_nonneg ha (hG xs)

lemma gram_mean {α : Type*} (G : α → α → ℝ → ℝ) (xs ys : List (α × ℝ))
    (hG : ∀ x y, IntervalIntegrable (G x y) volume 0 1) :
    gram (fun x y => mean (G x y)) xs ys = mean (fun t => gram (fun x y => G x y t) xs ys) := by
  unfold gram
  rw [mean_pairTotal xs ys _ (fun x _ y _ => (hG x.1 y.1).const_mul (x.2 * y.2))]
  simp only [mean_mul]

lemma positivePair_mean {α : Type*} {G : α → α → ℝ → ℝ}
    (hG : ∀ x y, IntervalIntegrable (G x y) volume 0 1)
    (hpos : ∀ t, PositivePair (fun x y => G x y t)) :
    PositivePair (fun x y => mean (G x y)) := by
  intro xs
  rw [gram_mean G xs xs hG]
  exact intervalIntegral.integral_nonneg zero_le_one (fun t _ => hpos t xs)

lemma positivePair_one {α : Type*} : PositivePair (fun _ _ : α => 1) := by
  intro xs
  simp only [gram, mul_one, pairTotal_rank_one]
  positivity

lemma PositivePair.mul_B2 {α : Type*} {G : α → α → ℝ} (hG : PositivePair G)
    (u : α → ℝ) : PositivePair (fun x y => G x y * B2 (u x - u y)) := by
  have h (x y : α) : G x y * B2 (u x - u y) = mean
      (fun t => 2 * ((saw (t - u x) * saw (t - u y)) * G x y)) := by
    rw [mean_mul, mean_mul_right,
      show mean (fun t => saw (t - u x) * saw (t - u y)) = B2 (u x - u y) / 2 from
        integral_saw_pair _ _]
    ring
  simp_rw [h]
  apply positivePair_mean
  · intro x y
    exact ((ii_saw_prod (u x) (u y) 0 1).mul_const _).const_mul _
  · intro t
    apply PositivePair.mul_nonneg_const _ (by norm_num)
    intro xs
    rw [← gram_map_weights]
    exact hG _

lemma PositivePair.mul_f {α : Type*} {G : α → α → ℝ} (hG : PositivePair G)
    (u : α → ℝ) : PositivePair (fun x y => G x y * f (u x - u y)) := by
  have h (x y : α) : G x y * f (u x - u y) =
       (1 / 3) * G x y + G x y * B2 (u x - u y) := by unfold f; ring
  simp_rw [h]
  exact (hG.mul_nonneg_const (by norm_num)).add (hG.mul_B2 u)

lemma positivePair_K : PositivePair (fun x y : Point => K (x - y)) := by
  have h (x y : Point) :
      K (x - y) = (1 / 3) * (1 * B2 (x.1 - y.1)) + (1 / 3) * (1 * B2 (x.2 - y.2)) +
        (1 * B2 (x.1 - y.1)) * B2 (x.2 - y.2) := by
    change (1 / 3 + B2 (x.1 - y.1)) * (1 / 3 + B2 (x.2 - y.2)) - 1 / 9 = _
    ring
  simp_rw [h]
  have h₁ := positivePair_one.mul_B2 (@Prod.fst ℝ ℝ)
  have h₂ := positivePair_one.mul_B2 (@Prod.snd ℝ ℝ)
  exact ((h₁.mul_nonneg_const (by norm_num)).add (h₂.mul_nonneg_const (by norm_num))).add
    (h₁.mul_B2 Prod.snd)

lemma PositivePair.entry_sq_le {α : Type*} {G : α → α → ℝ} (h : PositivePair G)
    (hs : ∀ x y, G x y = G y x) (x y : α) :
    (G x y)^2 ≤ G x x * G y y := by
  simpa [gram, pairTotal] using h.cauchy hs [(x, 1)] [(y, 1)]

lemma PositivePair.diag_nonneg {α : Type*} {G : α → α → ℝ} (h : PositivePair G) (x : α) :
    0 ≤ G x x := by
  simpa [gram, pairTotal] using h [(x, 1)]

/-- A positive pair kernel of bounded diagonal costs at most that diagonal per
insertion whose potential is nonpositive. -/
lemma PositivePair.entry_le_of_diag_le {α : Type*} {G : α → α → ℝ} (h : PositivePair G)
    (hs : ∀ x y, G x y = G y x) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ x, G x x ≤ C) (x y : α) : G x y ≤ C := by
  have ha := h.entry_sq_le hs x y
  have hb := mul_le_mul (hd x) (hd y) (h.diag_nonneg y) hC
  exact le_of_sq_le_sq (ha.trans (by simpa only [pow_two] using hb)) hC

end GreedyDiscrepancy.Torus
