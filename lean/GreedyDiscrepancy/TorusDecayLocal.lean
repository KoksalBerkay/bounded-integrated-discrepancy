import GreedyDiscrepancy.TorusDecayGram
import GreedyDiscrepancy.TorusDecayPacking
import GreedyDiscrepancy.TorusDecayWeights

set_option warningAsError true

namespace GreedyDiscrepancy.Torus

open Function MeasureTheory
open scoped BigOperators

/-- The density of interval centers at a given scale, divided by the mass of
the corresponding unnormalized interval quadratic. -/
noncomputable def centerWeight (q : ℝ) (d s : ℕ) (c : ℝ) : ℝ :=
  (6 / decayWidth s ^ 3) * decayWeight q d s c

lemma centerWeight_continuous (q : ℝ) (d s : ℕ) : Continuous (centerWeight q d s) :=
  continuous_const.mul (decayWeight_continuous q d s)

lemma centerWeight_bounds (q c : ℝ) (d s : ℕ) :
    0 ≤ centerWeight q d s c ∧ centerWeight q d s c ≤ 6 / decayWidth s ^ 3 := by
  have h : 0 ≤ 6 / decayWidth s ^ 3 := by positivity [decayWidth_pos s]
  exact ⟨mul_nonneg h (decayWeight_bounds q c d s).1,
    mul_le_of_le_one_right h (decayWeight_bounds q c d s).2⟩

private lemma continuous_finset_sum' {α X : Type*} [TopologicalSpace X]
    (S : Finset α) (F : α → X → ℝ) (hc : ∀ s ∈ S, Continuous (F s)) :
    Continuous fun t => ∑ s ∈ S, F s t := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : X => (0 : ℝ)))
  | @insert s S hs ih =>
    simp only [Finset.sum_insert hs]
    exact (hc s (Finset.mem_insert_self _ _)).add
      (ih fun u hu => hc u (Finset.mem_insert_of_mem hu))

lemma mean_finset_sum {α : Type*} (S : Finset α) (F : α → ℝ → ℝ)
    (hc : ∀ s ∈ S, Continuous (F s)) :
    mean (fun t => ∑ s ∈ S, F s t) = ∑ s ∈ S, mean (F s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mean_const]
  | @insert s S hs ih =>
    simp only [Finset.sum_insert hs]
    have hS : ∀ u ∈ S, Continuous (F u) :=
      fun u hu => hc u (Finset.mem_insert_of_mem hu)
    rw [mean_add (hc s (Finset.mem_insert_self _ _)) (continuous_finset_sum' S F hS), ih hS]

/-- Centering is constant after summing the weighted interval quadratics. -/
lemma centerWeight_balance (q x : ℝ) (d : ℕ) :
    ∑ s ∈ Finset.range (d + 1), mean (fun c =>
      centerWeight q d s c * arcQuadratic (decayWidth s) (c - decayWidth s / 2) x) = 1 := by
  have he (s : ℕ) : mean (fun c =>
      centerWeight q d s c * arcQuadratic (decayWidth s) (c - decayWidth s / 2) x) =
      conv (decayRho s) (decayWeight q d s) x := by
    rw [conv_comm (decayRho_periodic s) (decayWeight_periodic q d s), conv]
    congr 1
    funext c
    rw [arcQuadratic_eq (decayWidth_pos s).le (by linarith [decayWidth_le s]),
      sub_add_cancel]
    unfold centerWeight decayRho arcBump
    ring
  simp_rw [he]
  exact decayWeight_balance q x d

lemma centerWeight_mass (q : ℝ) (d : ℕ) :
    ∑ s ∈ Finset.range (d + 1), mean (fun c => centerWeight q d s c * (decayWidth s ^ 3 / 6)) =
      1 := by
  have he (s : ℕ) : (fun c => centerWeight q d s c * (decayWidth s ^ 3 / 6)) =
      decayWeight q d s := by
    funext c
    have h := (decayWidth_pos s).ne'
    unfold centerWeight
    field_simp
  simp_rw [he]
  have H := congrArg mean (funext fun x => decayWeight_balance q x d)
  rw [mean_finset_sum _ _ (fun s _ =>
    conv_continuous (decayRho_continuous s) (decayWeight_continuous q d s)), mean_const] at H
  have h (s : ℕ) := mean_conv (decayRho_continuous s) (decayWeight_continuous q d s)
    (decayWeight_periodic q d s)
  simp_rw [h, decayRho_mean, one_mul] at H
  exact H

/-- The interval comparison kernel before averaging over centers. -/
noncomputable def stripKernel (second : Bool) (L c : ℝ) (x y : Point) : ℝ :=
  arcCentered L (c - L / 2) (project second x) (project second y) *
    f (project (!second) x - project (!second) y)

lemma stripKernel_symm (second : Bool) (L c : ℝ) (x y : Point) :
    stripKernel second L c x y = stripKernel second L c y x := by
  unfold stripKernel
  rw [arcCentered_symm, ← neg_sub (project (!second) y) (project (!second) x), f_even]

lemma stripKernel_positive (second : Bool) {L : ℝ} (hL : 0 < L) (c : ℝ) :
    PositivePair (stripKernel second L c) :=
  (positivePair_arcCentered hL (c - L / 2) (project second)).mul_f (project (!second))

lemma stripKernel_continuous_center (second : Bool) {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1)
    (x y : Point) : Continuous fun c => stripKernel second L c x y :=
  (arcCentered_continuous_comp hL hL' (continuous_id.sub continuous_const)
    continuous_const continuous_const).mul continuous_const

/-- The positive mixture of centered axial interval comparison kernels. -/
noncomputable def localizedKernel (second : Bool) (q : ℝ) (d : ℕ) (x y : Point) : ℝ :=
  ∑ s ∈ Finset.range (d + 1), mean (fun c =>
    centerWeight q d s c * stripKernel second (decayWidth s) c x y)

lemma localizedKernel_symm (second : Bool) (q : ℝ) (d : ℕ) (x y : Point) :
    localizedKernel second q d x y = localizedKernel second q d y x := by
  unfold localizedKernel
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  funext c
  rw [stripKernel_symm]

lemma gram_finset_sum {α β : Type*} (S : Finset β) (G : β → α → α → ℝ)
    (xs ys : List (α × ℝ)) :
    gram (fun x y => ∑ s ∈ S, G s x y) xs ys = ∑ s ∈ S, gram (G s) xs ys := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [gram, pairTotal]
  | @insert s S hs ih => simp only [Finset.sum_insert hs, gram_add, ih]

lemma localizedKernel_positive (second : Bool) (q : ℝ) (d : ℕ) :
    PositivePair (localizedKernel second q d) := by
  intro xs
  unfold localizedKernel
  rw [gram_finset_sum]
  apply Finset.sum_nonneg
  intro s _
  apply positivePair_mean _ _ xs
  · intro x y
    exact ((centerWeight_continuous q d s).mul (stripKernel_continuous_center second
      (decayWidth_pos s) (by linarith [decayWidth_le s]) x y)).intervalIntegrable _ _
  · intro c
    exact (stripKernel_positive second (decayWidth_pos s) c).mul_nonneg_const
      (centerWeight_bounds q c d s).1

private noncomputable def stripChord (second : Bool) (L c : ℝ) (x y : Point) : ℝ :=
  (2 * arcGreen L (c - L / 2) (project second x) (project second y) -
    arcQuadratic L (c - L / 2) (project second x)) *
    f (project (!second) x - project (!second) y)

private lemma stripChord_continuous (second : Bool) {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1)
    (x y : Point) : Continuous fun c => stripChord second L c x y :=
  ((continuous_const.mul (arcGreen_continuous_comp hL hL'
    (continuous_id.sub continuous_const) continuous_const continuous_const)).sub
    (arcQuadratic_continuous_comp hL.le hL' (continuous_id.sub continuous_const)
      continuous_const)).mul continuous_const

lemma localizedKernel_eq_chord (second : Bool) (q : ℝ) (d : ℕ) (x y : Point) :
    localizedKernel second q d x y =
      ∑ s ∈ Finset.range (d + 1), mean (fun c =>
        centerWeight q d s c * stripChord second (decayWidth s) c x y) := by
  let A (s : ℕ) (c : ℝ) := centerWeight q d s c * stripChord second (decayWidth s) c x y
  let B (s : ℕ) (c : ℝ) :=
    centerWeight q d s c * arcQuadratic (decayWidth s) (c - decayWidth s / 2) (project second y)
  let C (s : ℕ) (c : ℝ) := centerWeight q d s c * (decayWidth s ^ 3 / 6)
  let F := f (project (!second) x - project (!second) y)
  have he (s : ℕ) : mean (fun c =>
      centerWeight q d s c * stripKernel second (decayWidth s) c x y) =
      mean (A s) + (mean (C s) - mean (B s)) * F := by
    have hL := decayWidth_pos s
    have hL' : decayWidth s ≤ 1 := by linarith [decayWidth_le s]
    have ha : Continuous (A s) := (centerWeight_continuous q d s).mul
      (stripChord_continuous second hL hL' x y)
    have hb : Continuous (B s) := (centerWeight_continuous q d s).mul
      (arcQuadratic_continuous_comp hL.le hL' (continuous_id.sub continuous_const) continuous_const)
    have hc : Continuous (C s) := (centerWeight_continuous q d s).mul continuous_const
    rw [show (fun c => centerWeight q d s c * stripKernel second (decayWidth s) c x y) =
      (fun c => A s c + (C s c - B s c) * F) by
        funext c
        unfold A B C F stripKernel stripChord arcCentered
        ring]
    have hcb : Continuous (fun c => (C s c - B s c) * F) :=
      (hc.sub hb).mul continuous_const
    rw [mean_add ha hcb, mean_mul_right, mean_sub hc hb]
  unfold localizedKernel
  simp_rw [he, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
  rw [show ∑ s ∈ Finset.range (d + 1), mean (C s) = 1 from centerWeight_mass q d,
    show ∑ s ∈ Finset.range (d + 1), mean (B s) = 1 from centerWeight_balance q _ d]
  ring

private lemma sum_map_finset {α β : Type*} (xs : List α) (S : Finset β) (F : β → α → ℝ) :
    (xs.map fun x => ∑ s ∈ S, F s x).sum = ∑ s ∈ S, (xs.map (F s)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- The localized comparison has nonpositive potential at every greedy insertion. -/
theorem localizedKernel_step_nonpos {xs : List Point} {z : Point} (hz : IsStep K xs z)
    (second : Bool) (q : ℝ) (d : ℕ) :
    (xs.map (localizedKernel second q d z)).sum ≤ 0 := by
  change (xs.map fun y => localizedKernel second q d z y).sum ≤ 0
  simp_rw [localizedKernel_eq_chord]
  rw [sum_map_finset]
  apply Finset.sum_nonpos
  intro s _
  have hL := decayWidth_pos s
  have hL' : decayWidth s < 1 := by linarith [decayWidth_le s]
  rw [← mean_sum_map xs (fun y c => centerWeight q d s c *
      stripChord second (decayWidth s) c z y) (fun y _ => (centerWeight_continuous q d s).mul
    (stripChord_continuous second hL hL'.le z y))]
  rw [← mean_const 0]
  refine mean_mono ?_ continuous_const ?_
  · exact continuous_sum_map xs _ fun y _ => (centerWeight_continuous q d s).mul
      (stripChord_continuous second hL hL'.le z y)
  intro c
  rw [sum_map_mul_left]
  apply mul_nonpos_of_nonneg_of_nonpos (centerWeight_bounds q c d s).1
  have he := step_arc_chord_nonpos hz second hL hL' (c - decayWidth s / 2)
  cases second <;> exact he

private noncomputable def scaleCost (second : Bool) (q : ℝ) (d s : ℕ) (z : Point) : ℝ :=
  mean (fun c => centerWeight q d s c *
    (arcQuadratic (decayWidth s) (c - decayWidth s / 2) (project second z) / decayWidth s))

private lemma localized_diag_le (second : Bool) (q : ℝ) (d : ℕ) (z : Point) :
    localizedKernel second q d z z ≤ ∑ s ∈ Finset.range (d + 1), scaleCost second q d s z := by
  rw [localizedKernel_eq_chord]
  apply Finset.sum_le_sum
  intro s _
  have hL := decayWidth_pos s
  have hL' : decayWidth s ≤ 1 := by linarith [decayWidth_le s]
  apply mean_mono ((centerWeight_continuous q d s).mul
    (stripChord_continuous second hL hL' z z))
    ((centerWeight_continuous q d s).mul
      ((arcQuadratic_continuous_comp hL.le hL' (continuous_id.sub continuous_const)
        continuous_const).div_const _))
  intro c
  apply mul_le_mul_of_nonneg_left _ (centerWeight_bounds q c d s).1
  change stripChord second (decayWidth s) c z z ≤
    arcQuadratic (decayWidth s) (c - decayWidth s / 2) (project second z) / decayWidth s
  rw [stripChord, sub_self, f_zero, arcGreen_diag hL]
  linarith [(arcQuadratic_bounds hL.le (c - decayWidth s / 2) (project second z)).1]

private lemma scaleCost_le (second : Bool) (q : ℝ) (d s : ℕ) (z : Point) :
    scaleCost second q d s z ≤ 1 / decayWidth s := by
  have hL := decayWidth_pos s
  have hL' : decayWidth s < 1 := by linarith [decayWidth_le s]
  simp_rw [scaleCost, arcQuadratic_eq hL.le hL'.le, sub_add_cancel]
  let D := fun c => arcBump (decayWidth s) (project second z - c) / decayWidth s
  have hD : Continuous D := ((arcBump_continuous _).comp
    (continuous_const.sub continuous_id)).div_const _
  have hle := mean_mono ((centerWeight_continuous q d s).mul hD) (continuous_const.mul hD)
    (fun c => mul_le_mul_of_nonneg_right (centerWeight_bounds q c d s).2
      (div_nonneg (arcBump_nonneg _ _) hL.le))
  change mean (fun c => centerWeight q d s c * D c) ≤
    mean (fun c => (6 / decayWidth s ^ 3) * D c) at hle
  rw [mean_mul] at hle
  have hd : mean D = (decayWidth s ^ 3 / 6) / decayWidth s := by
    unfold D mean
    rw [intervalIntegral.integral_div, ← mean, mean_reflect (arcBump_periodic _), arcBump_mean hL hL']
  rw [hd] at hle
  exact hle.trans_eq (by field_simp)

private lemma scaleCost_zero (second : Bool) (q : ℝ) (d s : ℕ) (z : Point)
    (hz : 5 * decayWidth (s + 1) ≤ cdist (project second z - q)) :
    scaleCost second q d (s + 1) z = 0 := by
  have hL := decayWidth_pos (s + 1)
  have hL' : decayWidth (s + 1) ≤ 1 := by linarith [decayWidth_le (s + 1)]
  unfold scaleCost
  rw [← mean_const 0]
  congr 1
  funext c
  by_cases hc : (9 / 2) * decayWidth (s + 1) ≤ cdist (c - q)
  · simp [centerWeight, decayWeight_zero q c d s hc]
  · have hd := cdist_add_le (project second z - c) (c - q)
    rw [show project second z - c + (c - q) = project second z - q by ring] at hd
    have h := arcBump_zero hL.le (by linarith [lt_of_not_ge hc] :
      decayWidth (s + 1) / 2 ≤ cdist (project second z - c))
    rw [arcQuadratic_eq hL.le hL', sub_add_cancel]
    change centerWeight q d (s + 1) c * (arcBump _ _ / _) = _
    rw [h, zero_div, mul_zero]

private lemma inv_width_sum_le (d : ℕ) :
    ∑ s ∈ Finset.range (d + 1), 1 / decayWidth s ≤ 2 / decayWidth d := by
  induction d with
  | zero => norm_num [decayWidth]
  | succ d ih =>
    rw [Finset.sum_range_succ, decayWidth_succ]
    have h := decayWidth_pos d
    field_simp at ih ⊢
    linarith

private lemma localized_seed_bound (second : Bool) (q : ℝ) (d : ℕ) (xs : List Point) :
    pairTotal xs xs (localizedKernel second q d) ≤ 2 / decayWidth d * (xs.length : ℝ)^2 := by
  have hd (z : Point) : localizedKernel second q d z z ≤ 2 / decayWidth d :=
    (localized_diag_le second q d z).trans
      ((Finset.sum_le_sum fun s _ => scaleCost_le second q d s z).trans (inv_width_sum_le d))
  have he := (localizedKernel_positive second q d).entry_le_of_diag_le
    (localizedKernel_symm second q d) (by positivity [decayWidth_pos d]) hd
  calc
    _ ≤ pairTotal xs xs (fun _ _ => 2 / decayWidth d) :=
      pairTotal_le _ _ (fun x _ y _ => he x y)
    _ = _ := by simp only [pairTotal, sum_map_const]; ring

private lemma localized_energy_insertions {init xs : List Point} (hxs : GreedyFrom K init xs)
    (second : Bool) (q : ℝ) (d : ℕ) :
    pairTotal xs xs (localizedKernel second q d) ≤
      2 / decayWidth d * (init.length : ℝ)^2 +
      ((inserted init xs).map fun z => localizedKernel second q d z z).sum := by
  induction hxs with
  | base => simpa [inserted] using localized_seed_bound second q d init
  | @step ys z hys hz ih =>
    rw [pairTotal_cons (localizedKernel_symm second q d), inserted_cons hys]
    simp only [List.map_cons, List.sum_cons]
    linarith [localizedKernel_step_nonpos hz second q d]

private lemma sum_map_indicator {α : Type*} (xs : List α) (p : α → Bool) (A : ℝ) :
    (xs.map fun x => if p x then A else (0 : ℝ)).sum = (xs.countP p : ℝ) * A := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih, Nat.cast_add, add_mul, add_comm]

private lemma fract_le_of_cdist_le {x q R : ℝ} (hR : 2 * R < 1)
    (hx : cdist (x - q) ≤ R) : Int.fract (x - (q - R)) ≤ 2 * R := by
  obtain ⟨k, hk⟩ := exists_cdist_lift (x - q)
  have hh := abs_le.mp (hk ▸ hx : |x - q - (k : ℝ)| ≤ R)
  have he : Int.fract (x - (q - R)) = x - q - (k : ℝ) + R := by
    rw [Int.fract_eq_iff]
    exact ⟨by linarith [hh.1], by linarith [hh.2], k, by ring⟩
  rw [he]
  linarith [hh.2]

private lemma scaleCost_inserted_le {init xs : List Point} (hxs : GreedyFrom K init xs)
    (second : Bool) (q : ℝ) (d s : ℕ) :
    ((inserted init xs).map (scaleCost second q d s)).sum ≤
      1 / decayWidth s + 30 * xs.length := by
  have hL := decayWidth_pos s
  rcases s with _ | s
  · have hcount : ((inserted init xs).length : ℝ) ≤ xs.length := by
      have h := List.length_take_le (l := xs) (i := xs.length - init.length)
      exact_mod_cast (h.trans (Nat.sub_le _ _))
    have h := sum_map_le (inserted init xs) (fun z _ => scaleCost_le second q d 0 z)
    rw [sum_map_const] at h
    apply h.trans
    have hn : (0 : ℝ) ≤ xs.length := by positivity
    norm_num [decayWidth]
    linarith
  · let L := decayWidth (s + 1)
    have hL' : L ≤ 1 / 16 := by
      dsimp [L]
      rw [decayWidth_succ]
      linarith [decayWidth_le s]
    let p := fun z => decide (Int.fract (project second z - (q - 5 * L)) ≤ 2 * (5 * L))
    have hbound := sum_map_le (inserted init xs) (g := scaleCost second q d (s + 1))
      (h := fun z => if p z then 1 / L else 0) (by
        intro z _
        by_cases hz : p z = true
        · simp only [hz, if_true]
          exact scaleCost_le second q d (s + 1) z
        · have hh : 5 * L ≤ cdist (project second z - q) := by
            by_contra! he
            exact hz (decide_eq_true (fract_le_of_cdist_le (by linarith : 2 * (5 * L) < 1) he.le))
          simp [hz, scaleCost_zero second q d s z hh])
    rw [sum_map_indicator] at hbound
    have hc := inserted_arc_count_le hxs second (q - 5 * L)
      (show 0 ≤ 2 * (5 * L) by positivity)
    change ((inserted init xs).countP p : ℝ) ≤ 1 + 26 / 9 * xs.length * (2 * (5 * L)) at hc
    apply hbound.trans
    have h1 := mul_le_mul_of_nonneg_right hc (show 0 ≤ 1 / L by positivity)
    apply h1.trans
    change (1 + 26 / 9 * (xs.length : ℝ) * (2 * (5 * L))) * (1 / L) ≤
      1 / L + 30 * (xs.length : ℝ)
    have hL0 : L ≠ 0 := ne_of_gt hL
    rw [add_mul]
    have he : (26 / 9 * (xs.length : ℝ) * (2 * (5 * L))) * (1 / L) =
        (260 / 9) * xs.length := by
      field_simp
      ring
    rw [he]
    linarith [show (0 : ℝ) ≤ xs.length by positivity]

/-- Localized chord energy. The kernel is normalized so that the sum of its
quadratic centering terms is one. -/
theorem localized_energy_bound {init xs : List Point} (hxs : GreedyFrom K init xs)
    (second : Bool) (q : ℝ) (d : ℕ) :
    0 ≤ pairTotal xs xs (localizedKernel second q d) ∧
    pairTotal xs xs (localizedKernel second q d) ≤
      2 * ((init.length : ℝ)^2 + 1) / decayWidth d + 30 * xs.length * (d + 1) := by
  constructor
  · rw [← gram_ones]
    exact localizedKernel_positive second q d _
  · apply (localized_energy_insertions hxs second q d).trans
    have hdiag := sum_map_le (inserted init xs) (fun z _ => localized_diag_le second q d z)
    rw [sum_map_finset] at hdiag
    have hsum := (Finset.sum_le_sum fun s (_ : s ∈ Finset.range (d + 1)) =>
      scaleCost_inserted_le hxs second q d s)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at hsum
    have he : 2 * ((init.length : ℝ)^2 + 1) / decayWidth d =
        2 / decayWidth d * (init.length : ℝ)^2 + 2 / decayWidth d := by ring
    rw [he]
    linarith [inv_width_sum_le d]

end GreedyDiscrepancy.Torus
