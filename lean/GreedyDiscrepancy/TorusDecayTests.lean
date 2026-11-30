import GreedyDiscrepancy.TorusDecayLocal

set_option warningAsError true

namespace GreedyDiscrepancy.Torus

open Function MeasureTheory

/-- The pair of coordinates in the order used by an axial comparison. -/
def axisPoint (second : Bool) (r v : ℝ) : Point := if second then (v, r) else (r, v)

@[simp] lemma project_axisPoint (second : Bool) (r v : ℝ) :
    project second (axisPoint second r v) = r := by cases second <;> rfl

@[simp] lemma other_project_axisPoint (second : Bool) (r v : ℝ) :
    project (!second) (axisPoint second r v) = v := by cases second <;> rfl

/-- Tent smoothing width at a given depth. -/
noncomputable def decayMesh (d : ℕ) : ℝ := decayWidth d / 8

lemma decayMesh_pos (d : ℕ) : 0 < decayMesh d := by unfold decayMesh; positivity [decayWidth_pos d]

lemma decayMesh_le (d : ℕ) : decayMesh d ≤ 1 / 64 := by
  unfold decayMesh
  linarith [decayWidth_le d]

lemma decayMesh_succ (d : ℕ) : decayMesh (d + 1) = decayMesh d / 2 := by
  unfold decayMesh
  rw [decayWidth_succ]
  ring

lemma decayWidth_eq_mesh (d : ℕ) : decayWidth d = 8 * decayMesh d := by unfold decayMesh; ring

lemma PositivePair.abs_gram_le {α : Type*} {G : α → α → ℝ} (h : PositivePair G)
    (hs : ∀ x y, G x y = G y x) (xs ys : List (α × ℝ)) :
    |gram G xs ys| ≤ Real.sqrt (gram G xs xs) * Real.sqrt (gram G ys ys) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (h xs), Real.sq_sqrt (h ys)]
  exact h.cauchy hs xs ys

private lemma arcCentered_diag_le {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1) (a r : ℝ) :
    arcCentered L a r r ≤ L := by
  have h := arcQuadratic_bounds hL.le a r
  rw [arcCentered, arcGreen_diag hL]
  have hdiv : arcQuadratic L a r / L ≤ L / 4 := (div_le_iff₀ hL).mpr (by nlinarith [h.2])
  have hc : L^3 ≤ L := by
    calc
      L^3 = L * L * L := by ring
      _ ≤ L * L * 1 := mul_le_mul_of_nonneg_left hL' (by positivity)
      _ ≤ L := by simpa using mul_le_mul_of_nonneg_left hL' hL.le
  linarith

private noncomputable def stripEval (xs : List Point) (second : Bool) (L c r v : ℝ) : ℝ :=
  (xs.map fun x => stripKernel second L c (axisPoint second r v) x).sum

private noncomputable def sliceTest (xs : List Point) (second : Bool) (L c r : ℝ)
    (u : ℝ → ℝ) : ℝ :=
  (xs.map fun x => arcCentered L (c - L / 2) r (project second x) * u (project (!second) x)).sum

private lemma stripEval_eq_sliceTest (xs : List Point) (second : Bool) (L c r v : ℝ) :
    stripEval xs second L c r v = sliceTest xs second L c r (fun y => f (v - y)) := by
  simp only [stripEval, sliceTest, stripKernel, project_axisPoint, other_project_axisPoint]

private lemma stripEval_abs_le (xs : List Point) (second : Bool)
    {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1) (c r v : ℝ) :
    |stripEval xs second L c r v| ≤ Real.sqrt L *
      Real.sqrt (pairTotal xs xs (stripKernel second L c)) := by
  let G := stripKernel second L c
  let x := axisPoint second r v
  have hg := stripKernel_positive second hL c
  have hc := hg.abs_gram_le (stripKernel_symm second L c) [(x, 1)] (xs.map fun y => (y, 1))
  have he : gram G [(x, 1)] (xs.map fun y => (y, 1)) = stripEval xs second L c r v := by
    rw [show [(x, (1 : ℝ))] = [x].map (fun y => (y, 1)) by rfl, gram_ones]
    simp [pairTotal, stripEval, G, x]
  have hd : gram G [(x, 1)] [(x, 1)] = G x x := by simp [gram, pairTotal]
  rw [he, hd, gram_ones] at hc
  apply hc.trans
  apply mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt _) (Real.sqrt_nonneg _)
  have h := arcCentered_diag_le hL hL' (c - L / 2) r
  simp only [G, x, stripKernel, project_axisPoint, other_project_axisPoint, sub_self, f_zero]
  linarith

private lemma gram_two_ones {α : Type*} (G : α → α → ℝ) (x y : α) (xs : List α) :
    gram G [(x, 1), (y, -1)] (xs.map fun z => (z, 1)) =
      (xs.map (G x)).sum - (xs.map (G y)).sum := by
  rw [show [(x, (1 : ℝ)), (y, -1)] = [(x, 1)] ++ [(y, -1)] by rfl, gram_append_left,
    show [(y, (-1 : ℝ))] = ([(y, 1)] : List (α × ℝ)).map
      (fun z => (z.1, (-1 : ℝ) * z.2)) by simp, gram_scale_left]
  have h (z : α) := gram_ones G [z] xs
  simp only [List.map_cons, List.map_nil, pairTotal, List.sum_cons, List.sum_nil, add_zero] at h
  rw [h x, h y, neg_one_mul, sub_eq_add_neg]

private lemma stripEval_diff_abs_le (xs : List Point) (second : Bool)
    {h : ℝ} (hh : 0 < h) (hL' : 8 * h ≤ 1) (c r v t : ℝ) (ht : |t| ≤ h) :
    |stripEval xs second (8 * h) c r (v + t) - stripEval xs second (8 * h) c r v| ≤
      4 * h * Real.sqrt (pairTotal xs xs (stripKernel second (8 * h) c)) := by
  let L := 8 * h
  let G := stripKernel second L c
  let x := axisPoint second r (v + t)
  let y := axisPoint second r v
  have hL : 0 < L := by dsimp [L]; positivity
  have hg := stripKernel_positive second hL c
  have hc := hg.abs_gram_le (stripKernel_symm second L c) [(x, 1), (y, -1)]
    (xs.map fun z => (z, 1))
  rw [gram_two_ones G, gram_ones] at hc
  apply hc.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have he : gram G [(x, 1), (y, -1)] [(x, 1), (y, -1)] =
      arcCentered L (c - L / 2) r r * (2 * (f 0 - f t)) := by
    have H : G y x = G x y := stripKernel_symm second L c y x
    simp only [gram, pairTotal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    change _ = _
    rw [H]
    simp only [G, x, y, stripKernel, project_axisPoint, other_project_axisPoint, sub_self,
      add_sub_cancel_left]
    ring
  rw [he]
  have hd := (positivePair_arcCentered hL (c - L / 2) (id : ℝ → ℝ)).diag_nonneg r
  change 0 ≤ arcCentered L (c - L / 2) r r at hd
  have ht' : 0 ≤ f 0 - f t := by rw [f_zero]; exact sub_nonneg.mpr (f_bounds t).2
  have hb : f 0 - f t ≤ h := by
    have ha := (abs_le.mp (abs_f_sub_le 0 t)).1
    rw [zero_sub, f_even] at ha
    linarith [(cdist_le_abs t).trans ht]
  have hu := mul_le_mul (arcCentered_diag_le hL hL' (c - L / 2) r)
    (show 2 * (f 0 - f t) ≤ 2 * h by linarith) (by positivity) hL.le
  calc
    _ ≤ Real.sqrt (L * (2 * h)) := Real.sqrt_le_sqrt hu
    _ = 4 * h := by
      have hsq : L * (2 * h) = (4 * h)^2 := by dsimp [L]; ring
      rw [hsq, Real.sqrt_sq (by positivity)]

private lemma sliceTest_const_le (xs : List Point) (second : Bool) {L : ℝ}
    (hL : 0 < L) (hL' : L ≤ 1) (c r : ℝ) :
    |sliceTest xs second L c r (fun _ => 1)| ≤ 3 * Real.sqrt L *
      Real.sqrt (pairTotal xs xs (stripKernel second L c)) := by
  let V := stripEval xs second L c r
  let R := Real.sqrt L * Real.sqrt (pairTotal xs xs (stripKernel second L c))
  have hV : Continuous V := by
    change Continuous (fun v => stripEval xs second L c r v)
    simp_rw [stripEval_eq_sliceTest, sliceTest]
    exact continuous_sum_map _ _ (fun x _ =>
      continuous_const.mul (f_continuous.comp (continuous_id.sub continuous_const)))
  have hb (v : ℝ) := abs_le.mp (stripEval_abs_le xs second hL hL' c r v)
  have hm : -R ≤ mean V ∧ mean V ≤ R := by
    constructor
    · rw [← mean_const (-R)]
      exact mean_mono continuous_const hV fun v => (hb v).1
    · rw [← mean_const R]
      exact mean_mono hV continuous_const fun v => (hb v).2
  have he : mean V = (1 / 3) * sliceTest xs second L c r (fun _ => 1) := by
    change mean (fun v => stripEval xs second L c r v) = _
    simp_rw [stripEval_eq_sliceTest, sliceTest, mul_one]
    rw [mean_sum_map xs (fun x v =>
      arcCentered L (c - L / 2) r (project second x) * f (v - project (!second) x)) (by
        intro x _
        exact continuous_const.mul (f_continuous.comp (continuous_id.sub continuous_const)))]
    simp_rw [mean_mul, mean_shift f_periodic, show mean f = 1 / 3 from integral_f,
      mul_comm _ (1 / 3 : ℝ), sum_map_mul_left]
  rw [he] at hm
  apply abs_le.mpr
  rw [mul_assoc]
  change -(3 * R) ≤ _ ∧ _ ≤ 3 * R
  constructor <;> linarith [hm.1, hm.2]

private lemma abs_second_diff_le {A B C R : ℝ}
    (ha : |A| ≤ R) (hb : |B| ≤ R) (hc : |C| ≤ R) : |A + B - 2 * C| ≤ 4 * R := by
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]

private lemma density_of_second_diff {a b C : ℝ} (hC : C ≠ 0) (h : a = C * (1 - b)) :
    b = 1 - a / C := by
  rw [h, mul_div_cancel_left₀ _ hC]
  ring

private lemma sliceTest_tent_le (xs : List Point) (second : Bool)
    {h : ℝ} (hh : 0 < h) (hL' : 8 * h ≤ 1) (c r v b : ℝ) (hb : h / 2 ≤ b)
    (hb' : b ≤ h) :
    |sliceTest xs second (8 * h) c r (fun y => tent b (v - y))| ≤
      (32 / h) * Real.sqrt (pairTotal xs xs (stripKernel second (8 * h) c)) := by
  let L := 8 * h
  let E := pairTotal xs xs (stripKernel second L c)
  let V := stripEval xs second L c r
  let C := sliceTest xs second L c r (fun _ => 1)
  have hbp : 0 < b := by linarith
  have he (y : ℝ) :
      tent b (v - y) = 1 - (f (v + b - y) + f (v - b - y) - 2 * f (v - y)) / (2 * b^2) := by
    have h := f_second_difference hbp (by linarith) (v - y)
    rw [show v - y + b = v + b - y by ring, show v - y - b = v - b - y by ring] at h
    exact density_of_second_diff (by positivity) h
  have hm :
      sliceTest xs second L c r (fun y => tent b (v - y)) =
        C - (V (v + b) + V (v - b) - 2 * V v) / (2 * b^2) := by
    simp only [C, V, stripEval_eq_sliceTest, sliceTest, he]
    have he' (a p q u : ℝ) : a * (1 - (p + q - 2 * u) / (2 * b^2)) =
        a * 1 - (2 * b^2)⁻¹ * (a * p + a * q - 2 * (a * u)) := by
      rw [div_eq_mul_inv]
      ring
    simp only [he', sum_map_sub, sum_map_add, sum_map_mul_left]
    ring
  have h₁ := stripEval_diff_abs_le xs second hh hL' c r v b (by rwa [abs_of_pos hbp])
  have h₂ := stripEval_diff_abs_le xs second hh hL' c r v (-b) (by rwa [abs_neg, abs_of_pos hbp])
  change |V (v + b) - V v| ≤ 4 * h * Real.sqrt E at h₁
  rw [← sub_eq_add_neg] at h₂
  change |V (v - b) - V v| ≤ 4 * h * Real.sqrt E at h₂
  have hΔ : |V (v + b) + V (v - b) - 2 * V v| ≤ 8 * h * Real.sqrt E := by
    rw [show V (v + b) + V (v - b) - 2 * V v =
      (V (v + b) - V v) + (V (v - b) - V v) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hc := sliceTest_const_le xs second (show 0 < L by dsimp [L]; positivity) hL' c r
  change |C| ≤ 3 * Real.sqrt L * Real.sqrt E at hc
  rw [show 8 * h = L by rfl, hm]
  calc
    _ ≤ |C| + |(V (v + b) + V (v - b) - 2 * V v) / (2 * b^2)| := abs_sub _ _
    _ ≤ 3 * Real.sqrt L * Real.sqrt E + (8 * h * Real.sqrt E) / (2 * b^2) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * b^2)]
      exact add_le_add hc (div_le_div_of_nonneg_right hΔ (by positivity))
    _ ≤ (32 / h) * Real.sqrt E := by
      have hdiv : 8 * h / (2 * b^2) ≤ 16 / h := by
        apply (div_le_div_iff₀ (by positivity) hh).mpr
        nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ h / 2) hb 2]
      have hs : Real.sqrt L ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hL'
      have hi : 1 ≤ 1 / h := (le_div_iff₀ hh).mpr (by linarith)
      have hcoef : 3 * Real.sqrt L + 8 * h / (2 * b^2) ≤ 32 / h := by
        simp only [div_eq_mul_inv, one_mul] at hdiv hi ⊢
        linarith
      rw [show 3 * Real.sqrt L * Real.sqrt E + 8 * h * Real.sqrt E / (2 * b^2) =
        (3 * Real.sqrt L + 8 * h / (2 * b^2)) * Real.sqrt E by ring]
      exact mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)

/-- The sum tested against a difference of successive tent densities in the
localized coordinate, with an arbitrary test in the transverse coordinate. -/
noncomputable def tentDetail (xs : List Point) (second : Bool) (h q : ℝ) (u : ℝ → ℝ) : ℝ :=
  (xs.map fun x => (tent (h / 2) (q - project second x) - tent h (q - project second x)) *
    u (project (!second) x)).sum

private lemma arcCentered_second_diff {h L c q r : ℝ} (hr : 0 < r) (hrh : r ≤ h)
    (hL : L = 8 * h) (hL' : L < 1)
    (hc : |q - c| ≤ h) (y : ℝ) :
    arcCentered L (c - L / 2) (q + r) y +
      arcCentered L (c - L / 2) (q - r) y - 2 * arcCentered L (c - L / 2) q y =
    f (q + r - y) + f (q - r - y) - 2 * f (q - y) := by
  let a := c - L / 2
  have hLp : 0 < L := by linarith
  have hf (z : ℝ) (hz : |z - c| ≤ 2 * h) :
      arcCentered L a z y = f (z - y) - ((1 - (z - a) / L) * f (a - y) +
        (z - a) / L * f (a + L - y)) - arcQuadratic L a y + L^3 / 6 := by
    have ha := abs_le.mp hz
    have hfr : Int.fract (z - a) = z - a := Int.fract_eq_self.mpr
      ⟨by dsimp [a]; linarith [ha.1], by dsimp [a]; linarith [ha.2]⟩
    have hzr : Int.fract (z - a) ≤ L := by rw [hfr]; dsimp [a]; linarith [ha.2]
    have h := arc_chord_difference hLp hL' a z y hzr
    rw [hfr] at h
    unfold arcCentered
    linarith
  have hx := abs_le.mp hc
  change arcCentered L a (q + r) y + arcCentered L a (q - r) y -
    2 * arcCentered L a q y = _
  rw [hf (q + r) (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩),
    hf (q - r) (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩),
    hf q (hc.trans (by linarith))]
  ring

private lemma tentDetail_local_le (xs : List Point) (second : Bool)
    {h : ℝ} (hh : 0 < h) (hL' : 8 * h < 1) (c q : ℝ)
    (hc : cdist (c - q) ≤ h) (u : ℝ → ℝ) {M : ℝ}
    (hM : ∀ r, |sliceTest xs second (8 * h) c r u| ≤ M) :
    |tentDetail xs second h q u| ≤ (10 / h^2) * M := by
  obtain ⟨k, hk⟩ := exists_cdist_lift (q - c)
  have hhcd : cdist (q - c) = cdist (c - q) := by
    rw [← neg_sub c q, cdist_even]
  rw [hhcd] at hk
  let Q := q - (k : ℝ)
  have hQ : |Q - c| ≤ h := by
    rw [show Q - c = q - c - (k : ℝ) by dsimp [Q]; ring, hk]
    exact hc
  have ht (b z : ℝ) : tent b (q - z) = tent b (Q - z) := by
    have h := (tent_periodic b).int_mul k (Q - z)
    rw [show q - z = Q - z + k by dsimp [Q]; ring]
    simpa only [zsmul_eq_mul, mul_one] using h
  let g (r y : ℝ) := arcCentered (8 * h) (c - 8 * h / 2) r y
  let V (r : ℝ) := sliceTest xs second (8 * h) c r u
  let Δ (b : ℝ) := V (Q + b) + V (Q - b) - 2 * V Q
  have hband (b : ℝ) (hb : 0 < b) (hb' : b ≤ h) (y : ℝ) :
      tent b (q - y) = 1 - (g (Q + b) y + g (Q - b) y - 2 * g Q y) / (2 * b^2) := by
    have h := f_second_difference hb (by linarith) (Q - y)
    rw [show Q - y + b = Q + b - y by ring, show Q - y - b = Q - b - y by ring,
      ← arcCentered_second_diff hb hb' rfl hL' hQ y] at h
    rw [ht]
    have hd : 2 * b^2 ≠ 0 := by positivity
    exact density_of_second_diff hd h
  have he : tentDetail xs second h q u = Δ h / (2 * h^2) - Δ (h / 2) / (2 * (h / 2)^2) := by
    unfold tentDetail
    simp_rw [hband h hh le_rfl, hband (h / 2) (by positivity) (by linarith)]
    have hmul (a b d A B D w : ℝ) :
        ((1 - (a + b - 2 * d) / (2 * (h / 2)^2)) -
          (1 - (A + B - 2 * D) / (2 * h^2))) * w =
          (2 * h^2)⁻¹ * (A*w + B*w - 2*(D*w)) -
            (2 * (h / 2)^2)⁻¹ * (a*w + b*w - 2*(d*w)) := by ring
    simp only [hmul, sum_map_sub, sum_map_add, sum_map_mul_left]
    dsimp only [Δ, V, sliceTest, g]
    ring
  have hd (b : ℝ) : |Δ b| ≤ 4 * M :=
    abs_second_diff_le (hM (Q + b)) (hM (Q - b)) (hM Q)
  rw [he]
  calc
    _ ≤ |Δ h / (2 * h^2)| + |Δ (h / 2) / (2 * (h / 2)^2)| := abs_sub _ _
    _ ≤ (4 * M) / (2 * h^2) + (4 * M) / (2 * (h / 2)^2) := by
      simp_rw [abs_div]
      rw [abs_of_pos (by positivity : 0 < 2 * h^2),
        abs_of_pos (by positivity : 0 < 2 * (h / 2)^2)]
      exact add_le_add (div_le_div_of_nonneg_right (hd _) (by positivity))
        (div_le_div_of_nonneg_right (hd _) (by positivity))
    _ = _ := by field_simp; ring

private lemma local_mass_bound (xs : List Point) (second : Bool) (q : ℝ) (d : ℕ)
    (A M : ℝ) (hM : 0 ≤ M)
    (hloc : ∀ c, cdist (c - q) ≤ decayMesh d →
      |A| ≤ M * Real.sqrt (pairTotal xs xs (stripKernel second (decayWidth d) c))) :
    |A| ≤ (10 * decayMesh d * M) * Real.sqrt (pairTotal xs xs (localizedKernel second q d)) := by
  let h := decayMesh d
  let L := decayWidth d
  let G := localizedKernel second q d
  let I (c : ℝ) := pairTotal xs xs (stripKernel second L c)
  have hh : 0 < h := decayMesh_pos d
  have hh' : h ≤ 1 / 2 := by linarith [decayMesh_le d]
  have hL : 0 < L := decayWidth_pos d
  have hL' : L ≤ 1 := by linarith [decayWidth_le d]
  have hLh : L = 8 * h := decayWidth_eq_mesh d
  have hI (c : ℝ) : 0 ≤ I c := by
    unfold I
    rw [← gram_ones]
    exact stripKernel_positive second hL c _
  have hIc : Continuous I :=
    continuous_sum_map xs _ (fun x _ => continuous_sum_map xs _ (fun y _ =>
      stripKernel_continuous_center second hL hL' x y))
  have hc (c : ℝ) :
      tent h (c - q) * A^2 ≤ (100 * h^2 * M^2) * (centerWeight q d d c * I c) := by
    by_cases hz : cdist (c - q) ≤ h
    · have h1 := pow_le_pow_left₀ (abs_nonneg A) (hloc c hz) 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (hI c)] at h1
      have h2 := tent_le hh (c - q)
      have h3 : centerWeight q d d c = 6 / L^3 := by
        unfold centerWeight
        rw [decayWeight_finest_one q c d (by linarith), mul_one]
      rw [h3]
      calc
        _ ≤ (1 / h) * (M^2 * I c) :=
          mul_le_mul (by simpa only [one_div] using h2) h1 (sq_nonneg A) (by positivity)
        _ ≤ _ := by
          rw [hLh]
          have hcoef : 1 / h ≤ (100 * h^2) * (6 / (8 * h)^3) := by
            field_simp
            nlinarith [sq_nonneg h]
          have ht := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ M^2 * I c by positivity [hI c])
          calc
            _ ≤ (100 * h^2 * (6 / (8 * h)^3)) * (M^2 * I c) := ht
            _ = _ := by ring
    · have he : tent h (c - q) = 0 := by
        unfold tent
        rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hz)), zero_div]
      rw [he, zero_mul]
      positivity [(centerWeight_bounds q c d d).1, hI c]
  have hmean := mean_mono
    (((tent_continuous h).comp (continuous_id.sub continuous_const)).mul continuous_const)
    (continuous_const.mul ((centerWeight_continuous q d d).mul hIc)) hc
  change mean (fun c => tent h (c - q) * A^2) ≤
    mean (fun c => (100 * h^2 * M^2) * (centerWeight q d d c * I c)) at hmean
  rw [mean_mul_right, mean_shift (tent_periodic h), tent_mean hh hh', one_mul, mean_mul] at hmean
  have hterm : mean (fun c => centerWeight q d d c * I c) ≤ pairTotal xs xs G := by
    rw [← gram_ones]
    unfold G localizedKernel
    rw [gram_finset_sum]
    have he (s : ℕ) :
        gram (fun x y => mean (fun c => centerWeight q d s c *
          stripKernel second (decayWidth s) c x y)) (xs.map fun x => (x, 1)) (xs.map fun x => (x, 1)) =
        mean (fun c => centerWeight q d s c * pairTotal xs xs (stripKernel second (decayWidth s) c)) := by
      rw [gram_mean (fun x y c => centerWeight q d s c *
        stripKernel second (decayWidth s) c x y) _ _ (fun x y => ((centerWeight_continuous q d s).mul
        (stripKernel_continuous_center second (decayWidth_pos s)
          (by linarith [decayWidth_le s]) x y)).intervalIntegrable _ _)]
      simp_rw [gram_mul, gram_ones]
    simp_rw [he]
    apply Finset.single_le_sum (f := fun s => mean (fun c =>
      centerWeight q d s c * pairTotal xs xs (stripKernel second (decayWidth s) c)))
    · intro s _
      apply intervalIntegral.integral_nonneg zero_le_one
      intro c _
      rw [← gram_ones]
      exact mul_nonneg (centerWeight_bounds q c d s).1 (stripKernel_positive second (decayWidth_pos s) c _)
    · exact Finset.mem_range.mpr (Nat.lt_succ_self d)
  have hG : 0 ≤ pairTotal xs xs G := by
    rw [← gram_ones]
    exact localizedKernel_positive second q d _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt hG]
  calc
    _ ≤ (100 * h^2 * M^2) * mean (fun c => centerWeight q d d c * I c) := hmean
    _ ≤ (100 * h^2 * M^2) * pairTotal xs xs G := by gcongr
    _ = _ := by ring

/-- Joint tent band estimate from the localized comparison. -/
theorem tentDetail_tent_le (xs : List Point) (second : Bool) (d : ℕ) (q v b : ℝ)
    (hb : decayMesh d / 2 ≤ b) (hb' : b ≤ decayMesh d) :
    |tentDetail xs second (decayMesh d) q (fun y => tent b (v - y))| ≤
      (3200 / (decayMesh d)^2) * Real.sqrt (pairTotal xs xs (localizedKernel second q d)) := by
  let h := decayMesh d
  have hh := decayMesh_pos d
  have hL : 8 * h < 1 := by linarith [decayMesh_le d]
  have he := local_mass_bound xs second q d
    (tentDetail xs second h q (fun y => tent b (v - y))) (320 / h^3) (by positivity) (by
      intro c hc
      have hlocal := tentDetail_local_le xs second hh hL c q hc (fun y => tent b (v - y))
        (fun r => sliceTest_tent_le xs second hh hL.le c r v b hb hb')
      rw [decayWidth_eq_mesh]
      refine hlocal.trans_eq ?_
      dsimp only [h]
      field_simp
      ring)
  refine he.trans_eq ?_
  dsimp only [h]
  field_simp
  ring

/-- Marginal tent band estimate from the localized comparison. -/
theorem tentDetail_const_le (xs : List Point) (second : Bool) (d : ℕ) (q : ℝ) :
    |tentDetail xs second (decayMesh d) q (fun _ => 1)| ≤
      (300 / decayMesh d * Real.sqrt (decayWidth d)) *
        Real.sqrt (pairTotal xs xs (localizedKernel second q d)) := by
  let h := decayMesh d
  have hh := decayMesh_pos d
  have hL : 8 * h < 1 := by linarith [decayMesh_le d]
  have he := local_mass_bound xs second q d (tentDetail xs second h q (fun _ => 1))
    (30 / h^2 * Real.sqrt (decayWidth d)) (by positivity) (by
      intro c hc
      have hlocal := tentDetail_local_le xs second hh hL c q hc (fun _ => 1)
        (fun r => sliceTest_const_le xs second (show 0 < 8 * h by positivity) hL.le c r)
      rw [decayWidth_eq_mesh]
      refine hlocal.trans_eq ?_
      dsimp only [h]
      ring)
  refine he.trans_eq ?_
  dsimp only [h]
  field_simp
  ring

end GreedyDiscrepancy.Torus
