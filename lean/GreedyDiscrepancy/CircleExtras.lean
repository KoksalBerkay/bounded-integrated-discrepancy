import GreedyDiscrepancy.CircleRepair

/-!
# Further results on the circle

* `b2_osc_repair`: for `B₂`, the influence of the initial list on the potential decays:
  `osc P_n ≤ 1 + m²/(4(n−m))`.
* `b2_separation`: every greedy point for `B₂` is at circular distance at least `1/(2n)` from all
  `n` existing points (for every list, not only for greedy sequences).
* `tri_counterexample`: the triangular kernel `1/4 − dist(u, ℤ)` satisfies (K), so its potentials
  stay bounded (`≤ 1` from one point), yet it has a greedy sequence with arc discrepancy `n/4` at every even `n`.
  Curvature is therefore necessary for logarithmic discrepancy.
-/

namespace GreedyDiscrepancy
namespace Circle

/-! ## Decay of the initial list in the potential -/

lemma Qp_int_shift (xs : List ℝ) (t : ℝ) (k : ℤ) : Qp xs (t + k) = Qp xs t := by
  simp only [Qp, pot_int_shift B2_kernel xs t k]

theorem b2_osc_repair {init xs : List ℝ} (hxs : GreedyFrom B2 init xs)
    (hd : (init.length : ℝ) < xs.length) (s t : ℝ) :
    pot B2 xs t - pot B2 xs s ≤ 1 + (init.length : ℝ) ^ 2 / (4 * (xs.length - init.length)) := by
  set k : ℤ := ⌊t - s⌋
  set t' := t - k
  have hk1 : (k : ℝ) ≤ t - s := Int.floor_le _
  have hk2 : t - s < k + 1 := Int.lt_floor_add_one _
  have hpt : Qp xs t' = Qp xs t := by
    have := Qp_int_shift xs t' k
    rw [← this]; simp only [t', sub_add_cancel]
  have hps : Qp xs (s + 1) = Qp xs s := by simpa using Qp_int_shift xs s 1
  obtain ⟨q, hq0, hqp, hq⟩ := b2_repair_inv hxs s t' (s + 1)
    (by linarith) (by linarith) (by linarith) le_rfl
  have hgap : chordGap (Qp xs) s t' (s + 1) = Qp xs s - Qp xs t' := by
    unfold chordGap; rw [hps]; field_simp; ring
  rw [hgap, hpt] at hq
  have hsq := sqrt_le_half (s := s) (t := t') (by linarith) (by linarith)
  have hdpos : (0 : ℝ) < xs.length - init.length := by linarith
  have hcs := complete_square (m := init.length) (q := q) hdpos hq0
  have e : (init.length : ℝ) ^ 2 / (8 * (xs.length - init.length)) * 2
      = (init.length : ℝ) ^ 2 / (4 * (xs.length - init.length)) := by field_simp; ring
  simp only [Qp] at hq
  nlinarith

/-! ## Separation of new points -/

/-- `term_right` with the gain from a kink inside `(u, u+h]`. -/
lemma term_right_gain (u h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    h * (1 / 2 - Int.fract u) - h ^ 2 / 2 + max 0 (Int.fract u + h - 1)
      ≤ -B2 (u + h) / 2 - -B2 u / 2 := by
  have hr0 := Int.fract_nonneg u
  have hr1 := Int.fract_lt_one u
  set r := Int.fract u
  have hfu : Int.fract (u + h) = Int.fract (r + h) := by
    have hfl := Int.fract_add_floor u
    rw [show u + h = (r + h) + (⌊u⌋ : ℝ) by linarith]
    exact Int.fract_add_intCast _ _
  unfold B2
  rw [hfu]
  rcases fract_add_cases r h hr0 hr1 h0 h1 with ⟨hlt, he⟩ | ⟨hge, he⟩
  · rw [he, max_eq_left (by linarith)]; nlinarith
  · rw [he, max_eq_right (by linarith)]; nlinarith

lemma term_left_gain (u h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    -B2 u / 2 - -B2 (u - h) / 2
      ≤ h * (Int.fract (-u) - 1 / 2) + h ^ 2 / 2 - max 0 (Int.fract (-u) + h - 1) := by
  have := term_right_gain (-u) h h0 h1
  rw [show -u + h = -(u - h) by ring, B2_neg, B2_neg] at this
  linarith

/-- Total kink gain over `(t, t+h]`. -/
noncomputable def gainR (xs : List ℝ) (t h : ℝ) : ℝ :=
  (xs.map fun x => max 0 (Int.fract (t - x) + h - 1)).sum

noncomputable def gainL (xs : List ℝ) (t h : ℝ) : ℝ :=
  (xs.map fun x => max 0 (Int.fract (x - t) + h - 1)).sum

lemma Qp_right_gain (xs : List ℝ) (t h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    h * Kp xs t - xs.length * h ^ 2 / 2 + gainR xs t h ≤ Qp xs (t + h) - Qp xs t := by
  induction xs with
  | nil => simp [Qp, Kp, gainR, pot_nil]
  | cons x xs ih =>
    have := term_right_gain (t - x) h h0 h1
    simp only [Qp, Kp, gainR, pot_cons, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [show t + h - x = t - x + h by ring]
    nlinarith

lemma Qp_left_gain (xs : List ℝ) (t h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    Qp xs t - Qp xs (t - h) ≤ h * Km xs t + xs.length * h ^ 2 / 2 - gainL xs t h := by
  induction xs with
  | nil => simp [Qp, Km, gainL, pot_nil]
  | cons x xs ih =>
    have := term_left_gain (t - x) h h0 h1
    simp only [Qp, Km, gainL, pot_cons, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [show t - h - x = t - x - h by ring, show -(t - x) = x - t by ring] at *
    nlinarith

lemma single_le_gain {xs : List ℝ} {y : ℝ} (hy : y ∈ xs) (g : ℝ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    g y ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp at hy
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hnn : 0 ≤ (xs.map g).sum := List.sum_nonneg (by simp; intro a _; exact hg a)
    rcases List.mem_cons.mp hy with rfl | hy'
    · linarith [hg y]
    · linarith [ih hy', hg x]

lemma Kp_sub_Km_ge {xs : List ℝ} {y x : ℝ} (hy : y ∈ xs) (hxy : Int.fract (x - y) = 0) :
    1 ≤ Kp xs x - Km xs x := by
  have hterm : ∀ z, 0 ≤ 1 - Int.fract (x - z) - Int.fract (z - x) := by
    intro z
    have := fract_add_fract_neg_le (x - z)
    rw [show -(x - z) = z - x by ring] at this
    linarith
  have hdiff : ∀ L : List ℝ, Kp L x - Km L x =
      (L.map fun z => 1 - Int.fract (x - z) - Int.fract (z - x)).sum := by
    intro L
    induction L with
    | nil => simp [Kp, Km]
    | cons z L ih =>
      simp only [Kp, Km, List.map_cons, List.sum_cons] at ih ⊢
      linarith
  rw [hdiff xs]
  have := single_le_gain hy (fun z => 1 - Int.fract (x - z) - Int.fract (z - x)) hterm
  have hyx : Int.fract (y - x) = 0 := by
    rw [show y - x = -(x - y) by ring]; exact Int.fract_neg_eq_zero.mpr hxy
  simp only [hxy, hyx] at this
  linarith

/-- At a greedy point the one-sided slopes satisfy `K⁻ ≥ 0 ≥ K⁺`. -/
lemma slopes_at_max {xs : List ℝ} {x : ℝ} (hx : IsStep B2 xs x) :
    Kp xs x ≤ 0 ∧ 0 ≤ Km xs x := by
  have hmax : ∀ u, Qp xs u ≤ Qp xs x := by
    intro u; have := hx u; simp only [Qp]; linarith
  set n : ℝ := (xs.length : ℝ)
  have hn : 0 ≤ n := by positivity
  constructor
  · by_contra hcon; push Not at hcon
    set h := min 1 (Kp xs x / (n + 1))
    have hpos : 0 < h := lt_min one_pos (div_pos hcon (by linarith))
    have hh1 : h ≤ 1 := min_le_left _ _
    have hh2 : h ≤ Kp xs x / (n + 1) := min_le_right _ _
    have hr := Qp_right xs x h hpos.le hh1
    have := hmax (x + h)
    have hnh : n * h ≤ Kp xs x * n / (n + 1) := by
      calc n * h ≤ n * (Kp xs x / (n + 1)) := mul_le_mul_of_nonneg_left hh2 hn
        _ = Kp xs x * n / (n + 1) := by ring
    have hlt : Kp xs x * n / (n + 1) < Kp xs x * 2 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    nlinarith
  · by_contra hcon; push Not at hcon
    set h := min 1 (-Km xs x / (n + 1))
    have hpos : 0 < h := lt_min one_pos (div_pos (by linarith) (by linarith))
    have hh1 : h ≤ 1 := min_le_left _ _
    have hh2 : h ≤ -Km xs x / (n + 1) := min_le_right _ _
    have hl := Qp_left xs x h hpos.le hh1
    have := hmax (x - h)
    have hnh : n * h ≤ -Km xs x * n / (n + 1) := by
      calc n * h ≤ n * (-Km xs x / (n + 1)) := mul_le_mul_of_nonneg_left hh2 hn
        _ = -Km xs x * n / (n + 1) := by ring
    have hlt : -Km xs x * n / (n + 1) < -Km xs x * 2 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    nlinarith

/-- **Separation.** For every list of `n` points and every greedy point `x` for `B₂`, every
existing point `y` satisfies `{x − y} ≥ 1/(2n)` and `{y − x} ≥ 1/(2n)`, i.e. the circular
distance from `x` to `y` is at least `1/(2n)`. -/
theorem b2_separation {xs : List ℝ} {x y : ℝ} (hx : IsStep B2 xs x) (hy : y ∈ xs) :
    1 / (2 * xs.length) ≤ Int.fract (x - y) ∧ 1 / (2 * xs.length) ≤ Int.fract (y - x) := by
  have hmax : ∀ u, Qp xs u ≤ Qp xs x := by
    intro u; have := hx u; simp only [Qp]; linarith
  obtain ⟨hKp, hKm⟩ := slopes_at_max hx
  have hKmp := Km_le_Kp xs x
  set n : ℝ := (xs.length : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 < xs.length := List.length_pos_of_mem hy
    simp only [n]; exact_mod_cast this
  set h : ℝ := 1 / n
  have hpos : 0 < h := by positivity
  have hh1 : h ≤ 1 := by simp only [h]; rw [div_le_one (by linarith)]; exact hn1
  have hnh : n * h = 1 := by simp only [h]; field_simp
  -- right side: fract (x - y) ≤ 1 - 1/(2n)
  have hR : Int.fract (x - y) ≤ 1 - h / 2 := by
    have hr := Qp_right_gain xs x h hpos.le hh1
    have hm := hmax (x + h)
    have hg := single_le_gain hy (fun z => max 0 (Int.fract (x - z) + h - 1)) (fun _ => le_max_left _ _)
    have hgy := le_max_right 0 (Int.fract (x - y) + h - 1)
    simp only [gainR] at hr
    nlinarith
  -- left side: fract (y - x) ≤ 1 - 1/(2n)
  have hL : Int.fract (y - x) ≤ 1 - h / 2 := by
    have hl := Qp_left_gain xs x h hpos.le hh1
    have hm := hmax (x - h)
    have hg := single_le_gain hy (fun z => max 0 (Int.fract (z - x) + h - 1)) (fun _ => le_max_left _ _)
    have hgy := le_max_right 0 (Int.fract (y - x) + h - 1)
    simp only [gainL] at hl
    nlinarith
  -- x is not an existing point
  have hne : Int.fract (x - y) ≠ 0 := by
    intro h0
    have := Kp_sub_Km_ge hy h0
    linarith
  have hsum : Int.fract (x - y) + Int.fract (y - x) = 1 := by
    rw [show y - x = -(x - y) by ring, Int.fract_neg hne]; ring
  have e : 1 / (2 * n) = h / 2 := by simp only [h]; field_simp
  rw [e]
  constructor <;> linarith

/-! ## Curvature is needed: the triangular kernel -/

/-- The triangular kernel `1/4 − dist(u, ℤ)`. -/
noncomputable def tri (u : ℝ) : ℝ := 1 / 4 - min (Int.fract u) (1 - Int.fract u)

lemma tri_eq_on {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : tri u = 1 / 4 - min u (1 - u) := by
  rcases h1.lt_or_eq with h1 | rfl
  · have : Int.fract u = u := Int.fract_eq_self.mpr ⟨h0, h1⟩
    simp [tri, this]
  · simp [tri]

lemma tri_zero : tri 0 = 1 / 4 := by simp [tri]

lemma tri_kernel : Kernel tri 1 where
  periodic := by intro u; simp [tri]
  convex := by
    have hc : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun u => max (1 / 4 - u) (u - 3 / 4)) := by
      refine ⟨convex_Icc 0 1, ?_⟩
      intro a _ b _ s t hs ht hst
      simp only [smul_eq_mul]
      have h1 : 1 / 4 - (s * a + t * b) ≤ s * max (1 / 4 - a) (a - 3 / 4) + t * max (1 / 4 - b) (b - 3 / 4) := by
        nlinarith [mul_le_mul_of_nonneg_left (le_max_left (1 / 4 - a) (a - 3 / 4)) hs,
          mul_le_mul_of_nonneg_left (le_max_left (1 / 4 - b) (b - 3 / 4)) ht]
      have h2 : s * a + t * b - 3 / 4 ≤ s * max (1 / 4 - a) (a - 3 / 4) + t * max (1 / 4 - b) (b - 3 / 4) := by
        nlinarith [mul_le_mul_of_nonneg_left (le_max_right (1 / 4 - a) (a - 3 / 4)) hs,
          mul_le_mul_of_nonneg_left (le_max_right (1 / 4 - b) (b - 3 / 4)) ht]
      exact max_le h1 h2
    refine hc.congr ?_
    intro u hu
    show max (1 / 4 - u) (u - 3 / 4) = tri u
    rw [tri_eq_on hu.1 hu.2]
    rcases le_total u (1 - u) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  slope0 := by
    intro w h0 h1
    rw [tri_eq_on (u := w) h0 h1, tri_zero]
    have := min_le_left w (1 - w)
    linarith
  slope1 := by
    intro w h0 h1
    rw [tri_eq_on (u := 1 - w) (by linarith) (by linarith), tri_zero]
    have h1' : min (1 - w) (1 - (1 - w)) ≤ w := (min_le_right _ _).trans (by linarith)
    linarith

lemma tri_antipodal (x : ℝ) : tri x + tri (x - 1 / 2) = 0 := by
  have hr0 := Int.fract_nonneg x
  have hr1 := Int.fract_lt_one x
  have hfl := Int.fract_add_floor x
  rcases lt_or_ge (Int.fract x) (1 / 2) with h | h
  · have hf : Int.fract (x - 1 / 2) = Int.fract x + 1 / 2 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⌊x⌋ - 1, ?_⟩
      push_cast; linarith
    simp only [tri, hf]
    rw [min_eq_left (by linarith), min_eq_right (by linarith)]; ring
  · have hf : Int.fract (x - 1 / 2) = Int.fract x - 1 / 2 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⌊x⌋, ?_⟩
      linarith
    simp only [tri, hf]
    rw [min_eq_right (by linarith), min_eq_left (by linarith)]; ring

lemma tri_ge (u : ℝ) : -(1 / 4) ≤ tri u := by
  simp only [tri]
  have := min_le_left (Int.fract u) (1 - Int.fract u)
  have := min_le_right (Int.fract u) (1 - Int.fract u)
  linarith

/-- `k` antipodal pairs `{0, 1/2}` (newest first). -/
noncomputable def pairList : ℕ → List ℝ
  | 0 => []
  | k + 1 => (1 / 2 : ℝ) :: 0 :: pairList k

lemma pot_pairList (k : ℕ) (t : ℝ) : pot tri (pairList k) t = 0 := by
  induction k with
  | zero => simp [pairList, pot_nil]
  | succ k ih =>
    simp only [pairList, pot_cons, ih, sub_zero]
    have := tri_antipodal t
    linarith

lemma greedy_pairList (k : ℕ) : GreedyFrom tri [] (pairList k) := by
  induction k with
  | zero => exact GreedyFrom.base
  | succ k ih =>
    have h0 : GreedyFrom tri [] (0 :: pairList k) := by
      refine GreedyFrom.step ih ?_
      intro u; simp [pot_pairList]
    refine GreedyFrom.step h0 ?_
    intro u
    simp only [pot_cons, pot_pairList, add_zero, sub_zero]
    have : tri (1 / 2) = -(1 / 4) := by
      rw [tri_eq_on (by norm_num) (by norm_num)]; norm_num
    rw [this]; exact tri_ge u

lemma arcCount_pairList (k : ℕ) : arcCount (pairList k) (1 / 8) (1 / 4) = 0 := by
  have h1 : Int.fract ((1 : ℝ) / 8 - 1 / 2) = 5 / 8 := by
    rw [Int.fract_eq_iff]; refine ⟨by norm_num, by norm_num, -1, by norm_num⟩
  have h2 : Int.fract ((1 : ℝ) / 8 - 0) = 1 / 8 := by
    rw [Int.fract_eq_iff]; refine ⟨by norm_num, by norm_num, 0, by norm_num⟩
  induction k with
  | zero => simp [pairList, arcCount]
  | succ k ih =>
    simp only [arcCount, pairList, List.countP_cons] at ih ⊢
    rw [ih, h1, h2]
    norm_num

/-- **Curvature is necessary.** The triangular kernel satisfies (K) with `σ = 1` (so its greedy
potentials from one starting point have oscillation `≤ 1`), but it has a greedy sequence, `0, 1/2, 0, 1/2, …`,
whose arc `(1/8, 3/8]` contains no point: the arc discrepancy is `n/4` at every even `n = 2k`. -/
theorem tri_counterexample (k : ℕ) :
    GreedyFrom tri [] (pairList k) ∧ (pairList k).length = 2 * k ∧
      |(arcCount (pairList k) (1 / 8) (1 / 4) : ℝ) - (pairList k).length * (1 / 4)| = k / 2 := by
  have hlen : (pairList k).length = 2 * k := by
    induction k with
    | zero => simp [pairList]
    | succ k ih => simp [pairList, ih]; ring
  refine ⟨greedy_pairList k, hlen, ?_⟩
  rw [arcCount_pairList, hlen]
  have e : ((0 : ℕ) : ℝ) - ((2 * k : ℕ) : ℝ) * (1 / 4) = -((k : ℝ) / 2) := by push_cast; ring
  rw [e, abs_neg, abs_of_nonneg (by positivity)]

end Circle
end GreedyDiscrepancy
