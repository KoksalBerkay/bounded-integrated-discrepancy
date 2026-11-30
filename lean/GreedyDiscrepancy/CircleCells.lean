import GreedyDiscrepancy.CircleEnergy
import GreedyDiscrepancy.CircleExtras

/-!
# Cell estimates for the energy of greedy `B₂` sequences

On a cell `[a, a+w]` of length `w ≤ 1/n` (and `w ≤ 1/2`) the function `K = Kp` stays within
`2m + 7` of the grid slope `(Q(a+w) − Q(a))/w`, where `Q = Qp = −pot/2` (`Kp_cell`). The ingredients are the
exact increment formula of `Q` (`Qp_right_eq`), the count bound `arcCount ≤ 2m + 6` for arcs of
length `w` (`arcCount_le`, from the second-difference bound and the tent lower bound of a single
term), and the arc identity `Kp_arc`.
-/

namespace GreedyDiscrepancy
namespace Circle

/-! ## Exact increments -/

lemma term_right_eq (u h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    -B2 (u + h) / 2 - -B2 u / 2 = h * (1 / 2 - Int.fract u) - h ^ 2 / 2 + max 0 (Int.fract u + h - 1) := by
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
  · rw [he, max_eq_left (by linarith)]; ring
  · rw [he, max_eq_right (by linarith)]; ring

lemma Qp_right_eq (xs : List ℝ) (t h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    Qp xs (t + h) - Qp xs t = h * Kp xs t - xs.length * h ^ 2 / 2 + gainR xs t h := by
  induction xs with
  | nil => simp [Qp, Kp, gainR, pot_nil]
  | cons x xs ih =>
    have := term_right_eq (t - x) h h0 h1
    simp only [Qp, Kp, gainR, pot_cons, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [show t + h - x = t - x + h by ring]
    linarith

lemma gainR_nonneg (xs : List ℝ) (t h : ℝ) : 0 ≤ gainR xs t h := by
  unfold gainR
  exact List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨x, _, rfl⟩; exact le_max_left _ _)

lemma gainR_le (xs : List ℝ) (t h : ℝ) (h0 : 0 ≤ h) :
    gainR xs t h ≤ h * arcCount xs t h := by
  induction xs with
  | nil => simp [gainR, arcCount]
  | cons x xs ih =>
    simp only [gainR, arcCount, List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
    have hr1 := Int.fract_lt_one (t - x)
    by_cases hc : 1 - h ≤ Int.fract (t - x)
    · simp only [hc, decide_true, if_true, Nat.cast_add, Nat.cast_one]
      have : max 0 (Int.fract (t - x) + h - 1) ≤ h := max_le h0 (by linarith)
      nlinarith
    · simp only [hc, decide_false, Bool.false_eq_true, if_false, add_zero]
      have : max 0 (Int.fract (t - x) + h - 1) = 0 := max_eq_left (by push Not at hc; linarith)
      rw [this]; linarith

/-! ## A tent lower bound for one term -/

/-- Second difference of one term `φ = −B₂/2`: at least `−w²`, and at least `w/2 − w²` when the
point is within `w/2` of the centre. -/
lemma term_d2_ge (u w : ℝ) (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    -w ^ 2 + (if Int.fract u ≤ w / 2 ∨ 1 - w / 2 ≤ Int.fract u then w / 2 else 0)
      ≤ (-B2 (u + w) / 2 - -B2 u / 2) - (-B2 u / 2 - -B2 (u - w) / 2) := by
  have hR := term_right_eq u w hw0.le (by linarith)
  have hL := term_right_eq (u - w) w hw0.le (by linarith)
  rw [show u - w + w = u by ring] at hL
  have hr0 := Int.fract_nonneg u
  have hr1 := Int.fract_lt_one u
  have hfl := Int.fract_add_floor u
  rw [hR, hL]
  rcases le_or_gt w (Int.fract u) with hge | hlt
  · -- fract (u - w) = fract u - w
    have hf : Int.fract (u - w) = Int.fract u - w := by
      rw [Int.fract_eq_iff]; refine ⟨by linarith, by linarith, ⌊u⌋, by linarith⟩
    rw [hf]
    have hm2 : max 0 (Int.fract u - w + w - 1) = 0 := max_eq_left (by linarith)
    rw [hm2]
    split_ifs with hc
    · rcases hc with hc | hc
      · linarith
      · have : w / 2 ≤ max 0 (Int.fract u + w - 1) := le_max_of_le_right (by linarith)
        nlinarith
    · have := le_max_left 0 (Int.fract u + w - 1)
      nlinarith
  · -- fract (u - w) = fract u - w + 1
    have hf : Int.fract (u - w) = Int.fract u - w + 1 := by
      rw [Int.fract_eq_iff]; refine ⟨by linarith, by linarith, ⌊u⌋ - 1, by push_cast; linarith⟩
    rw [hf]
    have hm2 : max 0 (Int.fract u - w + 1 + w - 1) = Int.fract u := by
      rw [show Int.fract u - w + 1 + w - 1 = Int.fract u by ring]; exact max_eq_right hr0
    rw [hm2]
    have := le_max_left 0 (Int.fract u + w - 1)
    split_ifs with hc
    · rcases hc with hc | hc
      · nlinarith
      · linarith
    · nlinarith

/-! ## Counting points in short arcs -/

/-- `x` lies within `w/2` of `c` on the circle. -/
noncomputable def near (w c x : ℝ) : Bool :=
  decide (Int.fract (c - x) ≤ w / 2 ∨ 1 - w / 2 ≤ Int.fract (c - x))

lemma d2_sum_ge (xs : List ℝ) (c w : ℝ) (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    -(xs.length : ℝ) * w ^ 2 + w / 2 * (xs.countP (near w c) : ℝ)
      ≤ Qp xs (c + w) + Qp xs (c - w) - 2 * Qp xs c := by
  induction xs with
  | nil => simp [Qp, pot_nil]
  | cons x xs ih =>
    have h := term_d2_ge (c - x) w hw0 hw
    simp only [Qp, pot_cons, List.length_cons, List.countP_cons, Nat.cast_add, Nat.cast_one]
      at ih ⊢
    rw [show c + w - x = c - x + w by ring, show c - w - x = c - x - w by ring]
    by_cases hn : Int.fract (c - x) ≤ w / 2 ∨ 1 - w / 2 ≤ Int.fract (c - x)
    · have hnt : near w c x = true := by simp only [near, decide_eq_true_eq]; exact hn
      rw [if_pos hn] at h
      simp only [hnt, if_true]
      push_cast
      nlinarith
    · have hnf : near w c x = false := by simp only [near, decide_eq_false_iff_not]; exact hn
      rw [if_neg hn] at h
      simp only [hnf, Bool.false_eq_true, if_false]
      push_cast
      nlinarith

lemma arc_le_near (xs : List ℝ) (a w : ℝ) (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    arcCount xs a w ≤ xs.countP (near w (a + w / 2)) := by
  unfold arcCount
  apply List.countP_mono_left
  intro x _ hx
  simp only [decide_eq_true_eq] at hx
  have hr1 := Int.fract_lt_one (a - x)
  have hfl := Int.fract_add_floor (a - x)
  simp only [near, decide_eq_true_eq]
  set r := Int.fract (a - x)
  rcases lt_or_ge (r + w / 2) 1 with h | h
  · right
    have : Int.fract (a + w / 2 - x) = r + w / 2 := by
      rw [Int.fract_eq_iff]; refine ⟨by linarith, h, ⌊a - x⌋, by linarith⟩
    rw [this]; linarith
  · left
    have : Int.fract (a + w / 2 - x) = r + w / 2 - 1 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⌊a - x⌋ + 1, by push_cast; linarith⟩
    rw [this]; linarith

/-- **Short arcs contain few points.** -/
lemma arcCount_le {init xs : List ℝ} (hxs : GreedyFrom B2 init xs) (a w : ℝ) (hw0 : 0 < w)
    (hw : w ≤ 1 / 2) (hnw : (xs.length : ℝ) * w ≤ 1) :
    (arcCount xs a w : ℝ) ≤ 2 * init.length + 6 := by
  set c := a + w / 2
  have hlow := d2_sum_ge xs c w hw0 hw
  have hcg := circle_chord B2_kernel hxs (c - w) c (c + w) (by linarith) (by linarith)
    (by linarith) (by linarith)
  simp only [chordGap] at hcg
  rw [show c + w - c = w by ring, show c - (c - w) = w by ring, show c + w - (c - w) = 2 * w by ring,
    Real.sqrt_mul_self hw0.le] at hcg
  have key : (w * -pot B2 xs (c - w) + w * -pot B2 xs (c + w)) / (2 * w)
      = (-pot B2 xs (c - w) + -pot B2 xs (c + w)) / 2 := by field_simp
  rw [key] at hcg
  have hup : Qp xs (c + w) + Qp xs (c - w) - 2 * Qp xs c ≤ ((init.length : ℝ) + 2) * w := by
    simp only [Qp]; nlinarith
  have hnear := arc_le_near xs a w hw0 hw
  have hnr : (arcCount xs a w : ℝ) ≤ (xs.countP (near w c) : ℝ) := by exact_mod_cast hnear
  have hm : (0 : ℝ) ≤ init.length := by positivity
  -- (w/2) cnt ≤ (m+2) w + n w²
  have h1 : w / 2 * (xs.countP (near w c) : ℝ) ≤ ((init.length : ℝ) + 2) * w + xs.length * w ^ 2 := by
    nlinarith
  have h2 : (xs.countP (near w c) : ℝ) ≤ 2 * ((init.length : ℝ) + 2) + 2 * (xs.length * w) := by
    have : w / 2 * (xs.countP (near w c) : ℝ) ≤ w / 2 * (2 * ((init.length : ℝ) + 2) + 2 * (xs.length * w)) := by
      nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  linarith

lemma arcCount_mono (xs : List ℝ) (a : ℝ) {l w : ℝ} (hl : l ≤ w) :
    arcCount xs a l ≤ arcCount xs a w := by
  unfold arcCount
  apply List.countP_mono_left
  intro x _ hx
  simp only [decide_eq_true_eq] at hx ⊢
  linarith

/-- **Cell bound.** On a cell `[a, a+w]` with `n w ≤ 1`, `K` stays within `2m + 7` of the grid
slope of `Q`. -/
lemma Kp_cell {init xs : List ℝ} (hxs : GreedyFrom B2 init xs) (a w t : ℝ) (hw0 : 0 < w)
    (hw : w ≤ 1 / 2) (hnw : (xs.length : ℝ) * w ≤ 1) (ht : a ≤ t) (ht2 : t ≤ a + w) :
    |Kp xs t - (Qp xs (a + w) - Qp xs a) / w| ≤ 2 * init.length + 7 := by
  have hcnt := arcCount_le hxs a w hw0 hw hnw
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

end Circle
end GreedyDiscrepancy
