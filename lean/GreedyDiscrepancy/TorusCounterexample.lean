import GreedyDiscrepancy.Torus

/-! A line-supported greedy continuation for the unshifted product. -/

namespace GreedyDiscrepancy.Torus

open Circle

/-- Binary digit reversal, with the least significant bit as the first fractional digit. -/
private noncomputable def reverseDigits (n : ℕ) : ℝ :=
  if hn : n = 0 then 0 else (reverseDigits (n / 2) + (n % 2 : ℕ)) / 2
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)

private lemma reverseDigits_zero : reverseDigits 0 = 0 := by rw [reverseDigits]; simp

private lemma reverseDigits_even (n : ℕ) : reverseDigits (2 * n) = reverseDigits n / 2 := by
  by_cases hn : n = 0
  · simp [hn, reverseDigits_zero]
  · conv_lhs => rw [reverseDigits]
    have hne : 2 * n ≠ 0 := by omega
    rw [dif_neg hne, show 2 * n / 2 = n by omega, show 2 * n % 2 = 0 by omega]
    simp

private lemma reverseDigits_odd (n : ℕ) : reverseDigits (2 * n + 1) = (reverseDigits n + 1) / 2 := by
  conv_lhs => rw [reverseDigits]
  rw [dif_neg (by omega : 2 * n + 1 ≠ 0), show (2 * n + 1) / 2 = n by omega,
    show (2 * n + 1) % 2 = 1 by omega, Nat.cast_one]

private noncomputable def orbit : ℕ → List ℝ
  | 0 => []
  | n + 1 => reverseDigits n :: orbit n

private lemma orbit_length (n : ℕ) : (orbit n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [orbit, ih]

private lemma orbit_even (n : ℕ) :
    orbit (2 * n) = (orbit n).flatMap fun y => [(y + 1) / 2, y / 2] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    simp only [orbit, reverseDigits_odd, reverseDigits_even, List.flatMap_cons, List.cons_append]
    exact congrArg (fun ys => (reverseDigits n + 1) / 2 :: reverseDigits n / 2 :: ys) ih

private lemma B2_duplication (u : ℝ) : B2 u + B2 (u - 1 / 2) = B2 (2 * u) / 2 := by
  let r := Int.fract u
  have hr₀ : 0 ≤ r := Int.fract_nonneg u
  have hr₁ : r < 1 := Int.fract_lt_one u
  have hu : u = r + (⌊u⌋ : ℝ) := (Int.fract_add_floor u).symm
  have h₁ : B2 u = B2 r := (congrArg B2 hu).trans (B2_kernel.int_shift r ⌊u⌋)
  have h₂ : B2 (u - 1 / 2) = B2 (r - 1 / 2) := by
    rw [show u - 1 / 2 = r - 1 / 2 + (⌊u⌋ : ℝ) by linarith, B2_kernel.int_shift]
  have h₃ : B2 (2 * u) = B2 (2 * r) := by
    rw [show 2 * u = 2 * r + ((2 * ⌊u⌋ : ℤ) : ℝ) by push_cast; linarith, B2_kernel.int_shift]
  rw [h₁, h₂, h₃]
  rcases le_or_gt r (1 / 2) with h | h
  · have he : B2 (r - 1 / 2) = B2 (r + 1 / 2) := by
      rw [show r + 1 / 2 = r - 1 / 2 + 1 by ring, B2_add_one]
    rw [he, B2_eq_on hr₀ hr₁.le, B2_eq_on (by linarith : 0 ≤ r + 1 / 2) (by linarith),
      B2_eq_on (by linarith : 0 ≤ 2 * r) (by linarith)]
    ring
  · have he : B2 (2 * r) = B2 (2 * r - 1) := by
      rw [← B2_add_one (2 * r - 1), sub_add_cancel]
    rw [he, B2_eq_on hr₀ hr₁.le, B2_eq_on (by linarith : 0 ≤ r - 1 / 2) (by linarith),
      B2_eq_on (by linarith : 0 ≤ 2 * r - 1) (by linarith)]
    ring

private lemma pot_split (ys : List ℝ) (t : ℝ) :
    Circle.pot B2 (ys.flatMap fun y => [(y + 1) / 2, y / 2]) t = Circle.pot B2 ys (2 * t) / 2 := by
  induction ys with
  | nil => simp [Circle.pot_nil]
  | cons y ys ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, Circle.pot_cons, ih]
    have hh := B2_duplication (t - y / 2)
    rw [show t - y / 2 - 1 / 2 = t - (y + 1) / 2 by ring,
      show 2 * (t - y / 2) = 2 * t - y by ring] at hh
    linarith

private noncomputable def axisPot (n : ℕ) (t : ℝ) : ℝ := Circle.pot B2 (orbit n) t

private lemma axisPot_even (n : ℕ) (t : ℝ) : axisPot (2 * n) t = axisPot n (2 * t) / 2 := by
  unfold axisPot
  rw [orbit_even, pot_split]

private lemma axisPot_odd (n : ℕ) (t : ℝ) :
    axisPot (2 * n + 1) t = B2 (t - reverseDigits n / 2) + axisPot n (2 * t) / 2 := by
  change Circle.pot B2 (reverseDigits (2 * n) :: orbit (2 * n)) t = _
  rw [Circle.pot_cons, reverseDigits_even]
  exact congrArg (B2 (t - reverseDigits n / 2) + ·) (axisPot_even n t)

private lemma axisPot_add_one (n : ℕ) (t : ℝ) : axisPot n (t + 1) = axisPot n t := by
  simpa [axisPot] using Circle.pot_int_shift B2_kernel (orbit n) t 1

private lemma B2_zero : B2 0 = 1 / 6 := by norm_num [B2]

private lemma B2_half : B2 (1 / 2) = -(1 / 12) := by
  rw [B2_eq_on (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
  norm_num

private lemma axisPot_certificate (n : ℕ) :
    ∃ W : ℝ, 0 ≤ W ∧ axisPot n (reverseDigits n) = -W / 12 ∧
      ∀ t, -W / 12 ≤ axisPot n t ∧ axisPot n t ≤ W / 6 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨0, le_rfl, by simp [axisPot, orbit, Circle.pot_nil], by
        intro t
        simp [axisPot, orbit, Circle.pot_nil]⟩
    · let k := n / 2
      have hk : k < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      obtain ⟨W, hW, hm, hb⟩ := ih k hk
      have hcases : n = 2 * k ∨ n = 2 * k + 1 := by dsimp [k]; omega
      rcases hcases with he | he
      · rw [he]
        refine ⟨W / 2, by positivity, ?_, fun t => ?_⟩
        · rw [reverseDigits_even, axisPot_even, show 2 * (reverseDigits k / 2) = reverseDigits k by ring, hm]
          ring
        · rw [axisPot_even]
          have ht := hb (2 * t)
          constructor <;> linarith
      · rw [he]
        refine ⟨1 + W / 2, by positivity, ?_, fun t => ?_⟩
        · rw [reverseDigits_odd, axisPot_odd,
            show (reverseDigits k + 1) / 2 - reverseDigits k / 2 = 1 / 2 by ring, B2_half,
            show 2 * ((reverseDigits k + 1) / 2) = reverseDigits k + 1 by ring,
            axisPot_add_one, hm]
          ring
        · rw [axisPot_odd]
          have ht := hb (2 * t)
          have hB := B2_bounds (t - reverseDigits k / 2)
          constructor <;> linarith

private noncomputable def lineList (n : ℕ) : List Point := (orbit n).map fun y => (0, y)

private lemma line_pot (n : ℕ) (z : Point) :
    pot K0 (lineList n) z = B2 z.1 * axisPot n z.2 := by
  unfold pot lineList
  rw [List.map_map]
  change ((orbit n).map fun y => B2 (z.1 - 0) * B2 (z.2 - y)).sum = _
  rw [sub_zero, sum_map_mul_left]
  rfl

private lemma line_step (n : ℕ) : IsStep K0 (lineList n) (0, reverseDigits n) := by
  obtain ⟨W, _, hm, hb⟩ := axisPot_certificate n
  intro z
  rw [line_pot, line_pot]
  change B2 0 * axisPot n (reverseDigits n) ≤ B2 z.1 * axisPot n z.2
  rw [hm, B2_zero]
  have hB := B2_bounds z.1
  have hQ := hb z.2
  rcases le_or_gt (axisPot n z.2) 0 with h | h
  · apply le_trans _ (mul_le_mul_of_nonpos_right hB.2 h)
    exact mul_le_mul_of_nonneg_left hQ.1 (by norm_num)
  · have he : (1 / 6 : ℝ) * (-W / 12) = -(1 / 12) * (W / 6) := by ring
    rw [he]
    exact (mul_le_mul_of_nonpos_left hQ.2 (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hB.1 h.le)

private lemma lineList_succ (n : ℕ) : lineList (n + 1) = (0, reverseDigits n) :: lineList n := rfl

private lemma lineList_first (n : ℕ) : ∀ x ∈ lineList n, x.1 = 0 := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  rfl

/-- The unshifted product admits line-supported greedy lists of every length. -/
theorem unshifted_line_continuation (n : ℕ) :
    ∃ xs : List Point, GreedyFrom K0 [] xs ∧ xs.length = n ∧ ∀ x ∈ xs, x.1 = 0 := by
  refine ⟨lineList n, ?_, by simp [lineList, orbit_length], lineList_first n⟩
  induction n with
  | zero => exact GreedyFrom.base
  | succ n ih =>
    rw [lineList_succ]
    exact ih.step (line_step n)

/-- The same line-supported continuation can start from the singleton at the origin. -/
theorem unshifted_line_from_origin (n : ℕ) :
    ∃ xs : List Point, GreedyFrom K0 [(0, 0)] xs ∧ xs.length = n + 1 ∧ ∀ x ∈ xs, x.1 = 0 := by
  refine ⟨lineList (n + 1), ?_, by simp [lineList, orbit_length], lineList_first (n + 1)⟩
  induction n with
  | zero =>
    have he : lineList 1 = [(0, 0)] := by simp [reverseDigits_zero, lineList, orbit]
    rw [he]
    exact GreedyFrom.base
  | succ n ih =>
    rw [lineList_succ]
    exact ih.step (line_step (n + 1))

end GreedyDiscrepancy.Torus
