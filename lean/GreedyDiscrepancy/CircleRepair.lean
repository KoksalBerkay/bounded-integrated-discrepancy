import GreedyDiscrepancy.CircleLog

/-!
# The Bernoulli kernel from arbitrary initial lists: `2 log₂ n + O(m)`

For `B₂` the kernel term `φ_x(u) = −B₂(u − x)/2` has curvature `−1`. Retaining it gives a chord
invariant with a *decaying* excess (the circle analogue of `greedy_chordRepair`):

  `Γ_Q(a,t,b) ≤ √p + (m/2)√q − (d/2) q` for some `q ∈ [0, p]`, `p = (t−a)(b−t)`,

where `Q = −pot/2`, `m` is the size of the initial list and `d` the number of greedy steps.
Completing the square, second differences are `≤ 2h + m²/(4d)`, and the dyadic argument with an
additive error gives `|K⁺| ≤ J + 3 + m/2 + m² 2^J / d + n / 2^{J+2}` for every `J`; choosing
`2^J ≈ n/m` yields discrepancy `2 log₂ n + O(m)`.
-/

namespace GreedyDiscrepancy
namespace Circle

/-- One Bernoulli term of `Q = −pot/2`. -/
noncomputable def phi (x u : ℝ) : ℝ := -B2 (u - x) / 2

lemma Qp_cons (x : ℝ) (xs : List ℝ) :
    Qp (x :: xs) = fun u => Qp xs u + phi x u := by
  funext u; simp only [Qp, phi, pot_cons]; ring

/-- Exact chord gap of a term on an arc whose interior contains no lift of `x`. -/
lemma chordGap_phi_concave {a t b x : ℝ} (j : ℤ) (hj1 : (j : ℝ) ≤ a - x) (hj2 : b - x ≤ j + 1)
    (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    chordGap (phi x) a t b = -((t - a) * (b - t)) / 2 := by
  have e : ∀ u, a ≤ u → u ≤ b → phi x u = -((u - x - j) ^ 2 - (u - x - j) + 1 / 6) / 2 := by
    intro u h1 h2
    have hs : B2 (u - x) = B2 (u - x - j) := by
      have := B2_kernel.int_shift (u - x - j) j
      rw [← this]; ring_nf
    simp only [phi, hs, B2_eq_on (u := u - x - j) (by linarith) (by linarith)]
  unfold chordGap
  rw [e a le_rfl hab.le, e b hab.le le_rfl, e t hat htb]
  have hL : b - a ≠ 0 := by linarith
  field_simp
  ring

/-- At an interior lift the term has a unit kink: `Γ(a,y,b) ≤ (y−a)(b−y)/(b−a)`. -/
lemma chordGap_phi_kink {a y b : ℝ} (hay : a < y) (hyb : y < b) (hb : b ≤ a + 1) :
    chordGap (phi y) a y b ≤ (y - a) * (b - y) / (b - a) := by
  have h := chordGap_term_kink B2_kernel hay hyb hb
  have : chordGap (phi y) a y b = chordGap (fun u => -B2 (u - y)) a y b / 2 := by
    unfold chordGap phi; ring
  rw [this]
  have hL : 0 < b - a := by linarith
  have e : 2 * 1 * ((y - a) * (b - y)) / (b - a) = 2 * ((y - a) * (b - y) / (b - a)) := by ring
  rw [e] at h
  linarith

lemma lift_or_cell (a b x : ℝ) (_hab : a < b) :
    (∃ k : ℤ, a < x + k ∧ x + k < b) ∨ ∃ j : ℤ, (j : ℝ) ≤ a - x ∧ b - x ≤ j + 1 := by
  by_cases hin : ∃ k : ℤ, a < x + k ∧ x + k < b
  · exact Or.inl hin
  · right
    push Not at hin
    refine ⟨⌈b - x⌉ - 1, ?_, ?_⟩
    · by_contra hcon; push Not at hcon
      have hlt : ((⌈b - x⌉ - 1 : ℤ) : ℝ) < b - x := by
        have := Int.ceil_lt_add_one (b - x); push_cast; linarith
      have := hin (⌈b - x⌉ - 1) (by linarith); linarith
    · have := Int.le_ceil (b - x); push_cast; linarith

lemma phi_shift (x : ℝ) (k : ℤ) : phi x = phi (x + k) := by
  funext u
  simp only [phi]
  rw [show u - x = (u - (x + k)) + k by ring, B2_kernel.int_shift]

/-- Every single term has chord gap `≤ p/(b−a)`. -/
lemma chordGap_phi_le {a t b x : ℝ} (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) (hb : b ≤ a + 1) :
    chordGap (phi x) a t b ≤ (t - a) * (b - t) / (b - a) := by
  have hL : 0 < b - a := by linarith
  have hp : 0 ≤ (t - a) * (b - t) / (b - a) := div_nonneg (by nlinarith) hL.le
  rcases lift_or_cell a b x hab with ⟨k, hk1, hk2⟩ | ⟨j, hj1, hj2⟩
  · rw [phi_shift x k]
    set y := x + (k : ℝ)
    have hkink := chordGap_phi_kink hk1 hk2 hb
    rcases le_total t y with hty | hyt
    · rw [chordGap_split_left _ hk1 hk2]
      have h1 := chordGap_phi_concave (a := a) (t := t) (b := y) (x := y) (-1)
        (by push_cast; linarith) (by push_cast; linarith) hat hty hk1
      have hfr0 : 0 ≤ (t - a) / (y - a) := div_nonneg (by linarith) (by linarith)
      have h2 := mul_le_mul_of_nonneg_left hkink hfr0
      have e : (t - a) / (y - a) * ((y - a) * (b - y) / (b - a)) = (t - a) * (b - y) / (b - a) := by
        field_simp [ne_of_gt (sub_pos.mpr hk1)]
      rw [e] at h2
      have h3 : (t - a) * (b - y) / (b - a) ≤ (t - a) * (b - t) / (b - a) :=
        div_le_div_of_nonneg_right (by nlinarith) hL.le
      nlinarith
    · rw [chordGap_split_right _ hk1 hk2]
      have h1 := chordGap_phi_concave (a := y) (t := t) (b := b) (x := y) 0
        (by push_cast; linarith) (by push_cast; linarith) hyt htb hk2
      have hfr0 : 0 ≤ (b - t) / (b - y) := div_nonneg (by linarith) (by linarith)
      have h2 := mul_le_mul_of_nonneg_left hkink hfr0
      have e : (b - t) / (b - y) * ((y - a) * (b - y) / (b - a)) = (b - t) * (y - a) / (b - a) := by
        field_simp [ne_of_gt (sub_pos.mpr hk2)]
      rw [e] at h2
      have h3 : (b - t) * (y - a) / (b - a) ≤ (t - a) * (b - t) / (b - a) :=
        div_le_div_of_nonneg_right (by nlinarith) hL.le
      nlinarith
  · rw [chordGap_phi_concave j hj1 hj2 hat htb hab]
    have : 0 ≤ (t - a) * (b - t) := by nlinarith
    linarith

/-- The repair invariant with a witness `q`. -/
def RepairInv (m d : ℝ) (xs : List ℝ) : Prop :=
  ∀ a t b : ℝ, a ≤ t → t ≤ b → a < b → b ≤ a + 1 →
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ (t - a) * (b - t) ∧
      chordGap (Qp xs) a t b ≤ Real.sqrt ((t - a) * (b - t)) + m / 2 * Real.sqrt q - d / 2 * q

lemma chordGap_add' (F H : ℝ → ℝ) (a t b : ℝ) :
    chordGap (fun u => F u + H u) a t b = chordGap F a t b + chordGap H a t b := by
  unfold chordGap; ring

lemma Qp_nil : Qp [] = fun _ => 0 := by funext u; simp [Qp, pot_nil]

lemma repairInv_init (init : List ℝ) : RepairInv init.length 0 init := by
  intro a t b hat htb hab hb
  refine ⟨(t - a) * (b - t), by nlinarith, le_rfl, ?_⟩
  have hL : 0 < b - a := by linarith
  set p := (t - a) * (b - t)
  have hp0 : 0 ≤ p := by nlinarith
  -- Γ_init ≤ m p / L
  have hsum : chordGap (Qp init) a t b ≤ init.length * (p / (b - a)) := by
    induction init with
    | nil => simp [Qp_nil, chordGap]
    | cons x xs ih =>
      rw [Qp_cons, chordGap_add']
      have := chordGap_phi_le (x := x) hat htb hab hb
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  -- p / L ≤ √p / 2
  have hsq : p / (b - a) ≤ Real.sqrt p / 2 := by
    have ham := sqrt_amgm (u := t - a) (v := b - t) (by linarith) (by linarith)
    have hs0 := Real.sqrt_nonneg p
    have hss : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0
    rw [div_le_iff₀ hL]
    nlinarith
  have hm : (0 : ℝ) ≤ init.length := by positivity
  have := mul_le_mul_of_nonneg_left hsq hm
  have hs0 := Real.sqrt_nonneg p
  nlinarith

lemma repairInv_step {m d : ℝ} (_hm : 0 ≤ m) {xs : List ℝ} {x : ℝ}
    (h : RepairInv m d xs) (hx : IsStep B2 xs x) : RepairInv m (d + 1) (x :: xs) := by
  intro a t b hat htb hab hb
  rw [Qp_cons]
  have hL : 0 < b - a := by linarith
  rcases lift_or_cell a b x hab with ⟨k, hk1, hk2⟩ | ⟨j, hj1, hj2⟩
  · rw [phi_shift x k]
    set y := x + (k : ℝ) with hy
    -- maximality of `Qp xs` at `y`
    have hmax : ∀ u, Qp xs u ≤ Qp xs y := by
      intro u
      have h1 := hx u
      have h2 := pot_int_shift B2_kernel xs x k
      simp only [Qp]; rw [← hy] at h2; linarith
    have hold : chordGap (Qp xs) a y b ≤ 0 := by
      unfold chordGap
      have hA := hmax a; have hB := hmax b
      rw [sub_nonpos, div_le_iff₀ hL]
      nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ b - y),
        mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ y - a)]
    have hkink := chordGap_phi_kink hk1 hk2 hb
    set Qn : ℝ → ℝ := fun u => Qp xs u + phi y u
    have hsplit : ∀ a' t' b', chordGap Qn a' t' b' =
        chordGap (Qp xs) a' t' b' + chordGap (phi y) a' t' b' :=
      fun a' t' b' => chordGap_add' _ _ a' t' b'
    have hcenter : chordGap Qn a y b ≤ (y - a) * (b - y) / (b - a) := by
      rw [hsplit]; linarith
    rcases le_total t y with hty | hyt
    · obtain ⟨q, hq0, hqp, hq⟩ := h a t y hat hty hk1 (by linarith)
      refine ⟨q, hq0, hqp.trans (by nlinarith), ?_⟩
      rw [chordGap_split_left Qn hk1 hk2]
      have hside : chordGap Qn a t y ≤ Real.sqrt ((t - a) * (y - t)) + m / 2 * Real.sqrt q
          - d / 2 * q - (t - a) * (y - t) / 2 := by
        rw [hsplit, chordGap_phi_concave (a := a) (t := t) (b := y) (x := y) (-1)
          (by push_cast; linarith) (by push_cast; linarith) hat hty hk1]
        linarith
      have hfr0 : 0 ≤ (t - a) / (y - a) := div_nonneg (by linarith) (by linarith)
      have hc2 := mul_le_mul_of_nonneg_left hcenter hfr0
      have e : (t - a) / (y - a) * ((y - a) * (b - y) / (b - a)) = (t - a) * (b - y) / (b - a) := by
        field_simp [ne_of_gt (sub_pos.mpr hk1)]
      rw [e] at hc2
      have hsq := sqrt_chord_split (u := t - a) (v := y - t) (w := b - y)
        (by linarith) (by linarith) (by linarith) (by linarith)
      rw [show t - a + (y - t) + (b - y) = b - a by ring, show y - t + (b - y) = b - t by ring] at hsq
      have hq' : q ≤ (t - a) * (y - t) := hqp
      nlinarith
    · obtain ⟨q, hq0, hqp, hq⟩ := h y t b hyt htb hk2 (by linarith)
      refine ⟨q, hq0, hqp.trans (by nlinarith), ?_⟩
      rw [chordGap_split_right Qn hk1 hk2]
      have hside : chordGap Qn y t b ≤ Real.sqrt ((t - y) * (b - t)) + m / 2 * Real.sqrt q
          - d / 2 * q - (t - y) * (b - t) / 2 := by
        rw [hsplit, chordGap_phi_concave (a := y) (t := t) (b := b) (x := y) 0
          (by push_cast; linarith) (by push_cast; linarith) hyt htb hk2]
        linarith
      have hfr0 : 0 ≤ (b - t) / (b - y) := div_nonneg (by linarith) (by linarith)
      have hc2 := mul_le_mul_of_nonneg_left hcenter hfr0
      have e : (b - t) / (b - y) * ((y - a) * (b - y) / (b - a)) = (b - t) * (y - a) / (b - a) := by
        field_simp [ne_of_gt (sub_pos.mpr hk2)]
      rw [e] at hc2
      have hsq := sqrt_chord_split (u := b - t) (v := t - y) (w := y - a)
        (by linarith) (by linarith) (by linarith) (by linarith)
      rw [show b - t + (t - y) + (y - a) = b - a by ring, show t - y + (y - a) = t - a by ring,
        show (b - t) * (t - y) = (t - y) * (b - t) by ring,
        show (b - t) * (t - a) = (t - a) * (b - t) by ring] at hsq
      have hq' : q ≤ (t - y) * (b - t) := hqp
      nlinarith
  · obtain ⟨q, hq0, hqp, hq⟩ := h a t b hat htb hab hb
    refine ⟨q, hq0, hqp, ?_⟩
    rw [chordGap_add', chordGap_phi_concave j hj1 hj2 hat htb hab]
    nlinarith

theorem b2_repair_inv {init xs : List ℝ} (hxs : GreedyFrom B2 init xs) :
    RepairInv init.length (xs.length - init.length) xs := by
  induction hxs with
  | base => simpa using repairInv_init init
  | step _ hx ih =>
    have := repairInv_step (by positivity) ih hx
    simpa [List.length_cons, Nat.cast_add, Nat.cast_one, add_sub_right_comm] using this

/-- Completing the square: `(m/2)√q − (d/2) q ≤ m²/(8d)`. -/
lemma complete_square {m d q : ℝ} (hd : 0 < d) (hq : 0 ≤ q) :
    m / 2 * Real.sqrt q - d / 2 * q ≤ m ^ 2 / (8 * d) := by
  obtain ⟨r, hr0, rfl⟩ : ∃ r, 0 ≤ r ∧ q = r ^ 2 := ⟨Real.sqrt q, Real.sqrt_nonneg _,
    (Real.sq_sqrt hq).symm⟩
  rw [Real.sqrt_sq hr0, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * d * r - m)]

/-- Second differences with an additive error `m²/(4d)`. -/
lemma Qp_secondDiff_repair {init xs : List ℝ} (hxs : GreedyFrom B2 init xs)
    (hd : (init.length : ℝ) < xs.length) (c : ℝ) :
    SecondDiffBoundCE (fun u => Qp xs (u + c)) 2
      ((init.length : ℝ) ^ 2 / (4 * (xs.length - init.length))) := by
  intro t h hh h0 h1
  have hdpos : (0 : ℝ) < xs.length - init.length := by linarith
  rcases hh.eq_or_lt with rfl | hpos
  · simp only [add_zero, sub_zero, mul_zero, zero_add]
    have : (0 : ℝ) ≤ (init.length : ℝ) ^ 2 / (4 * (xs.length - init.length)) := by positivity
    linarith
  obtain ⟨q, hq0, _, hq⟩ := b2_repair_inv hxs (t - h + c) (t + c) (t + h + c)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hcs := complete_square (m := init.length) (q := q) hdpos hq0
  have e1 : t + c - (t - h + c) = h := by ring
  have e2 : t + h + c - (t + c) = h := by ring
  rw [e1, e2, Real.sqrt_mul_self hpos.le] at hq
  unfold chordGap at hq
  rw [e1, e2, show t + h + c - (t - h + c) = 2 * h by ring] at hq
  have key : (h * Qp xs (t - h + c) + h * Qp xs (t + h + c)) / (2 * h)
      = (Qp xs (t - h + c) + Qp xs (t + h + c)) / 2 := by field_simp
  rw [key] at hq
  have e3 : (init.length : ℝ) ^ 2 / (8 * (xs.length - init.length)) * 2
      = (init.length : ℝ) ^ 2 / (4 * (xs.length - init.length)) := by
    field_simp; ring
  simp only
  rw [show t - h + c = t - h + c from rfl]
  nlinarith

/-- The sharper slope bound, for every scale parameter `J`. -/
theorem b2_slope_bound_repair {init xs : List ℝ} (hxs : GreedyFrom B2 init xs)
    (hd : (init.length : ℝ) < xs.length) (J : ℕ) (t₀ : ℝ) :
    |Kp xs t₀| ≤ J + 3 + (init.length : ℝ) / 2
      + (init.length : ℝ) ^ 2 * 2 ^ J / (xs.length - init.length)
      + xs.length / 2 ^ (J + 2) := by
  set m : ℝ := (init.length : ℝ)
  set n : ℝ := (xs.length : ℝ)
  set E : ℝ := m ^ 2 / (4 * (n - m)) with hE
  have hdpos : 0 < n - m := by linarith
  set h : ℝ := 1 / 2 ^ (J + 1) with hh
  have hpos : 0 < h := by positivity
  have hhalf : h ≤ 1 / 2 := half_scale J
  have hJ : (1 / 2 : ℝ) = 2 ^ J * h := by rw [hh, pow_succ]; field_simp
  have hJ' : 1 - (1 / 2 : ℝ) = 2 ^ J * h := by rw [← hJ]; norm_num
  have hEterm : E * (2 ^ (J + 1) - 1) ≤ m ^ 2 * 2 ^ J / (2 * (n - m)) := by
    have h2 : (0 : ℝ) < 2 ^ J := by positivity
    have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
    have hp1 : (2 : ℝ) ^ (J + 1) = 2 * 2 ^ J := by ring
    rw [hE, hp1, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hm2 hdpos.le]
  have hnh : n * h / 2 = n / 2 ^ (J + 2) := by
    rw [hh, pow_succ, pow_succ]; field_simp; ring
  set G : ℝ → ℝ := fun u => Qp xs (u + (t₀ - 1 / 2))
  have hS := Qp_secondDiff_repair hxs hd (t₀ - 1 / 2)
  rw [← hE] at hS
  have hosc1 := Qp_osc hxs (t₀ - 1 / 2) t₀
  have hosc2 := Qp_osc hxs (t₀ + 1 / 2) t₀
  -- excess
  have hup : Kp xs t₀ ≤ J + 3 + m / 2 + m ^ 2 * 2 ^ J / (n - m) + n / 2 ^ (J + 2) := by
    have hslope := Qp_right xs t₀ h hpos.le (by linarith)
    have hbase : h * ((Kp xs t₀ - n * h / 2 + 1 / 2) - 1 / 2) ≤ G (1 / 2 + h) - G (1 / 2) := by
      simp only [G]
      rw [show 1 / 2 + h + (t₀ - 1 / 2) = t₀ + h by ring,
        show (1 / 2 : ℝ) + (t₀ - 1 / 2) = t₀ by ring]
      nlinarith
    have hdy := dyadic_left_E G 2 E hS (1 / 2) h _ J hpos hJ (by linarith) hbase
    simp only [G] at hdy
    rw [show (1 / 2 : ℝ) + (t₀ - 1 / 2) = t₀ by ring,
      show (0 : ℝ) + (t₀ - 1 / 2) = t₀ - 1 / 2 by ring] at hdy
    have : m ^ 2 * 2 ^ J / (2 * (n - m)) * 2 = m ^ 2 * 2 ^ J / (n - m) := by
      field_simp
    nlinarith
  -- deficit
  have hlo : -(J + 3 + m / 2 + m ^ 2 * 2 ^ J / (n - m) + n / 2 ^ (J + 2)) ≤ Km xs t₀ := by
    have hslope := Qp_left xs t₀ h hpos.le (by linarith)
    have hbase : G (1 / 2) - G (1 / 2 - h) ≤ h * (-(-Km xs t₀ - n * h / 2 + 1 / 2) + 1 / 2) := by
      simp only [G]
      rw [show (1 / 2 : ℝ) + (t₀ - 1 / 2) = t₀ by ring,
        show 1 / 2 - h + (t₀ - 1 / 2) = t₀ - h by ring]
      nlinarith
    have hdy := dyadic_right_E G 2 E hS (1 / 2) h _ J hpos hJ' (by linarith) hbase
    simp only [G] at hdy
    rw [show (1 : ℝ) + (t₀ - 1 / 2) = t₀ + 1 / 2 by ring,
      show (1 / 2 : ℝ) + (t₀ - 1 / 2) = t₀ by ring] at hdy
    have : m ^ 2 * 2 ^ J / (2 * (n - m)) * 2 = m ^ 2 * 2 ^ J / (n - m) := by
      field_simp
    nlinarith
  rw [abs_le]
  exact ⟨hlo.trans (Km_le_Kp xs t₀), hup⟩

/-- **Discrepancy `2 log₂ n + O(m)` from an arbitrary initial list.** If `m ≥ 1`, `n ≥ 2m` and
`n ≤ m 2^J ≤ 2n` (e.g. `J = ⌈log₂(n/m)⌉`), every arc `(α, α+ℓ]` contains
`nℓ ± (2J + 6 + 19m/2)` of the points. -/
theorem b2_arc_discrepancy_repair {init xs : List ℝ} (hxs : GreedyFrom B2 init xs)
    (hm : 1 ≤ init.length) (hn : 2 * (init.length : ℝ) ≤ xs.length) (J : ℕ)
    (hJ1 : (xs.length : ℝ) ≤ init.length * 2 ^ J) (hJ2 : (init.length : ℝ) * 2 ^ J ≤ 2 * xs.length)
    (α ℓ : ℝ) (h0 : 0 ≤ ℓ) (h1 : ℓ < 1) :
    |(arcCount xs α ℓ : ℝ) - xs.length * ℓ| ≤ 2 * J + 6 + 19 / 2 * init.length := by
  set m : ℝ := (init.length : ℝ)
  set n : ℝ := (xs.length : ℝ)
  have hm1 : (1 : ℝ) ≤ m := by simp only [m]; exact_mod_cast hm
  have hd : m < n := by linarith
  have hdpos : 0 < n - m := by linarith
  have hp : (0 : ℝ) < 2 ^ J := by positivity
  have hT1 : m ^ 2 * 2 ^ J / (n - m) ≤ 4 * m := by
    rw [div_le_iff₀ hdpos]
    nlinarith
  have hT2 : n / 2 ^ (J + 2) ≤ m / 4 := by
    rw [pow_add, div_le_iff₀ (by positivity)]
    nlinarith
  have B : ∀ s, |Kp xs s| ≤ J + 3 + 19 / 4 * m := by
    intro s
    have := b2_slope_bound_repair hxs hd J s
    linarith
  rw [← Kp_arc xs α ℓ h0 h1]
  have a := B (α + ℓ)
  have b := B α
  rw [abs_le] at a b ⊢
  constructor <;> linarith

end Circle
end GreedyDiscrepancy
