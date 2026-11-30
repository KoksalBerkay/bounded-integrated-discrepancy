import GreedyDiscrepancy.EnergyDecayGrid

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Finset

/-- Interpret integer numerators on a common denominator. -/
noncomputable def rationalSites (D : ℤ) (as : List ℤ) : List ℝ :=
  as.map fun a : ℤ => (a : ℝ) / D

/-- Common denominator of the next rational state. -/
def rationalStepDen (D : ℤ) (as : List ℤ) : ℤ := 2 * as.length * D

/-- Unreduced numerator of a stationary candidate. -/
def rationalStepNum (D : ℤ) (as : List ℤ) (j : ℕ) : ℤ :=
  2 * as.sum + 2 * D * j - D * as.length

/-- Exact integer potential score, with the common constant omitted. -/
def rationalStepScore (D : ℤ) (as : List ℤ) (j : ℕ) : ℤ :=
  let W := rationalStepDen D as
  (as.map fun a =>
    let r := (rationalStepNum D as j - 2 * as.length * a) % W
    r * (r - W)).sum

/-- The next numerator list after choosing a minimizing candidate. -/
def rationalStepNumerators (D : ℤ) (as : List ℤ) (j : ℕ) : List ℤ :=
  rationalStepNum D as j % rationalStepDen D as :: as.map (fun a => 2 * as.length * a)

private noncomputable def rationalVertex (D : ℤ) (as : List ℤ) (j : ℕ) : ℝ :=
  (rationalStepNum D as j : ℝ) / rationalStepDen D as

private lemma rationalStepDen_pos {D : ℤ} (hD : 0 < D) {as : List ℤ} (hn : 0 < as.length) :
    0 < rationalStepDen D as := by
  have hn' : (0 : ℤ) < as.length := by exact_mod_cast hn
  unfold rationalStepDen
  positivity

/-- The denominator update preserves each old site exactly. -/
theorem rationalSites_step {D : ℤ} (hD : 0 < D) {as : List ℤ} (hn : 0 < as.length) (j : ℕ) :
    rationalSites (rationalStepDen D as) (rationalStepNumerators D as j) =
      (((rationalStepNum D as j % rationalStepDen D as : ℤ) : ℝ) / rationalStepDen D as) ::
        rationalSites D as := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hn' : (0 : ℝ) < as.length := by exact_mod_cast hn
  simp only [rationalSites, rationalStepNumerators, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply, rationalStepDen]
  push_cast
  field_simp

lemma rationalSites_sum (D : ℤ) (as : List ℤ) :
    (rationalSites D as).sum = (as.sum : ℝ) / D := by
  induction as with
  | nil => simp [rationalSites]
  | cons a as ih =>
    change (a : ℝ) / D + (rationalSites D as).sum = ((a + as.sum : ℤ) : ℝ) / D
    rw [ih, Int.cast_add, add_div]

private lemma rationalVertex_of_isStep {D : ℤ} (hD : 0 < D) {as : List ℤ} (hn : 0 < as.length)
    {x : ℝ} (hx : IsStep B2 (rationalSites D as) x) :
    ∃ j ∈ range as.length, ∃ k : ℤ, x = rationalVertex D as j + k := by
  obtain ⟨v, hv⟩ := b2_isStep_modular hx
  have hlen : (rationalSites D as).length = as.length := List.length_map _
  rw [hlen, rationalSites_sum] at hv
  let n : ℤ := as.length
  have hnz : 0 < n := by dsimp [n]; exact_mod_cast hn
  let j : ℕ := (v % n).toNat
  have hj : (j : ℤ) = v % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hnz.ne')
  have hjn : (j : ℤ) < n := hj.trans_lt (Int.emod_lt_of_pos _ hnz)
  refine ⟨j, mem_range.mpr (by dsimp [n] at hjn; exact_mod_cast hjn), v / n, ?_⟩
  have hq : (j : ℝ) + (n : ℝ) * ((v / n : ℤ) : ℝ) = v := by
    exact_mod_cast (show (j : ℤ) + n * (v / n) = v by rw [hj, Int.emod_add_mul_ediv])
  have hnR : (0 : ℝ) < as.length := by exact_mod_cast hn
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have he : (as.length : ℝ) * rationalVertex D as j = (as.sum : ℝ) / D - (as.length : ℝ) / 2 + j := by
    unfold rationalVertex rationalStepNum rationalStepDen
    push_cast
    field_simp
    ring
  change (j : ℝ) + (as.length : ℝ) * ((v / n : ℤ) : ℝ) = v at hq
  apply (mul_left_cancel₀ hnR.ne')
  rw [mul_add, he]
  linarith only [hv, hq]

private lemma fract_int_div_eq_emod_div {D : ℤ} (hD : 0 < D) (x : ℤ) :
    Int.fract ((x : ℝ) / D) = ((x % D : ℤ) : ℝ) / D := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have he : (x : ℝ) / D = ((x % D : ℤ) : ℝ) / D + ((x / D : ℤ) : ℝ) := by
    apply (div_eq_iff hDR.ne').mpr
    have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.emod_add_ediv_mul x D)
    push_cast at h
    rw [add_mul, div_mul_cancel₀ _ hDR.ne']
    exact h.symm
  rw [he, Int.fract_add_intCast, Int.fract_eq_self]
  have hnon : (0 : ℝ) ≤ ((x % D : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg x hD.ne'
  have hlt : (((x % D : ℤ) : ℝ)) < D := by exact_mod_cast Int.emod_lt_of_pos x hD
  exact ⟨div_nonneg hnon hDR.le, (div_lt_one hDR).mpr hlt⟩

private lemma rational_score_eq {D : ℤ} (hD : 0 < D) {as : List ℤ} (hn : 0 < as.length) (j : ℕ) :
    pot B2 (rationalSites D as) (rationalVertex D as j) =
      (rationalStepScore D as j : ℝ) / (rationalStepDen D as : ℝ) ^ 2 + (as.length : ℝ) / 6 := by
  let W := rationalStepDen D as
  let V := rationalStepNum D as j
  let n := as.length
  have hW := rationalStepDen_pos hD hn
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr (a : ℤ) :
      B2 (rationalVertex D as j - (a : ℝ) / D) =
        (((V - 2 * n * a) % W) * (((V - 2 * n * a) % W) - W) : ℤ) / (W : ℝ) ^ 2 + 1 / 6 := by
    have he : rationalVertex D as j - (a : ℝ) / D = ((V - 2 * n * a : ℤ) : ℝ) / W := by
      change (V : ℝ) / W - (a : ℝ) / D = _
      push_cast
      have hWdef : (W : ℝ) = 2 * (n : ℝ) * (D : ℝ) := by simp [W, n, rationalStepDen]
      field_simp
      rw [hWdef]
      ring
    rw [he, B2, fract_int_div_eq_emod_div hW]
    push_cast
    field_simp
    ring
  unfold pot rationalSites
  rw [List.map_map]
  change (as.map fun a : ℤ => B2 (rationalVertex D as j - (a : ℝ) / D)).sum =
    (rationalStepScore D as j : ℝ) / (W : ℝ) ^ 2 + (as.length : ℝ) / 6
  simp_rw [hr]
  let f (a : ℤ) : ℤ := ((V - 2 * n * a) % W) * (((V - 2 * n * a) % W) - W)
  change (as.map fun a => (f a : ℝ) / (W : ℝ) ^ 2 + 1 / 6).sum =
    ((as.map f).sum : ℝ) / (W : ℝ) ^ 2 + (as.length : ℝ) / 6
  clear hr hW hWR hD' hn' hD hn
  generalize (W : ℝ) ^ 2 = w
  suffices ∀ bs : List ℤ, (bs.map fun a => (f a : ℝ) / w + 1 / 6).sum =
      ((bs.map f).sum : ℝ) / w + (bs.length : ℝ) / 6 from this as
  intro bs
  induction bs with
  | nil => simp
  | cons a bs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.cast_add, add_div, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    ring

/-- All greedy choices on a rational prefix are given by an exact integer recurrence.
The next numerator is reduced modulo the next denominator, and ties are preserved. -/
theorem b2_rational_step_iff {D : ℤ} (hD : 0 < D) {as : List ℤ} (hn : 0 < as.length)
    {x : ℝ} :
    IsStep B2 (rationalSites D as) x ↔
      ∃ j ∈ range as.length,
        Int.fract (x - ((rationalStepNum D as j % rationalStepDen D as : ℤ) : ℝ) /
          rationalStepDen D as) = 0 ∧
        ∀ k ∈ range as.length, rationalStepScore D as j ≤ rationalStepScore D as k := by
  let ys := rationalSites D as
  let W := rationalStepDen D as
  have hW := rationalStepDen_pos hD hn
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hmod (j : ℕ) : rationalVertex D as j =
      ((rationalStepNum D as j % W : ℤ) : ℝ) / W + ((rationalStepNum D as j / W : ℤ) : ℝ) := by
    change (rationalStepNum D as j : ℝ) / W = _
    apply (div_eq_iff hWR.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ hWR.ne']
    exact_mod_cast (Int.emod_add_ediv_mul (rationalStepNum D as j) W).symm
  have hcmp (j k : ℕ) : pot B2 ys (rationalVertex D as j) ≤ pot B2 ys (rationalVertex D as k) ↔
      rationalStepScore D as j ≤ rationalStepScore D as k := by
    change pot B2 (rationalSites D as) _ ≤ pot B2 (rationalSites D as) _ ↔ _
    rw [rational_score_eq hD hn, rational_score_eq hD hn, add_le_add_iff_right,
      div_le_div_iff_of_pos_right (by positivity : 0 < (W : ℝ) ^ 2)]
    exact Int.cast_le
  constructor
  · intro hx
    obtain ⟨j, hj, k, hk⟩ := rationalVertex_of_isStep hD hn hx
    refine ⟨j, hj, ?_, fun i _ => (hcmp j i).mp ?_⟩
    · rw [hk, hmod j]
      rw [show ((rationalStepNum D as j % W : ℤ) : ℝ) / W +
        ((rationalStepNum D as j / W : ℤ) : ℝ) + (k : ℝ) -
        ((rationalStepNum D as j % W : ℤ) : ℝ) / W =
        (((rationalStepNum D as j / W : ℤ) + k : ℤ) : ℝ) by push_cast; ring,
        Int.fract_intCast]
    · have hi := hx (rationalVertex D as i)
      rwa [hk, pot_int_shift B2_kernel] at hi
  · rintro ⟨j, _, hj, hmin⟩
    obtain ⟨y, hy⟩ := exists_step B2_kernel B2_continuous ys
    obtain ⟨k, hk, v, hv⟩ := rationalVertex_of_isStep hD hn hy
    have hc := (hcmp j k).mpr (hmin k hk)
    rw [← pot_int_shift B2_kernel ys (rationalVertex D as k) v, ← hv] at hc
    have he : ∃ u : ℤ, x = rationalVertex D as j + u := by
      obtain ⟨u, hu⟩ := Int.fract_eq_zero_iff.mp hj
      refine ⟨u - (rationalStepNum D as j / W), ?_⟩
      rw [hmod j, Int.cast_sub]
      change (u : ℝ) = x - ((rationalStepNum D as j % W : ℤ) : ℝ) / W at hu
      linarith only [hu]
    obtain ⟨u, hu⟩ := he
    intro t
    change pot B2 ys x ≤ pot B2 ys t
    rw [hu, pot_int_shift B2_kernel]
    exact hc.trans (hy t)

end GreedyDiscrepancy.Circle
