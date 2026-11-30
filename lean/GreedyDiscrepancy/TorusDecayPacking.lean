import GreedyDiscrepancy.TorusEnergy
import GreedyDiscrepancy.TorusSeparation
import Mathlib.Data.List.Sort

set_option warningAsError true

namespace GreedyDiscrepancy.Torus

/-- The coordinate in which to make the localized comparison. -/
def project (second : Bool) (z : Point) : ℝ := if second then z.2 else z.1

/-- The points inserted after the seed, in reverse insertion order. -/
def inserted (init xs : List Point) : List Point := xs.take (xs.length - init.length)

lemma inserted_cons {init xs : List Point} (hxs : GreedyFrom K init xs) (z : Point) :
    inserted init (z :: xs) = z :: inserted init xs := by
  have hlen := greedy_length_le hxs
  have h : (z :: xs).length - init.length = (xs.length - init.length) + 1 := by
    simp only [List.length_cons]
    omega
  unfold inserted
  rw [h]
  rfl

private lemma inserted_fract_separated {init xs : List Point} (hxs : GreedyFrom K init xs)
    (second : Bool) :
    (inserted init xs).Pairwise (fun z x =>
      9 / (26 * (xs.length : ℝ)) ≤ Int.fract (project second z - project second x) ∧
      9 / (26 * (xs.length : ℝ)) ≤ Int.fract (project second x - project second z)) := by
  induction hxs with
  | base => simp [inserted]
  | @step ys z hys hz ih =>
    rw [inserted_cons hys, List.pairwise_cons]
    by_cases he : ys = []
    · subst ys
      simp [inserted]
    have hp : (0 : ℝ) < ys.length := by
      exact_mod_cast List.length_pos_iff.mpr he
    have hle : 9 / (26 * ((z :: ys).length : ℝ)) ≤ 9 / (26 * (ys.length : ℝ)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    refine ⟨?_, ih.imp (fun h => ⟨hle.trans h.1, hle.trans h.2⟩)⟩
    intro x hx
    have hx' := List.mem_of_mem_take hx
    have hsep := coordinate_separation hz hx'
    cases second with
    | false => exact ⟨hle.trans hsep.1.1, hle.trans hsep.1.2⟩
    | true => exact ⟨hle.trans hsep.2.1, hle.trans hsep.2.2⟩

private lemma fract_fract_sub (a x y : ℝ) :
    Int.fract (Int.fract (x - a) - Int.fract (y - a)) = Int.fract (x - y) := by
  have h : Int.fract (x - a) - Int.fract (y - a) =
      x - y + ((⌊y - a⌋ - ⌊x - a⌋ : ℤ) : ℝ) := by
    push_cast
    linarith [Int.fract_add_floor (x - a), Int.fract_add_floor (y - a)]
  rw [h, Int.fract_add_intCast]

private lemma length_mul_le_of_sorted_spacing {δ a b : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ)
    {xs : List ℝ} (hs : xs.Pairwise (fun x y => δ ≤ y - x))
    (hin : ∀ x ∈ xs, a ≤ x ∧ x ≤ b) :
    (xs.length : ℝ) * δ ≤ b - a + δ := by
  induction xs generalizing a with
  | nil => simp; linarith
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hs with ⟨hx, hxs⟩
    have hax := hin x (by simp)
    cases xs with
    | nil => simp; linarith
    | cons y ys =>
      have hyx := hx y (by simp)
      have hby := (hin y (by simp)).2
      have hrest (v : ℝ) (hv : v ∈ y :: ys) : x + δ ≤ v ∧ v ≤ b :=
        ⟨by linarith [hx v hv], (hin v (by simp [hv])).2⟩
      have h := ih (a := x + δ) (by linarith) hxs hrest
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h ⊢
      linarith

/-- The postseed projections in an arc of length L obey the projected packing bound.
The arc starts at the lift a and includes its two endpoints. -/
theorem inserted_arc_count_le {init xs : List Point} (hxs : GreedyFrom K init xs)
    (second : Bool) (a : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    (((inserted init xs).countP (fun x => decide (Int.fract (project second x - a) ≤ L)) :
      ℕ) : ℝ) ≤ 1 + (26 / 9) * xs.length * L := by
  classical
  by_cases h0 : xs = []
  · subst xs
    simp [inserted]
  let δ := 9 / (26 * (xs.length : ℝ))
  let r := fun x => Int.fract (project second x - a)
  let points := ((inserted init xs).filter fun x => decide (r x ≤ L)).map r
  have hn : (0 : ℝ) < xs.length := by exact_mod_cast List.length_pos_iff.mpr h0
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hspace : points.Pairwise (fun x y => δ ≤ |y - x|) := by
    have hp := (inserted_fract_separated hxs second).filter (fun x => decide (r x ≤ L))
    apply hp.map r
    intro x y hxy
    have hbound (z : Point) : 0 ≤ r z ∧ r z < 1 :=
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    rcases le_total (r x) (r y) with h | h
    · have he : Int.fract (r y - r x) = r y - r x :=
        Int.fract_eq_self.mpr ⟨by linarith, by linarith [(hbound y).2, (hbound x).1]⟩
      rw [abs_of_nonneg (sub_nonneg.mpr h), ← he, fract_fract_sub]
      exact hxy.2
    · have he : Int.fract (r x - r y) = r x - r y :=
        Int.fract_eq_self.mpr ⟨by linarith, by linarith [(hbound x).2, (hbound y).1]⟩
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), ← he, fract_fract_sub]
      exact hxy.1
  let sorted := points.mergeSort (fun x y => decide (x ≤ y))
  have hperm : sorted.Perm points := List.mergeSort_perm _ _
  have hsorted : sorted.Pairwise (· ≤ ·) := by
    simpa only [decide_eq_true_eq, sorted] using (List.pairwise_mergeSort' (· ≤ ·) points)
  have hs' := (hperm.pairwise_iff (R := fun x y => δ ≤ |y - x|)
    (fun h => by rwa [abs_sub_comm])).2 hspace
  have hsp : sorted.Pairwise (fun x y => δ ≤ y - x) :=
    (hsorted.and hs').imp (fun ⟨h, h'⟩ => by simpa [abs_of_nonneg (sub_nonneg.mpr h)] using h')
  have hin (x : ℝ) (hx : x ∈ sorted) : 0 ≤ x ∧ x ≤ L := by
    rcases List.mem_map.mp (hperm.mem_iff.mp hx) with ⟨z, hz, rfl⟩
    exact ⟨Int.fract_nonneg _, of_decide_eq_true (List.mem_filter.mp hz).2⟩
  have hlen := length_mul_le_of_sorted_spacing hL hδ.le hsp hin
  change (sorted.length : ℝ) * δ ≤ L - 0 + δ at hlen
  rw [hperm.length_eq] at hlen
  dsimp [points, r] at hlen
  rw [List.length_map, ← List.countP_eq_length_filter, sub_zero] at hlen
  apply le_of_mul_le_mul_right _ hδ
  calc
    _ ≤ L + δ := hlen
    _ = (1 + (26 / 9) * (xs.length : ℝ) * L) * δ := by
      dsimp [δ]
      field_simp
      ring

/-- An upper bound for the energy at a fixed horizon follows from a bound at its
strict growth steps and an upper bound for the seed. -/
theorem energy_le_of_growth_bound {init xs : List Point} (hxs : GreedyFrom K init xs)
    {B : ℝ} (hseed : (5 / 36 : ℝ) * (init.length : ℝ)^2 ≤ B)
    (hbound : ∀ {ys : List Point} {z : Point}, GreedyFrom K init ys →
      ys.length < xs.length → IsStep K ys z → (-(5 / 72 : ℝ) < pot K ys z) →
      energy K ys + 5 / 36 ≤ B) :
    energy K xs ≤ B := by
  induction hxs with
  | base => exact (energy_le_seed init).trans hseed
  | @step ys z hys hz ih =>
    have hstep := energy_cons K_even ys z
    rw [K_zero] at hstep
    by_cases hg : -(5 / 72 : ℝ) < pot K ys z
    · have hb := hbound hys (by simp) hz hg
      linarith [step_pot_le_zero hz]
    · have hb := ih (fun hy hylen hyz hyp => hbound hy (by simp; omega) hyz hyp)
      linarith

end GreedyDiscrepancy.Torus
