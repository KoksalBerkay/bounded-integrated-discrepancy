import GreedyDiscrepancy.Torus
import GreedyDiscrepancy.CircleCells

/-! Separation in each coordinate at a greedy insertion. -/

namespace GreedyDiscrepancy.Torus

open Circle MeasureTheory

private lemma single_le_sum_map {α : Type*} (xs : List α) {x : α} (hx : x ∈ xs)
    (g : α → ℝ) (hg : ∀ y ∈ xs, 0 ≤ g y) : g x ≤ (xs.map g).sum := by
  apply List.single_le_sum
  · intro r hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
    exact hg y hy
  · exact List.mem_map_of_mem hx

private noncomputable def slice {α : Type*} (xs : List α) (u w : α → ℝ) (t : ℝ) : ℝ :=
  (xs.map fun x => w x * f (t - u x)).sum

private noncomputable def slope {α : Type*} (xs : List α) (u w : α → ℝ) (t : ℝ) : ℝ :=
  (xs.map fun x => w x * (2 * Int.fract (t - u x) - 1)).sum

private noncomputable def gain {α : Type*} (xs : List α) (u w : α → ℝ) (t s : ℝ) : ℝ :=
  (xs.map fun x => w x * max 0 (Int.fract (t - u x) + s - 1)).sum

private lemma slice_increment {α : Type*} (xs : List α) (u w : α → ℝ) (t s : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    slice xs u w (t + s) - slice xs u w t =
      s * slope xs u w t + (xs.map w).sum * s^2 - 2 * gain xs u w t s := by
  induction xs with
  | nil => simp [slice, slope, gain]
  | cons x xs ih =>
    have hr := term_right_eq (t - u x) s hs hs'
    have he : f (t + s - u x) - f (t - u x) =
        s * (2 * Int.fract (t - u x) - 1) + s^2 -
          2 * max 0 (Int.fract (t - u x) + s - 1) := by
      unfold f
      rw [show t + s - u x = t - u x + s by ring]
      linarith
    simp only [slice, slope, gain, List.map_cons, List.sum_cons] at ih ⊢
    linear_combination w x * he + ih

private lemma slice_reflect {α : Type*} (xs : List α) (u w : α → ℝ) (t : ℝ) :
    slice xs (fun x => -u x) w t = slice xs u w (-t) := by
  unfold slice
  congr 1
  apply List.map_congr_left
  intro x _
  rw [show t - -u x = -(-t - u x) by ring, f_even]

private lemma slope_nonneg {α : Type*} (xs : List α) (u w : α → ℝ) (t : ℝ)
    (hw : ∀ x ∈ xs, 0 ≤ w x) (hW : 0 < (xs.map w).sum)
    (ht : ∀ y, slice xs u w t ≤ slice xs u w y) : 0 ≤ slope xs u w t := by
  let W := (xs.map w).sum
  let A := slope xs u w t
  by_contra hn
  have hA : A < 0 := lt_of_not_ge hn
  let s := min 1 (-A / (2 * W))
  have hs : 0 < s := lt_min zero_lt_one (div_pos (neg_pos.mpr hA) (by positivity))
  have hs' : s ≤ 1 := min_le_left _ _
  have hsmall : s * (2 * W) ≤ -A :=
    (le_div_iff₀ (show 0 < 2 * W by positivity)).mp (min_le_right _ _)
  have hgain : 0 ≤ gain xs u w t s := by
    unfold gain
    apply List.sum_nonneg
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact mul_nonneg (hw x hx) (le_max_left _ _)
  have hi := slice_increment xs u w t s hs.le hs'
  have hstep := ht (t + s)
  have hbad := mul_neg_of_pos_of_neg hs (show A + W * s < 0 by nlinarith)
  change _ = s * A + W * s^2 - _ at hi
  nlinarith

private lemma weighted_separation {α : Type*} (xs : List α) (u w : α → ℝ) (t : ℝ)
    (hw : ∀ x ∈ xs, 0 ≤ w x)
    (ht : ∀ y, slice xs u w t ≤ slice xs u w y)
    {x : α} (hx : x ∈ xs) (hwx : 0 < w x) :
    w x / (2 * (xs.map w).sum) ≤ Int.fract (u x - t) := by
  let W := (xs.map w).sum
  have hxW : w x ≤ W := single_le_sum_map xs hx w hw
  have hW : 0 < W := hwx.trans_le hxW
  let u' : α → ℝ := fun y => -u y
  have ht' (y : ℝ) : slice xs u' w (-t) ≤ slice xs u' w y := by
    simpa only [u', slice_reflect, neg_neg] using ht (-y)
  have hA := slope_nonneg xs u w t hw hW ht
  have hA' := slope_nonneg xs u' w (-t) hw hW ht'
  let D : α → ℝ := fun y => w y * (2 - 2 * (Int.fract (t - u y) + Int.fract (u y - t)))
  have hD (y : α) (hy : y ∈ xs) : 0 ≤ D y := by
    have h := fract_add_fract_neg_le (t - u y)
    rw [neg_sub] at h
    exact mul_nonneg (hw y hy) (by linarith)
  have hsum : (xs.map D).sum = -(slope xs u w t + slope xs u' w (-t)) := by
    unfold slope
    have he : D = fun y => 0 -
        (w y * (2 * Int.fract (t - u y) - 1) +
         w y * (2 * Int.fract (-t - u' y) - 1)) := by
      funext y
      dsimp [D, u']
      rw [show -t - -u y = u y - t by ring]
      ring
    rw [he, sum_map_sub, sum_map_const, mul_zero, sum_map_add, zero_sub]
  have hDx := single_le_sum_map xs hx D hD
  have hDx0 := hD x hx
  have hAz : slope xs u w t = 0 := by linarith
  have hfractsum : Int.fract (t - u x) + Int.fract (u x - t) = 1 := by
    have hDz : D x = 0 := by linarith
    dsimp [D] at hDz
    rcases mul_eq_zero.mp hDz with he | he
    · exact (hwx.ne' he).elim
    · linarith
  let s := w x / W
  have hs : 0 ≤ s := div_nonneg hwx.le hW.le
  have hs' : s ≤ 1 := (div_le_one hW).mpr hxW
  have hWs : W * s = w x := by dsimp [s]; field_simp
  have hsdiv : w x / (2 * W) = s / 2 := by dsimp [s]; ring
  rw [hsdiv]
  let d := Int.fract (u x - t)
  change s / 2 ≤ d
  by_cases hd : s ≤ d
  · linarith
  · have hG := single_le_sum_map xs hx
      (fun y => w y * max 0 (Int.fract (t - u y) + s - 1))
      (fun y hy => mul_nonneg (hw y hy) (le_max_left _ _))
    change _ ≤ gain xs u w t s at hG
    rw [max_eq_right (by dsimp [d] at hd; linarith)] at hG
    have hi := slice_increment xs u w t s hs hs'
    rw [hAz, mul_zero, zero_add] at hi
    have hmin := ht (t + s)
    have hWsq : W * s^2 = w x * s := by
      linear_combination s * hWs
    have hineq : 0 ≤ w x * (2 * d - s) := by
      dsimp [d]
      change _ = W * s^2 - _ at hi
      rw [hWsq] at hi
      nlinarith [mul_nonneg hwx.le (sub_nonneg.mpr hfractsum.le),
        mul_nonneg hwx.le (sub_nonneg.mpr hfractsum.ge)]
    rcases (mul_nonneg_iff.mp hineq) with h | h
    · linarith [h.2]
    · linarith [h.1]

private lemma pot_slice (xs : List Point) (s t : ℝ) :
    pot K xs (s, t) =
      slice xs Prod.fst (fun x => f (t - x.2)) s - xs.length / 9 := by
  unfold pot slice
  change (xs.map fun x => f (s - x.1) * f (t - x.2) - 1 / 9).sum = _
  rw [sum_map_sub, sum_map_const]
  have he : (fun x : Point => f (s - x.1) * f (t - x.2)) =
      fun x => f (t - x.2) * f (s - x.1) := by funext x; exact mul_comm _ _
  rw [he]
  ring

private lemma weight_sum_le {xs : List Point} {z : Point} (hz : IsStep K xs z) :
    (xs.map fun x => f (z.2 - x.2)).sum ≤ 13 / 36 * xs.length := by
  let w : Point → ℝ := fun x => f (z.2 - x.2)
  let v : Point → ℝ := fun x => f (z.1 - x.1)
  let A := (xs.map fun x => w x * v x).sum
  let W := (xs.map w).sum
  let V := (xs.map v).sum
  let n : ℝ := xs.length
  have hpot : pot K xs z = A - n / 9 := pot_slice xs z.1 z.2
  have havg : pot K xs z ≤ ∫ t in (0 : ℝ)..1, pot K xs (z.1, t) := by
    have hc : Continuous fun t => pot K xs (z.1, t) :=
      (pot_continuous K_continuous xs).comp (continuous_const.prodMk continuous_id)
    simpa using intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (intervalIntegrable_const (c := pot K xs z)) (hc.intervalIntegrable _ _) (fun t _ => hz (z.1, t))
  have heg : (∫ t in (0 : ℝ)..1, pot K xs (z.1, t)) = V / 3 - n / 9 := by
    rw [integral_pot_snd]
    change (xs.map fun x => v x / 3 - 1 / 9).sum = _
    rw [sum_map_sub, sum_map_const]
    simp only [div_eq_mul_inv, mul_comm _ (3 : ℝ)⁻¹, sum_map_mul_left, V, n, one_mul]
  have hlo : (V + W) / 4 - n / 16 ≤ A := by
    have hpt (x : Point) : v x / 4 + w x / 4 - 1 / 16 ≤ w x * v x := by
      have hv : 0 ≤ v x - 1 / 4 := sub_nonneg.mpr (f_bounds _).1
      have hw : 0 ≤ w x - 1 / 4 := sub_nonneg.mpr (f_bounds _).1
      nlinarith [mul_nonneg hv hw]
    have hsum := sum_map_le xs (fun x _ => hpt x)
    rw [sum_map_sub, sum_map_add, sum_map_const] at hsum
    simp only [div_eq_mul_inv, mul_comm _ (4 : ℝ)⁻¹, sum_map_mul_left] at hsum
    change (4 : ℝ)⁻¹ * V + 4⁻¹ * W - n * (1 / 16) ≤ A at hsum
    linarith
  have hzero := step_pot_le_zero hz
  rw [hpot, heg] at havg
  rw [hpot] at hzero
  change W ≤ 13 / 36 * n
  linarith

private lemma coordinate_fst {xs : List Point} {z x : Point} (hz : IsStep K xs z) (hx : x ∈ xs) :
    9 / (26 * (xs.length : ℝ)) ≤ Int.fract (x.1 - z.1) ∧
    9 / (26 * (xs.length : ℝ)) ≤ Int.fract (z.1 - x.1) := by
  let w : Point → ℝ := fun y => f (z.2 - y.2)
  let W := (xs.map w).sum
  have hw (y : Point) (_ : y ∈ xs) : 0 ≤ w y := (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (f_bounds _).1
  have hwx' : 1 / 4 ≤ w x := (f_bounds _).1
  have hwx : 0 < w x := by linarith
  have hW : 0 < W := hwx.trans_le (single_le_sum_map xs hx w hw)
  have hWb : W ≤ 13 / 36 * xs.length := weight_sum_le hz
  have hn : (0 : ℝ) < xs.length := by
    exact_mod_cast List.length_pos_of_mem hx
  have hratio : 9 / (26 * (xs.length : ℝ)) ≤ w x / (2 * W) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hwx' (show 0 ≤ 26 * (xs.length : ℝ) by positivity)
    linarith
  have hmin (t : ℝ) : slice xs Prod.fst w z.1 ≤ slice xs Prod.fst w t := by
    have hh := hz (t, z.2)
    obtain ⟨z₁, z₂⟩ := z
    rw [pot_slice, pot_slice] at hh
    exact (sub_le_sub_iff_right _).mp hh
  have hmin' (t : ℝ) : slice xs (fun y => -y.1) w (-z.1) ≤ slice xs (fun y => -y.1) w t := by
    rw [slice_reflect, slice_reflect, neg_neg]
    exact hmin (-t)
  refine ⟨hratio.trans (weighted_separation xs Prod.fst w z.1 hw hmin hx hwx), ?_⟩
  have hh := weighted_separation xs (fun y => -y.1) w (-z.1) hw hmin' hx hwx
  rw [show -x.1 - -z.1 = z.1 - x.1 by ring] at hh
  exact hratio.trans hh

private lemma pot_swap (xs : List Point) (z : Point) :
    pot K (xs.map Prod.swap) z.swap = pot K xs z := by
  unfold pot
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  change f (z.2 - x.2) * f (z.1 - x.1) - 1 / 9 = f (z.1 - x.1) * f (z.2 - x.2) - 1 / 9
  rw [mul_comm]

/-- Each new coordinate is separated from each old coordinate in both circular directions. -/
theorem coordinate_separation {xs : List Point} {z x : Point} (hz : IsStep K xs z) (hx : x ∈ xs) :
    (9 / (26 * (xs.length : ℝ)) ≤ Int.fract (z.1 - x.1) ∧
      9 / (26 * (xs.length : ℝ)) ≤ Int.fract (x.1 - z.1)) ∧
    (9 / (26 * (xs.length : ℝ)) ≤ Int.fract (z.2 - x.2) ∧
      9 / (26 * (xs.length : ℝ)) ≤ Int.fract (x.2 - z.2)) := by
  have hz' : IsStep K (xs.map Prod.swap) z.swap := by
    intro u
    rw [pot_swap]
    have hu := pot_swap xs u.swap
    rw [Prod.swap_swap] at hu
    rw [hu]
    exact hz u.swap
  have hx' : x.swap ∈ xs.map Prod.swap := List.mem_map_of_mem hx
  have hh := coordinate_fst hz' hx'
  simp only [List.length_map, Prod.fst_swap] at hh
  exact ⟨(coordinate_fst hz hx).symm, hh.symm⟩

end GreedyDiscrepancy.Torus
