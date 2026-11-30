import GreedyDiscrepancy.NonConvexFourier
import GreedyDiscrepancy.EnergyGeneral

/-!
# Even kernels given by cosine series

`kser c t = ∑ₖ 2 cₖ cos(2π(k+1)t)`. With `CS k xs = ∑ cos(2π(k+1)x)` and `SN k xs = ∑ sin(2π(k+1)x)`:

* the potential is the trigonometric series with coefficients `2cₖ CSₖ`, `2cₖ SNₖ` (`pot_kser`);
* the energy is `∑ₖ 2cₖ (CSₖ² + SNₖ²)` (`energy_kser`);
* a symmetric second difference multiplies the coefficients by `2cos(ωₖh) − 2` (`tser_d2`).
-/

namespace GreedyDiscrepancy
namespace Fourier

open Real Circle

/-- The cosine-series kernel with coefficients `c k` at frequency `k+1`. -/
noncomputable def kser (c : ℕ → ℝ) : ℝ → ℝ := tser (fun k => 2 * c k) (fun _ => 0)

noncomputable def CS (k : ℕ) (xs : List ℝ) : ℝ := (xs.map fun x => cos (om k * x)).sum
noncomputable def SN (k : ℕ) (xs : List ℝ) : ℝ := (xs.map fun x => sin (om k * x)).sum

lemma abs_CS_le (k : ℕ) (xs : List ℝ) : |CS k xs| ≤ xs.length := by
  induction xs with
  | nil => simp [CS]
  | cons x xs ih =>
    simp only [CS, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    have := abs_cos_le_one (om k * x)
    linarith [abs_add_le (cos (om k * x)) (xs.map fun x => cos (om k * x)).sum]

lemma abs_SN_le (k : ℕ) (xs : List ℝ) : |SN k xs| ≤ xs.length := by
  induction xs with
  | nil => simp [SN]
  | cons x xs ih =>
    simp only [SN, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    have := abs_sin_le_one (om k * x)
    linarith [abs_add_le (sin (om k * x)) (xs.map fun x => sin (om k * x)).sum]

variable {A B A' B' c : ℕ → ℝ}

lemma summable_mul_bdd {u : ℕ → ℝ} (hu : Summable fun k => |u k|) {v : ℕ → ℝ} {C : ℝ}
    (hv : ∀ k, |v k| ≤ C) : Summable fun k => |u k * v k| := by
  refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) (hu.mul_right C)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv k) (abs_nonneg _)

lemma tser_add (hA : Summable fun k => |A k|) (hB : Summable fun k => |B k|)
    (hA' : Summable fun k => |A' k|) (hB' : Summable fun k => |B' k|) (t : ℝ) :
    tser A B t + tser A' B' t = tser (fun k => A k + A' k) (fun k => B k + B' k) t := by
  unfold tser
  rw [← (summable_term hA hB t).tsum_add (summable_term hA' hB' t)]
  congr 1; funext k; ring

lemma summable_two_mul (hc : Summable fun k => |c k|) : Summable fun k => |2 * c k| := by
  simpa [abs_mul] using hc.mul_left 2

/-- The potential of a cosine-series kernel. -/
lemma pot_kser (hc : Summable fun k => |c k|) (xs : List ℝ) (t : ℝ) :
    pot (kser c) xs t =
      tser (fun k => 2 * c k * CS k xs) (fun k => 2 * c k * SN k xs) t := by
  induction xs with
  | nil => simp [pot, tser, CS, SN]
  | cons x xs ih =>
    rw [pot_cons, ih]
    have hterm : kser c (t - x) =
        tser (fun k => 2 * c k * cos (om k * x)) (fun k => 2 * c k * sin (om k * x)) t := by
      unfold kser tser
      congr 1; funext k
      rw [show om k * (t - x) = om k * t - om k * x by ring, cos_sub]; ring
    rw [hterm]
    have h1 : Summable fun k => |2 * c k * cos (om k * x)| :=
      summable_mul_bdd (summable_two_mul hc) (fun k => abs_cos_le_one _)
    have h2 : Summable fun k => |2 * c k * sin (om k * x)| :=
      summable_mul_bdd (summable_two_mul hc) (fun k => abs_sin_le_one _)
    have h3 : Summable fun k => |2 * c k * CS k xs| :=
      summable_mul_bdd (summable_two_mul hc) (fun k => abs_CS_le k xs)
    have h4 : Summable fun k => |2 * c k * SN k xs| :=
      summable_mul_bdd (summable_two_mul hc) (fun k => abs_SN_le k xs)
    rw [tser_add h1 h2 h3 h4]
    congr 1 <;> funext k <;> simp only [CS, SN, List.map_cons, List.sum_cons] <;> ring

/-- Summing a trigonometric series over a list of points. -/
lemma sum_tser (hA : Summable fun k => |A k|) (hB : Summable fun k => |B k|) (ys : List ℝ) :
    (ys.map fun x => tser A B x).sum = ∑' k, (A k * CS k ys + B k * SN k ys) := by
  induction ys with
  | nil => simp [CS, SN]
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have h1 := summable_term hA hB y
    have h2 : Summable fun k => A k * CS k ys + B k * SN k ys := by
      refine Summable.of_norm_bounded ((hA.mul_right (ys.length : ℝ)).add
        (hB.mul_right (ys.length : ℝ))) (fun k => ?_)
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_CS_le k ys) (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_SN_le k ys) (abs_nonneg _)
    unfold tser
    rw [← h1.tsum_add h2]
    congr 1; funext k
    simp only [CS, SN, List.map_cons, List.sum_cons]; ring

/-- **The energy of a cosine-series kernel.** -/
lemma energy_kser (hc : Summable fun k => |c k|) (xs : List ℝ) :
    energyF (kser c) xs = ∑' k, 2 * c k * (CS k xs ^ 2 + SN k xs ^ 2) := by
  unfold energyF
  simp_rw [pot_kser hc xs]
  rw [sum_tser (summable_mul_bdd (summable_two_mul hc) (fun k => abs_CS_le k xs))
    (summable_mul_bdd (summable_two_mul hc) (fun k => abs_SN_le k xs))]
  congr 1; funext k; ring

/-- A symmetric second difference of a trigonometric series. -/
lemma tser_d2 (hA : Summable fun k => |A k|) (hB : Summable fun k => |B k|) (t h : ℝ) :
    tser A B (t + h) + tser A B (t - h) - 2 * tser A B t =
      tser (fun k => A k * (2 * cos (om k * h) - 2)) (fun k => B k * (2 * cos (om k * h) - 2)) t := by
  unfold tser
  have s1 := summable_term hA hB (t + h)
  have s2 := summable_term hA hB (t - h)
  have s3 := (summable_term hA hB t).mul_left 2
  rw [← s1.tsum_add s2, ← tsum_mul_left, ← (s1.add s2).tsum_sub s3]
  congr 1; funext k
  rw [show om k * (t + h) = om k * t + om k * h by ring,
    show om k * (t - h) = om k * t - om k * h by ring, cos_add, cos_sub, sin_add, sin_sub]
  ring

lemma abs_two_cos_sub_two_le (x : ℝ) : |2 * cos x - 2| ≤ x ^ 2 := by
  have h1 := cos_le_one x
  have h2 : 1 - x ^ 2 / 2 ≤ cos x := one_sub_sq_div_two_le_cos
  rw [abs_of_nonpos (by linarith)]
  linarith

end Fourier
end GreedyDiscrepancy
