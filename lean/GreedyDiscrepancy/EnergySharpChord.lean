import GreedyDiscrepancy.CircleRepair
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

/-- Logarithmic profile for the two arms of a chord. -/
noncomputable def logChordProfile (u v : ℝ) : ℝ :=
  if 0 < min u v then min u v * (1 + Real.log ((u + v) / (2 * min u v))) else 0

lemma logChordProfile_comm (u v : ℝ) : logChordProfile u v = logChordProfile v u := by
  simp [logChordProfile, min_comm, add_comm]

lemma le_logChordProfile (u v : ℝ) :
    min u v ≤ logChordProfile u v := by
  unfold logChordProfile
  split_ifs with h
  · have hlog : 0 ≤ Real.log ((u + v) / (2 * min u v)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (by positivity)]
      linarith [min_le_left u v, min_le_right u v]
    nlinarith
  · exact le_of_not_gt h

lemma logChordProfile_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ logChordProfile u v := (le_min hu hv).trans (le_logChordProfile u v)

private lemma two_mul_prod_div_le_profile {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : 0 < u + v) : 2 * u * v / (u + v) ≤ logChordProfile u v := by
  wlog huv : u ≤ v generalizing u v
  · rw [logChordProfile_comm, show 2 * u * v / (u + v) = 2 * v * u / (v + u) by ring]
    exact this hv hu (by linarith) (by linarith)
  rcases hu.eq_or_lt with rfl | hu
  · simp [logChordProfile, min_eq_left huv]
  rw [logChordProfile, min_eq_left huv, if_pos hu]
  have hy : 0 < (u + v) / (2 * u) := by positivity
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv, inv_div] at hl
  calc
    _ = u * (2 - (2 * u) / (u + v)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hu.le

lemma logChordProfile_split {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : 0 < u + v + w) :
    logChordProfile u v + u * w / (u + v + w) ≤ logChordProfile u (v + w) := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [logChordProfile, min_eq_left hv, min_eq_left (add_nonneg hv hw)]
  rcases hv.eq_or_lt with rfl | hv
  · have hmin : u * w / (u + w) ≤ min u w := by
      rw [le_min_iff]
      constructor <;> rw [div_le_iff₀ (by positivity)] <;> nlinarith [sq_nonneg u, sq_nonneg w]
    simpa [logChordProfile, min_eq_right hu.le] using
      hmin.trans (le_logChordProfile u w)
  let F (s : ℝ) := logChordProfile u s - u * Real.log (u + s)
  have hFle (s : ℝ) (hs : 0 < s) (hsu : s ≤ u) :
      F s = s * (1 + Real.log ((u + s) / (2 * s))) - u * Real.log (u + s) := by
    simp only [F, logChordProfile, min_eq_right hsu, if_pos hs]
  have hFge (s : ℝ) (hs : u ≤ s) : F s = u * (1 - Real.log (2 * u)) := by
    dsimp only [F]
    rw [logChordProfile, min_eq_left hs, if_pos hu,
      Real.log_div (by linarith [hu, hs] : u + s ≠ 0) (by positivity)]
    ring
  let f (s : ℝ) := s * (1 + Real.log ((u + s) / (2 * s))) - u * Real.log (u + s)
  have hf (s : ℝ) (hs : 0 < s) : HasDerivAt f
      (Real.log ((u + s) / (2 * s)) + (s - u) / (u + s)) s := by
    have hadd : HasDerivAt (fun x : ℝ => u + x) 1 s := (hasDerivAt_id s).const_add u
    have hmul := (hasDerivAt_id s).const_mul 2
    have hy : 0 < (u + s) / (2 * s) := by positivity
    refine (((hasDerivAt_id s).mul (((hadd.div hmul (by positivity)).log hy.ne').const_add 1)).sub
      ((hadd.log (by positivity)).const_mul u)).congr_deriv ?_
    dsimp [id]
    field_simp
    ring
  have hm : MonotoneOn f (Set.Ioc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 u)
    · exact fun s hs => (hf s hs.1).continuousAt.continuousWithinAt
    · exact fun s hs => (hf s (interior_subset hs).1).differentiableAt.differentiableWithinAt
    · intro s hs
      have hsu := interior_subset (s := Set.Ioc (0 : ℝ) u) hs
      rw [(hf s hsu.1).deriv]
      have hy : 0 < (u + s) / (2 * s) := by positivity [hsu.1]
      have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
      rw [Real.log_inv, inv_div] at hl
      have he : (s - u) / (u + s) = (2 * s) / (u + s) - 1 := by
        have hspos : 0 < s := hsu.1
        field_simp [show u + s ≠ 0 by positivity]
        ring
      linarith only [hl, he]
  have hmono : F v ≤ F (v + w) := by
    by_cases huv : u ≤ v
    · rw [hFge v huv, hFge (v + w) (by linarith)]
    · have hvu : v ≤ u := by linarith
      by_cases hwu : v + w ≤ u
      · rw [hFle v hv hvu, hFle (v + w) (by positivity) hwu]
        exact hm ⟨hv, hvu⟩ ⟨by positivity, hwu⟩ (by linarith)
      · rw [hFge (v + w) (by linarith), ← hFge u le_rfl, hFle v hv hvu, hFle u hu le_rfl]
        exact hm ⟨hv, hvu⟩ ⟨hu, le_rfl⟩ hvu
  have hl := Real.log_le_sub_one_of_pos (show 0 < (u + v) / (u + v + w) by positivity)
  rw [Real.log_div (by positivity) h.ne'] at hl
  have he : (u + v) / (u + v + w) - 1 = -w / (u + v + w) := by
    field_simp
    ring
  rw [he] at hl
  have hl' := mul_le_mul_of_nonneg_left hl hu.le
  dsimp [F] at hmono
  rw [show u + (v + w) = u + v + w by ring] at hmono
  rw [mul_div_assoc]
  linarith only [hmono, hl', show u * (Real.log (u + v) - Real.log (u + v + w)) =
    u * Real.log (u + v) - u * Real.log (u + v + w) by ring,
    show u * (-w / (u + v + w)) = -(u * (w / (u + v + w))) by ring]

private lemma seed_chord {a t b : ℝ} (hat : a ≤ t) (htb : t ≤ b) (hab : a < b)
    (hb : b ≤ a + 1) (init : List ℝ) :
    chordGap (Qp init) a t b ≤ init.length * ((t - a) * (b - t) / (b - a)) := by
  induction init with
  | nil => simp [Qp_nil, chordGap]
  | cons x xs ih =>
    rw [Qp_cons, chordGap_add']
    have := chordGap_phi_le (x := x) hat htb hab hb
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Witness form of the logarithmic chord bound. -/
def LogRepairInv (c m d : ℝ) (xs : List ℝ) : Prop :=
  ∀ a t b : ℝ, a ≤ t → t ≤ b → a < b → b ≤ a + 1 →
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ (t - a) * (b - t) ∧
      chordGap (Qp xs) a t b ≤ c * logChordProfile (t - a) (b - t) +
        m / 2 * Real.sqrt q - d / 2 * q

private lemma logRepairInv_init (init : List ℝ) : LogRepairInv 1 init.length 0 init := by
  intro a t b hat htb hab hb
  refine ⟨(t - a) * (b - t), by positivity, le_rfl, ?_⟩
  have hL : 0 < b - a := by linarith
  set p := (t - a) * (b - t)
  have hp0 : 0 ≤ p := by positivity
  have hsum := seed_chord hat htb hab hb init
  have hsq : p / (b - a) ≤ Real.sqrt p / 2 := by
    have ham := sqrt_amgm (u := t - a) (v := b - t) (by linarith) (by linarith)
    have hs0 := Real.sqrt_nonneg p
    have hss : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0
    rw [div_le_iff₀ hL]
    nlinarith
  have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ init.length)
  have hw := logChordProfile_nonneg (sub_nonneg.mpr hat) (sub_nonneg.mpr htb)
  linarith

private lemma logRepairInv_uniform_init (init : List ℝ) :
    LogRepairInv (1 + (init.length : ℝ) / 2) 0 0 init := by
  intro a t b hat htb hab hb
  refine ⟨0, le_rfl, by positivity, ?_⟩
  have hsum := seed_chord hat htb hab hb init
  have hw := two_mul_prod_div_le_profile (sub_nonneg.mpr hat) (sub_nonneg.mpr htb) (by linarith)
  rw [show t - a + (b - t) = b - a by ring] at hw
  have hw' := logChordProfile_nonneg (sub_nonneg.mpr hat) (sub_nonneg.mpr htb)
  rw [show 2 * (t - a) * (b - t) / (b - a) = 2 * ((t - a) * (b - t) / (b - a)) by ring] at hw
  nlinarith [mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℝ) ≤ init.length)]

private lemma logRepairInv_step {c m d e : ℝ} (hc : 1 ≤ c) (he : e ≤ 1) {xs : List ℝ} {x : ℝ}
    (h : LogRepairInv c m d xs) (hx : IsStep B2 xs x) : LogRepairInv c m (d + e) (x :: xs) := by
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
      have hside : chordGap Qn a t y ≤ c * logChordProfile (t - a) (y - t) + m / 2 * Real.sqrt q
          - d / 2 * q - (t - a) * (y - t) / 2 := by
        rw [hsplit, chordGap_phi_concave (a := a) (t := t) (b := y) (x := y) (-1)
          (by push_cast; linarith) (by push_cast; linarith) hat hty hk1]
        linarith
      have hfr0 : 0 ≤ (t - a) / (y - a) := div_nonneg (by linarith) (by linarith)
      have hc2 := mul_le_mul_of_nonneg_left hcenter hfr0
      have heq : (t - a) / (y - a) * ((y - a) * (b - y) / (b - a)) = (t - a) * (b - y) / (b - a) := by
        field_simp [ne_of_gt (sub_pos.mpr hk1)]
      rw [heq] at hc2
      have hsq := logChordProfile_split (u := t - a) (v := y - t) (w := b - y)
        (by linarith) (by linarith) (by linarith) (by linarith)
      rw [show t - a + (y - t) + (b - y) = b - a by ring, show y - t + (b - y) = b - t by ring] at hsq
      have hgain := mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ c)
      have hgain0 : 0 ≤ (t - a) * (b - y) / (b - a) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hc hgain0, mul_le_mul_of_nonneg_right he hq0]
    · obtain ⟨q, hq0, hqp, hq⟩ := h y t b hyt htb hk2 (by linarith)
      refine ⟨q, hq0, hqp.trans (by nlinarith), ?_⟩
      rw [chordGap_split_right Qn hk1 hk2]
      have hside : chordGap Qn y t b ≤ c * logChordProfile (t - y) (b - t) + m / 2 * Real.sqrt q
          - d / 2 * q - (t - y) * (b - t) / 2 := by
        rw [hsplit, chordGap_phi_concave (a := y) (t := t) (b := b) (x := y) 0
          (by push_cast; linarith) (by push_cast; linarith) hyt htb hk2]
        linarith
      have hfr0 : 0 ≤ (b - t) / (b - y) := div_nonneg (by linarith) (by linarith)
      have hc2 := mul_le_mul_of_nonneg_left hcenter hfr0
      have heq : (b - t) / (b - y) * ((y - a) * (b - y) / (b - a)) = (b - t) * (y - a) / (b - a) := by
        field_simp [ne_of_gt (sub_pos.mpr hk2)]
      rw [heq] at hc2
      have hsq := logChordProfile_split (u := b - t) (v := t - y) (w := y - a)
        (by linarith) (by linarith) (by linarith) (by linarith)
      rw [show b - t + (t - y) + (y - a) = b - a by ring, show t - y + (y - a) = t - a by ring,
        logChordProfile_comm (b - t) (t - y), logChordProfile_comm (b - t) (t - a)] at hsq
      have hgain := mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ c)
      have hgain0 : 0 ≤ (b - t) * (y - a) / (b - a) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hc hgain0, mul_le_mul_of_nonneg_right he hq0]
  · obtain ⟨q, hq0, hqp, hq⟩ := h a t b hat htb hab hb
    refine ⟨q, hq0, hqp, ?_⟩
    rw [chordGap_add', chordGap_phi_concave j hj1 hj2 hat htb hab]
    nlinarith [mul_le_mul_of_nonneg_right he hq0]

theorem b2_log_repair_inv {init xs : List ℝ} (hxs : GreedyFrom B2 init xs) :
    LogRepairInv 1 init.length (xs.length - init.length) xs := by
  induction hxs with
  | base => simpa using logRepairInv_init init
  | step _ hx ih =>
    have := logRepairInv_step le_rfl le_rfl ih hx
    simpa [List.length_cons, Nat.cast_add, Nat.cast_one, add_sub_right_comm] using this

theorem Qp_chordGap_log_uniform {init xs : List ℝ} (hxs : GreedyFrom B2 init xs)
    {a t b : ℝ} (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) (hb : b ≤ a + 1) :
    chordGap (Qp xs) a t b ≤ (1 + (init.length : ℝ) / 2) * logChordProfile (t - a) (b - t) := by
  have h : LogRepairInv (1 + (init.length : ℝ) / 2) 0 0 xs := by
    induction hxs with
    | base => exact logRepairInv_uniform_init init
    | step _ hx ih =>
      simpa using logRepairInv_step (by linarith [Nat.cast_nonneg (α := ℝ) init.length] : 1 ≤ 1 + (init.length : ℝ) / 2)
        (by norm_num : (0 : ℝ) ≤ 1) ih hx
  obtain ⟨q, _, _, hq⟩ := h a t b hat htb hab hb
  simpa using hq

theorem Qp_chordGap_log_ge {init xs : List ℝ} (hxs : GreedyFrom B2 init xs)
    (hd : (init.length : ℝ) < xs.length)
    {h a t b : ℝ} (hh : 0 < h) (hu : h ≤ t - a) (hv : h ≤ b - t) (hb : b - a ≤ 1) :
    chordGap (Qp xs) a t b ≤
      (2 + min (init.length : ℝ) ((init.length : ℝ) ^ 2 / (4 * (xs.length - init.length) * h))) / 2 *
        logChordProfile (t - a) (b - t) := by
  have hat : a ≤ t := by linarith
  have htb : t ≤ b := by linarith
  have hab : a < b := by linarith
  have hb' : b ≤ a + 1 := by linarith
  have hd' : (0 : ℝ) < xs.length - init.length := sub_pos.mpr hd
  rcases le_total (init.length : ℝ) ((init.length : ℝ) ^ 2 / (4 * (xs.length - init.length) * h))
    with hm | hm
  · rw [min_eq_left hm, show (2 + (init.length : ℝ)) / 2 = 1 + (init.length : ℝ) / 2 by ring]
    exact Qp_chordGap_log_uniform hxs hat htb hab hb'
  · rw [min_eq_right hm]
    obtain ⟨q, hq0, _, hq⟩ := b2_log_repair_inv hxs a t b hat htb hab hb'
    have hs := complete_square (m := (init.length : ℝ)) hd' hq0
    have hw := (le_min hu hv).trans (le_logChordProfile (t - a) (b - t))
    have hc : 0 ≤ (init.length : ℝ) ^ 2 / (4 * (xs.length - init.length) * h) := by positivity
    have he : (init.length : ℝ) ^ 2 / (4 * (xs.length - init.length) * h) * h =
        2 * ((init.length : ℝ) ^ 2 / (8 * (xs.length - init.length))) := by
      field_simp
      ring
    nlinarith [mul_le_mul_of_nonneg_left hw hc]

end GreedyDiscrepancy.Circle
