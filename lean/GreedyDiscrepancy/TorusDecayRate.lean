import GreedyDiscrepancy.TorusDecayTests

set_option warningAsError true

namespace GreedyDiscrepancy.Torus

lemma decayMesh_mono {i j : ℕ} (h : i ≤ j) : decayMesh j ≤ decayMesh i := by
  unfold decayMesh decayWidth
  have ht := (pow_le_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 : ℝ) / 2 < 1)).mpr h
  linarith

private lemma decayMesh_formula (d : ℕ) : decayMesh d = (1 / 2)^d / 64 := by
  unfold decayMesh decayWidth
  ring

private lemma exists_decayMesh_near {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1) :
    ∃ d : ℕ, R / 128 ≤ decayMesh d ∧ decayMesh d ≤ R / 64 := by
  classical
  have hex : ∃ d : ℕ, (1 / 2 : ℝ)^d ≤ R := by
    obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hR (by norm_num : (1 : ℝ) / 2 < 1)
    exact ⟨d, hd.le⟩
  let d := Nat.find hex
  have hd : (1 / 2 : ℝ)^d ≤ R := Nat.find_spec hex
  refine ⟨d, ?_, ?_⟩
  · rw [decayMesh_formula]
    by_cases h0 : d = 0
    · rw [h0, pow_zero]
      linarith
    · obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hh : R < (1 / 2 : ℝ)^e := by
        apply lt_of_not_ge
        intro h
        have hle : d ≤ e := Nat.find_min' hex h
        omega
      rw [he, pow_succ]
      linarith
  · rw [decayMesh_formula]
    linarith

lemma decay_log_bounds {n : ℝ} (hn : 1 ≤ n) :
    1 / 2 ≤ Real.log (2 * n) ∧ Real.log (2 * n) ≤ n := by
  have hn0 : 0 < n := by linarith
  have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have h2' := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0.ne']
  constructor
  · norm_num at h2
    linarith [Real.log_nonneg hn]
  · linarith [Real.log_le_sub_one_of_pos hn0]

private lemma depth_le_log {n : ℝ} (hn : 1 ≤ n) (d : ℕ)
    (hd : 1 / (256 * n) ≤ decayMesh d) :
    (d : ℝ) + 1 ≤ 6 * Real.log (2 * n) := by
  have hn0 : 0 < n := by linarith
  have hpowpos : 0 < (2 : ℝ)^d := by positivity
  have hm : decayMesh d * (2 : ℝ)^d = 1 / 64 := by
    rw [decayMesh_formula, div_mul_eq_mul_div, ← mul_pow]
    norm_num
  have hp := mul_le_mul_of_nonneg_right hd hpowpos.le
  rw [hm] at hp
  have he : (2 : ℝ)^d ≤ 4 * n := by
    rw [one_div, inv_mul_eq_div] at hp
    have h := (div_le_iff₀ (show 0 < 256 * n by positivity)).mp hp
    linarith
  have hl := Real.log_le_log hpowpos he
  rw [Real.log_pow, Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hn0.ne',
    show (4 : ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_ofNat] at hl
  have hl2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at hl2
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0.ne']
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [Real.log_nonneg hn,
    mul_nonneg (show (0 : ℝ) ≤ (d : ℝ) + 1 by positivity) (sub_nonneg.mpr hl2)]

private lemma sixth_root_pow (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (x ^ (1 / 6 : ℝ))^k = x ^ ((k : ℝ) / 6) := by
  rw [← Real.rpow_mul_natCast hx]
  congr 1
  ring

/-- Selection of the dyadic scale for the joint energy estimate. -/
theorem exists_joint_decay_mesh {n : ℝ} (hn : 1 ≤ n) :
    let L := Real.log (2 * n)
    let T := n ^ (5 / 6 : ℝ) * L ^ (1 / 6 : ℝ)
    ∃ d : ℕ, 1 / (256 * n) ≤ decayMesh d ∧ (d : ℝ) + 1 ≤ 6 * L ∧
      n * decayMesh d ≤ T ∧ Real.sqrt (n * L) / (decayMesh d)^2 ≤ 16384 * T ∧
      Real.sqrt n ≤ 2 * T := by
  dsimp only
  let L := Real.log (2 * n)
  let A := n ^ (1 / 6 : ℝ)
  let B := L ^ (1 / 6 : ℝ)
  let R := B / A
  let T := n ^ (5 / 6 : ℝ) * B
  have hn0 : 0 < n := by linarith
  have hL := decay_log_bounds hn
  have hLp : 0 < L := by dsimp [L]; linarith [hL.1]
  have hA : 1 ≤ A := Real.one_le_rpow hn (by norm_num)
  have hAp : 0 < A := by linarith
  have hBp : 0 < B := Real.rpow_pos_of_pos hLp _
  have hA6 : A^6 = n := by rw [sixth_root_pow _ hn0.le]; norm_num
  have hB6 : B^6 = L := by rw [sixth_root_pow _ hLp.le]; norm_num
  have hT : T = A^5 * B := by
    rw [sixth_root_pow _ hn0.le]
    rfl
  have hR : 0 < R := div_pos hBp hAp
  have hR' : R ≤ 1 :=
    (div_le_one hAp).mpr (Real.rpow_le_rpow hLp.le hL.2 (by norm_num))
  have hR6 : R^6 = L / n := by rw [div_pow, hA6, hB6]
  have hRlo : 1 / (2 * n) ≤ R := by
    have hln : 1 / (2 * n) ≤ L / n := by
      rw [show 1 / (2 * n) = (1 / 2) / n by ring]
      exact div_le_div_of_nonneg_right hL.1 hn0.le
    have hle : R^6 ≤ R := by
      calc
        R^6 = R * R^5 := by ring
        _ ≤ R * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hR.le hR') hR.le
        _ = R := mul_one _
    exact hln.trans (hR6 ▸ hle)
  obtain ⟨d, hd, hd'⟩ := exists_decayMesh_near hR hR'
  have hd0 : 1 / (256 * n) ≤ decayMesh d := by
    have eq : 1 / (256 * n) = (1 / (2 * n)) / 128 := by ring
    rw [eq]
    exact (div_le_div_of_nonneg_right hRlo (by norm_num)).trans hd
  have hnr : n * R = T := by
    rw [← hA6, hT]
    change A^6 * (B / A) = A^5 * B
    field_simp
  have hroot : Real.sqrt (n * L) = (A * B)^3 := by
    have he : n * L = ((A * B)^3)^2 := by rw [← hA6, ← hB6]; ring
    rw [he, Real.sqrt_sq (by positivity)]
  have he : Real.sqrt (n * L) / R^2 = T := by
    rw [hroot, hT]
    change (A * B)^3 / (B / A)^2 = A^5 * B
    field_simp
  have hnroot : Real.sqrt n = A^3 := by
    rw [← hA6, show A^6 = (A^3)^2 by ring, Real.sqrt_sq (by positivity)]
  have hB : 1 / 2 ≤ B := by
    by_contra! hb
    have hp := pow_lt_pow_left₀ hb hBp.le (by decide : 6 ≠ 0)
    rw [hB6] at hp
    norm_num at hp
    linarith [hL.1]
  have hApow : A^3 ≤ A^5 := pow_le_pow_right₀ hA (by decide)
  change ∃ d : ℕ, 1 / (256 * n) ≤ decayMesh d ∧ (d : ℝ) + 1 ≤ 6 * L ∧
    n * decayMesh d ≤ T ∧ Real.sqrt (n * L) / (decayMesh d)^2 ≤ 16384 * T ∧
    Real.sqrt n ≤ 2 * T
  refine ⟨d, hd0, depth_le_log hn d hd0, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left (hd'.trans (by linarith : R / 64 ≤ R)) hn0.le
    rwa [hnr] at h
  · calc
      _ ≤ Real.sqrt (n * L) / (R / 128)^2 :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
          (pow_le_pow_left₀ (by positivity) hd 2)
      _ = 16384 * (Real.sqrt (n * L) / R^2) := by ring
      _ = _ := by rw [he]
  · rw [hnroot, hT]
    have h := mul_nonneg (show 0 ≤ A^5 by positivity) (sub_nonneg.mpr hB)
    exact hApow.trans (by nlinarith)

/-- Selection of the dyadic scale for a single marginal. -/
theorem exists_marginal_decay_mesh {n : ℝ} (hn : 1 ≤ n) :
    let L := Real.log (2 * n)
    let T := n ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ)
    ∃ d : ℕ, 1 / (256 * n) ≤ decayMesh d ∧ (d : ℝ) + 1 ≤ 6 * L ∧
      n * decayMesh d ≤ T ∧ Real.sqrt (n * L) / Real.sqrt (decayMesh d) ≤ 12 * T ∧
      Real.sqrt n ≤ 2 * T := by
  dsimp only
  let L := Real.log (2 * n)
  let A := n ^ (1 / 6 : ℝ)
  let B := L ^ (1 / 6 : ℝ)
  let R := (B / A)^2
  let T := n ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ)
  have hn0 : 0 < n := by linarith
  have hL := decay_log_bounds hn
  have hLp : 0 < L := by dsimp [L]; linarith [hL.1]
  have hA : 1 ≤ A := Real.one_le_rpow hn (by norm_num)
  have hAp : 0 < A := by linarith
  have hBp : 0 < B := Real.rpow_pos_of_pos hLp _
  have hA6 : A^6 = n := by rw [sixth_root_pow _ hn0.le]; norm_num
  have hB6 : B^6 = L := by rw [sixth_root_pow _ hLp.le]; norm_num
  have hT : T = A^4 * B^2 := by
    rw [sixth_root_pow _ hn0.le, sixth_root_pow _ hLp.le]
    norm_num [T]
  have hR : 0 < R := by dsimp [R]; positivity
  have hR' : R ≤ 1 := pow_le_one₀ (div_pos hBp hAp).le
    ((div_le_one hAp).mpr (Real.rpow_le_rpow hLp.le hL.2 (by norm_num)))
  have hR3 : R^3 = L / n := by
    change ((B / A)^2)^3 = L / n
    rw [← pow_mul, div_pow]
    norm_num only [Nat.reduceMul]
    rw [hB6, hA6]
  have hRlo : 1 / (2 * n) ≤ R := by
    have hln : 1 / (2 * n) ≤ L / n := by
      rw [show 1 / (2 * n) = (1 / 2) / n by ring]
      exact div_le_div_of_nonneg_right hL.1 hn0.le
    rw [← hR3] at hln
    have hle : R^3 ≤ R := by
      calc
        R^3 = R * R^2 := by ring
        _ ≤ R * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hR.le hR') hR.le
        _ = R := mul_one _
    exact hln.trans hle
  obtain ⟨d, hd, hd'⟩ := exists_decayMesh_near hR hR'
  have hd0 : 1 / (256 * n) ≤ decayMesh d := by
    have eq : 1 / (256 * n) = (1 / (2 * n)) / 128 := by ring
    rw [eq]
    exact (div_le_div_of_nonneg_right hRlo (by norm_num)).trans hd
  have hnr : n * R = T := by
    rw [← hA6, hT]
    change A^6 * (B / A)^2 = A^4 * B^2
    field_simp
  have hroot : Real.sqrt (n * L) = (A * B)^3 := by
    have he : n * L = ((A * B)^3)^2 := by rw [← hA6, ← hB6]; ring
    rw [he, Real.sqrt_sq (by positivity)]
  have hsqrt : B / A / 12 ≤ Real.sqrt (decayMesh d) := by
    rw [← Real.sqrt_sq (show 0 ≤ B / A / 12 by positivity)]
    apply Real.sqrt_le_sqrt
    apply le_trans _ hd
    have hr : 0 ≤ (B / A)^2 := sq_nonneg _
    dsimp [R]
    rw [div_pow]
    norm_num
    linarith
  have he : Real.sqrt (n * L) / (B / A / 12) = 12 * T := by
    rw [hroot, hT]
    field_simp
  have hnroot : Real.sqrt n = A^3 := by
    rw [← hA6, show A^6 = (A^3)^2 by ring, Real.sqrt_sq (by positivity)]
  have hB : 1 / 2 ≤ B^2 := by
    by_contra! hb
    have hp := pow_lt_pow_left₀ hb (sq_nonneg B) (by decide : 3 ≠ 0)
    rw [← pow_mul] at hp
    norm_num only [Nat.reduceMul] at hp
    rw [hB6] at hp
    linarith [hL.1]
  have hApow : A^3 ≤ A^4 := pow_le_pow_right₀ hA (by decide)
  change ∃ d : ℕ, 1 / (256 * n) ≤ decayMesh d ∧ (d : ℝ) + 1 ≤ 6 * L ∧
    n * decayMesh d ≤ T ∧ Real.sqrt (n * L) / Real.sqrt (decayMesh d) ≤ 12 * T ∧
    Real.sqrt n ≤ 2 * T
  refine ⟨d, hd0, depth_le_log hn d hd0, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left (hd'.trans (by linarith : R / 64 ≤ R)) hn0.le
    rwa [hnr] at h
  · exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hsqrt).trans_eq he
  · rw [hnroot, hT]
    have h := mul_nonneg (show 0 ≤ A^4 by positivity) (sub_nonneg.mpr hB)
    exact hApow.trans (by nlinarith)

end GreedyDiscrepancy.Torus
