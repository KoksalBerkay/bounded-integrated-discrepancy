import GreedyDiscrepancy.TorusDecayRate
import GreedyDiscrepancy.TorusDecayAxis

set_option warningAsError true

namespace GreedyDiscrepancy.Torus

private noncomputable def jointTentEnergy (xs : List Point) (d : ℕ) : ℝ :=
  energy (smoothProduct (tent (decayMesh d)) (tent (decayMesh d))) xs

private lemma joint_tent_band_le {xs : List Point} {z : Point} (hz : IsStep K xs z)
    (d : ℕ) (M : ℝ) (hM : ∀ (second : Bool) (q : ℝ),
      Real.sqrt (pairTotal xs xs (localizedKernel second q d)) ≤ M) :
    |jointTentEnergy xs (d + 1) - jointTentEnergy xs d| ≤
      (6400 / (decayMesh d)^2) * M * (-pot K xs z) := by
  let h := decayMesh d
  let b := decayMesh (d + 1)
  have hh : 0 < h := decayMesh_pos d
  have hb : 0 < b := decayMesh_pos (d + 1)
  have hbe : b = h / 2 := decayMesh_succ d
  have hh' : h ≤ 1 / 2 := by linarith [decayMesh_le d]
  have hb' : b ≤ 1 / 2 := by linarith [decayMesh_le (d + 1)]
  let F₁ := smoothDensity (tent b) (tent b) xs
  let F₀ := smoothDensity (tent h) (tent h) xs
  let U := liftedPotential xs z
  have c₁ : Continuous F₁ := smoothDensity_continuous (tent_continuous b) (tent_continuous b) xs
  have c₀ : Continuous F₀ := smoothDensity_continuous (tent_continuous h) (tent_continuous h) xs
  have h₁ : jointTentEnergy xs (d + 1) = torusMean (fun w => F₁ w * U w) :=
    smoothProduct_energy_eq (tent_continuous b) (tent_continuous b)
      (tent_periodic b) (tent_periodic b) (tent_mean hb hb') (tent_mean hb hb')
      (tent_even b) (tent_even b) xs z
  have h₀ : jointTentEnergy xs d = torusMean (fun w => F₀ w * U w) :=
    smoothProduct_energy_eq (tent_continuous h) (tent_continuous h)
      (tent_periodic h) (tent_periodic h) (tent_mean hh hh') (tent_mean hh hh')
      (tent_even h) (tent_even h) xs z
  have hF : Continuous (fun w => F₁ w - F₀ w) := c₁.sub c₀
  have hU : Continuous U := liftedPotential_continuous xs z
  have hmul : Continuous (fun w => F₁ w * U w) := c₁.mul hU
  have hmul' : Continuous (fun w => F₀ w * U w) := c₀.mul hU
  rw [h₁, h₀, ← torusMean_sub hmul hmul']
  simp_rw [← sub_mul]
  apply liftedPotential_pair_abs_le hz hF
  intro w
  have he : F₁ w - F₀ w =
      tentDetail xs false h w.1 (fun y => tent b (w.2 - y)) +
        tentDetail xs true h w.2 (fun y => tent h (w.1 - y)) := by
    unfold F₁ F₀ smoothDensity tentDetail
    rw [show b = h / 2 from hbe]
    simp only [project, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true]
    rw [show (xs.map (fun x => tent (h / 2) (w.1 - x.1) * tent (h / 2) (w.2 - x.2))).sum -
      (xs.length : ℝ) - ((xs.map fun x => tent h (w.1 - x.1) * tent h (w.2 - x.2)).sum - xs.length) =
      (xs.map (fun x => tent (h / 2) (w.1 - x.1) * tent (h / 2) (w.2 - x.2))).sum -
        (xs.map fun x => tent h (w.1 - x.1) * tent h (w.2 - x.2)).sum by ring]
    rw [← sum_map_sub, ← sum_map_add]
    congr 1
    apply List.map_congr_left
    intro x _
    ring
  rw [he]
  have ha := tentDetail_tent_le xs false d w.1 w.2 b hbe.ge (by linarith)
  have hc := tentDetail_tent_le xs true d w.2 w.1 h (by linarith) le_rfl
  have hcoef : 0 ≤ 3200 / h^2 := by positivity
  have ha' := ha.trans (mul_le_mul_of_nonneg_left (hM false w.1) hcoef)
  have hc' := hc.trans (mul_le_mul_of_nonneg_left (hM true w.2) hcoef)
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ (3200 / h^2) * M + (3200 / h^2) * M := add_le_add ha' hc'
    _ = _ := by dsimp only [h]; ring

private lemma joint_tent_telescope {xs : List Point} {z : Point} (hz : IsStep K xs z)
    (d : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hloc : ∀ s ≤ d, ∀ (second : Bool) (q : ℝ),
      Real.sqrt (pairTotal xs xs (localizedKernel second q s)) ≤ M) :
    jointTentEnergy xs d ≤
      (16 / (decayMesh 0)^4) * Real.sqrt (energy K xs) * (-pot K xs z) +
        (6400 / (decayMesh d)^2) * M * (-pot K xs z) := by
  have hp : 0 ≤ -pot K xs z := neg_nonneg.mpr (step_pot_le_zero hz)
  induction d with
  | zero =>
    exact (joint_tent_base_le hz (decayMesh_pos 0) (by linarith [decayMesh_le 0])).trans
      (le_add_of_nonneg_right (by positivity))
  | succ d ih =>
    have ha := ih (fun s hs => hloc s (hs.trans (Nat.le_succ _)))
    have hb := (le_abs_self _).trans (joint_tent_band_le hz d M (hloc d (Nat.le_succ _)))
    rw [decayMesh_succ]
    have he : (6400 / (decayMesh d / 2)^2) = 4 * (6400 / (decayMesh d)^2) := by ring
    rw [he]
    have hn : 0 ≤ (6400 / (decayMesh d)^2) * M * (-pot K xs z) := by positivity
    linarith

/-- Joint energy bound at fixed dyadic width, in terms of the largest
localized norm used in the telescope. -/
theorem energy_le_decayMesh {init xs : List Point} {z : Point}
    (hxs : GreedyFrom K init xs) (hz : IsStep K xs z)
    (d : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hloc : ∀ s ≤ d, ∀ (second : Bool) (q : ℝ),
      Real.sqrt (pairTotal xs xs (localizedKernel second q s)) ≤ M) :
    energy K xs ≤ ((init.length : ℝ)^2 + xs.length) * decayMesh d +
      (16 / (decayMesh 0)^4) * Real.sqrt (energy K xs) * (-pot K xs z) +
      (6400 / (decayMesh d)^2) * M * (-pot K xs z) := by
  have hres := joint_tent_residual_le hxs (decayMesh_pos d) (by linarith [decayMesh_le d])
  change energy K xs - jointTentEnergy xs d ≤ _ at hres
  linarith [joint_tent_telescope hz d hM hloc]

private lemma localized_norm_le_horizon {init xs : List Point} (hxs : GreedyFrom K init xs)
    {n : ℝ} (hn : 1 ≤ n) (hlen : (xs.length : ℝ) ≤ n) {d s : ℕ} (hs : s ≤ d)
    (hd : 1 / (256 * n) ≤ decayMesh d) (hdep : (d : ℝ) + 1 ≤ 6 * Real.log (2 * n))
    (second : Bool) (q : ℝ) :
    Real.sqrt (pairTotal xs xs (localizedKernel second q s)) ≤
      18 * ((init.length : ℝ)^2 + 1) * Real.sqrt (n * Real.log (2 * n)) := by
  let U := (init.length : ℝ)^2 + 1
  let L := Real.log (2 * n)
  have hU : 1 ≤ U := by dsimp [U]; nlinarith [sq_nonneg (init.length : ℝ)]
  have hL : 1 / 2 ≤ L := (decay_log_bounds hn).1
  have hn0 : 0 < n := by linarith
  have hL0 : 0 < L := by linarith
  have h := (localized_energy_bound hxs second q s).2
  have hw := decayMesh_pos s
  have hwlo := hd.trans (decayMesh_mono hs)
  have hfirst : 2 * U / decayWidth s ≤ 64 * U * n := by
    rw [decayWidth_eq_mesh]
    apply (div_le_iff₀ (by positivity : 0 < 8 * decayMesh s)).mpr
    have hp := mul_le_mul_of_nonneg_left hwlo (show 0 ≤ 512 * U * n by positivity)
    have he : 512 * U * n * (1 / (256 * n)) = 2 * U := by field_simp; ring
    rw [he] at hp
    exact hp.trans_eq (by ring)
  have hs' : (s : ℝ) + 1 ≤ 6 * L := by
    have hcast : (s : ℝ) ≤ d := by exact_mod_cast hs
    linarith
  have hsecond : 30 * (xs.length : ℝ) * ((s : ℝ) + 1) ≤ 180 * n * L := by
    have hp := mul_le_mul (mul_le_mul_of_nonneg_left hlen (by norm_num : (0 : ℝ) ≤ 30)) hs'
      (by positivity) (by positivity)
    exact hp.trans_eq (by ring)
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ n * L)]
    have h1 : 64 * U * n ≤ 128 * U * (n * L) := by
      nlinarith [mul_nonneg (show 0 ≤ U * n by positivity) (sub_nonneg.mpr hL)]
    have h2 : (128 * U + 180) ≤ (18 * U)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ U by positivity) (sub_nonneg.mpr hU)]
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ n * L by positivity)
    change pairTotal xs xs (localizedKernel second q s) ≤ (18 * U)^2 * (n * L)
    change pairTotal xs xs (localizedKernel second q s) ≤
      2 * U / decayWidth s + 30 * (xs.length : ℝ) * ((s : ℝ) + 1) at h
    linarith

private lemma insertion_budget_le_horizon {m j n : ℝ} (hn : 1 ≤ n) (hj : j ≤ n) :
    m^2 + j ≤ (m^2 + 1) * n := by
  nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hn)]

private lemma energy_sqrt_le_horizon {init xs : List Point} (hxs : GreedyFrom K init xs)
    {n : ℝ} (hn : 1 ≤ n) (hlen : (xs.length : ℝ) ≤ n) :
    Real.sqrt (energy K xs) ≤ ((init.length : ℝ)^2 + 1) * Real.sqrt n := by
  let m : ℝ := init.length
  let U := m^2 + 1
  change Real.sqrt (energy K xs) ≤ U * Real.sqrt n
  have hU : 1 ≤ U := by dsimp [U]; nlinarith [sq_nonneg m]
  have hn0 : 0 ≤ n := by linarith
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · rw [mul_pow, Real.sq_sqrt hn0]
    have hUU : U ≤ U^2 := by nlinarith
    exact (energy_le_linear hxs).trans ((insertion_budget_le_horizon (m := m) hn hlen).trans
      (mul_le_mul_of_nonneg_right hUU hn0))

/-- Joint energy of every nonempty greedy continuation on the real lifts of
the two-torus, with an explicit constant uniform in the seed locations. -/
theorem energy_le_five_sixths {init xs : List Point}
    (hxs : GreedyFrom K init xs) (hn : 1 ≤ xs.length) :
    energy K xs ≤
      (3000000000 * ((init.length : ℝ)^2 + 1)) *
        (xs.length : ℝ) ^ (5 / 6 : ℝ) *
        Real.log (2 * (xs.length : ℝ)) ^ (1 / 6 : ℝ) := by
  let m : ℝ := init.length
  let n : ℝ := xs.length
  let L := Real.log (2 * n)
  let T := n ^ (5 / 6 : ℝ) * L ^ (1 / 6 : ℝ)
  let U := m^2 + 1
  have hn' : 1 ≤ n := by dsimp [n]; exact_mod_cast hn
  have hL : 0 < L := by dsimp [L]; linarith [(decay_log_bounds hn').1]
  have hU : 1 ≤ U := by dsimp [U]; nlinarith [sq_nonneg m]
  have hU0 : 0 ≤ U := by linarith
  obtain ⟨d, hd, hdep, hfirst, hband, hroot⟩ := exists_joint_decay_mesh hn'
  change n * decayMesh d ≤ T at hfirst
  change Real.sqrt (n * L) / (decayMesh d)^2 ≤ 16384 * T at hband
  change Real.sqrt n ≤ 2 * T at hroot
  have hT : 1 / 2 ≤ T := by
    have h := Real.sqrt_le_sqrt hn'
    rw [Real.sqrt_one] at h
    linarith
  have hUT : 1 / 2 ≤ U * T := by
    have h := mul_le_mul_of_nonneg_right hU (by linarith : 0 ≤ T)
    linarith
  have hEq : 3000000000 * U * n ^ (5 / 6 : ℝ) * L ^ (1 / 6 : ℝ) = 3000000000 * (U * T) := by
    dsimp [T]
    ring
  change energy K xs ≤ 3000000000 * U * n ^ (5 / 6 : ℝ) * L ^ (1 / 6 : ℝ)
  rw [hEq]
  apply energy_le_of_growth_bound hxs
  · have h := mul_le_mul_of_nonneg_left hT hU0
    dsimp [U] at h
    change (5 / 36 : ℝ) * m^2 ≤ _
    nlinarith [sq_nonneg m]
  · intro ys z hys hylen hz hp
    have hlen : (ys.length : ℝ) ≤ n := by
      dsimp [n]
      exact_mod_cast hylen.le
    let M := 18 * U * Real.sqrt (n * L)
    have hM : 0 ≤ M := by positivity
    have hwidth := energy_le_decayMesh hys hz d hM
      (fun s hs second q => localized_norm_le_horizon hys hn' hlen hs hd hdep second q)
    have hN : m^2 + (ys.length : ℝ) ≤ U * n := insertion_budget_le_horizon hn' hlen
    have hE : Real.sqrt (energy K ys) ≤ U * Real.sqrt n :=
      energy_sqrt_le_horizon hys hn' hlen
    have hp0 : 0 ≤ -pot K ys z := neg_nonneg.mpr (step_pot_le_zero hz)
    have hp1 : -pot K ys z ≤ 1 := by linarith
    have h₁ : (m^2 + (ys.length : ℝ)) * decayMesh d ≤ U * T := by
      calc
        _ ≤ (U * n) * decayMesh d := mul_le_mul_of_nonneg_right hN (decayMesh_pos d).le
        _ = U * (n * decayMesh d) := by ring
        _ ≤ U * T := mul_le_mul_of_nonneg_left hfirst hU0
    have hbase : (16 / (decayMesh 0)^4) = 268435456 := by norm_num [decayMesh, decayWidth]
    have h₂ : (16 / (decayMesh 0)^4) * Real.sqrt (energy K ys) * (-pot K ys z) ≤
        536870912 * (U * T) := by
      rw [hbase]
      have hb := (mul_le_mul_of_nonneg_left hroot hU0)
      have hEb := hE.trans hb
      calc
        _ ≤ (268435456 * Real.sqrt (energy K ys)) * 1 :=
          mul_le_mul_of_nonneg_left hp1 (by positivity)
        _ ≤ (268435456 * (U * (2 * T))) * 1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hEb (by norm_num)) (by norm_num)
        _ = _ := by ring
    have h₃ : (6400 / (decayMesh d)^2) * M * (-pot K ys z) ≤ 1887436800 * (U * T) := by
      calc
        _ ≤ ((6400 / (decayMesh d)^2) * M) * 1 :=
          mul_le_mul_of_nonneg_left hp1 (by positivity)
        _ = (6400 * 18 * U) * (Real.sqrt (n * L) / (decayMesh d)^2) := by dsimp [M]; ring
        _ ≤ (6400 * 18 * U) * (16384 * T) := mul_le_mul_of_nonneg_left hband (by positivity)
        _ = _ := by ring
    change energy K ys ≤ (m^2 + (ys.length : ℝ)) * decayMesh d +
      (16 / (decayMesh 0)^4) * Real.sqrt (energy K ys) * (-pot K ys z) +
      (6400 / (decayMesh d)^2) * M * (-pot K ys z) at hwidth
    linarith

private lemma marginal_tent_band_le {xs : List Point} {z : Point} (hz : IsStep K xs z)
    (second : Bool) (d : ℕ) (M : ℝ) (hM : ∀ q : ℝ,
      Real.sqrt (pairTotal xs xs (localizedKernel second q d)) ≤ M) :
    |energy (smoothMarginal second (decayMesh (d + 1))) xs -
      energy (smoothMarginal second (decayMesh d)) xs| ≤
      (900 / Real.sqrt (decayMesh d)) * M * (-pot K xs z) := by
  let h := decayMesh d
  let b := decayMesh (d + 1)
  have hh : 0 < h := decayMesh_pos d
  have hb : 0 < b := decayMesh_pos (d + 1)
  have hbe : b = h / 2 := decayMesh_succ d
  have hh' : h ≤ 1 / 2 := by linarith [decayMesh_le d]
  have hb' : b ≤ 1 / 2 := by linarith [decayMesh_le (d + 1)]
  let F₁ := marginalDensity second b xs
  let F₀ := marginalDensity second h xs
  let U := liftedPotential xs z
  have c₁ : Continuous F₁ := marginalDensity_continuous second b xs
  have c₀ : Continuous F₀ := marginalDensity_continuous second h xs
  have h₁ : energy (smoothMarginal second b) xs = torusMean (fun w => F₁ w * U w) :=
    marginal_tent_energy_eq hb hb' second xs z
  have h₀ : energy (smoothMarginal second h) xs = torusMean (fun w => F₀ w * U w) :=
    marginal_tent_energy_eq hh hh' second xs z
  have hF : Continuous (fun w => F₁ w - F₀ w) := c₁.sub c₀
  have hU : Continuous U := liftedPotential_continuous xs z
  have hmul : Continuous (fun w => F₁ w * U w) := c₁.mul hU
  have hmul' : Continuous (fun w => F₀ w * U w) := c₀.mul hU
  change |energy (smoothMarginal second b) xs - energy (smoothMarginal second h) xs| ≤ _
  rw [h₁, h₀, ← torusMean_sub hmul hmul']
  simp_rw [← sub_mul]
  apply liftedPotential_pair_abs_le hz hF
  intro w
  have he : F₁ w - F₀ w = tentDetail xs second h (project second w) (fun _ => 1) := by
    unfold F₁ F₀ marginalDensity tentDetail
    rw [hbe]
    simp only [mul_one, sum_map_sub]
    ring
  rw [he]
  have ha := tentDetail_const_le xs second d (project second w)
  have hcoef : 300 / h * Real.sqrt (decayWidth d) ≤ 900 / Real.sqrt h := by
    rw [decayWidth_eq_mesh]
    change 300 / h * Real.sqrt (8 * h) ≤ _
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    have h8 : Real.sqrt 8 ≤ 3 := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3 by norm_num)]
      apply Real.sqrt_le_sqrt
      norm_num
    calc
      _ ≤ 300 / h * (3 * Real.sqrt h) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8 (Real.sqrt_nonneg h)) (by positivity)
      _ = _ := by
        have hs := Real.sqrt_pos.mpr hh
        field_simp
        rw [Real.sq_sqrt hh.le]
        ring
  have hA := (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg
      (pairTotal xs xs (localizedKernel second (project second w) d))))
  exact ha.trans (hA.trans (mul_le_mul_of_nonneg_left (hM (project second w)) (by positivity)))

private lemma marginal_tent_telescope {xs : List Point} {z : Point} (hz : IsStep K xs z)
    (second : Bool) (d : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hloc : ∀ s ≤ d, ∀ q : ℝ,
      Real.sqrt (pairTotal xs xs (localizedKernel second q s)) ≤ M) :
    energy (smoothMarginal second (decayMesh d)) xs ≤
      (6 / (decayMesh 0)^2) * Real.sqrt (energy K xs) * (-pot K xs z) +
        (3600 / Real.sqrt (decayMesh d)) * M * (-pot K xs z) := by
  have hp : 0 ≤ -pot K xs z := neg_nonneg.mpr (step_pot_le_zero hz)
  induction d with
  | zero =>
    exact (marginal_tent_base_le hz second (decayMesh_pos 0) (by linarith [decayMesh_le 0])).trans
      (le_add_of_nonneg_right (by positivity))
  | succ d ih =>
    have ha := ih (fun s hs => hloc s (hs.trans (Nat.le_succ _)))
    have hb := (le_abs_self _).trans (marginal_tent_band_le hz second d M (hloc d (Nat.le_succ _)))
    have hh := decayMesh_pos d
    have hp' := decayMesh_pos (d + 1)
    have hc : 4500 / Real.sqrt (decayMesh d) ≤ 3600 / Real.sqrt (decayMesh (d + 1)) := by
      apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hh) (Real.sqrt_pos.mpr hp')).mpr
      have hs : Real.sqrt (decayMesh (d + 1)) ≤ (4 / 5) * Real.sqrt (decayMesh d) := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow, Real.sq_sqrt hp'.le, Real.sq_sqrt hh.le, decayMesh_succ]
        nlinarith
      linarith
    have hu := mul_le_mul_of_nonneg_right hc (show 0 ≤ M * (-pot K xs z) by positivity)
    have hco : (4500 / Real.sqrt (decayMesh d)) * (M * (-pot K xs z)) =
        (3600 / Real.sqrt (decayMesh d)) * M * (-pot K xs z) +
          (900 / Real.sqrt (decayMesh d)) * M * (-pot K xs z) := by ring
    rw [hco] at hu
    nlinarith

/-- Marginal energy bound at fixed dyadic width, with the localized norms
controlled through that depth. -/
theorem marginal_energy_le_decayMesh {init xs : List Point} {z : Point}
    (hxs : GreedyFrom K init xs) (hz : IsStep K xs z)
    (second : Bool) (d : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hloc : ∀ s ≤ d, ∀ q : ℝ,
      Real.sqrt (pairTotal xs xs (localizedKernel second q s)) ≤ M) :
    energy (marginalKernel second) xs ≤ ((init.length : ℝ)^2 + xs.length) * decayMesh d +
      (6 / (decayMesh 0)^2) * Real.sqrt (energy K xs) * (-pot K xs z) +
      (3600 / Real.sqrt (decayMesh d)) * M * (-pot K xs z) := by
  have hres := marginal_tent_residual_le hxs second (decayMesh_pos d) (by linarith [decayMesh_le d])
  linarith [marginal_tent_telescope hz second d hM hloc]

/-- Either marginal energy is bounded at every nonempty prefix whose next
greedy insertion increases the joint energy. -/
theorem marginal_energy_le_two_thirds {init xs : List Point} {z : Point}
    (hxs : GreedyFrom K init xs) (hn : 1 ≤ xs.length) (hz : IsStep K xs z)
    (hg : energy K xs < energy K (z :: xs)) (second : Bool) :
    energy (marginalKernel second) xs ≤
      (1000000 * ((init.length : ℝ)^2 + 1)) *
        (xs.length : ℝ) ^ (2 / 3 : ℝ) *
        Real.log (2 * (xs.length : ℝ)) ^ (1 / 3 : ℝ) := by
  let m : ℝ := init.length
  let n : ℝ := xs.length
  let L := Real.log (2 * n)
  let T := n ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ)
  let U := m^2 + 1
  have hn' : 1 ≤ n := by dsimp [n]; exact_mod_cast hn
  have hL : 0 < L := by dsimp [L]; linarith [(decay_log_bounds hn').1]
  have hU0 : 0 ≤ U := by dsimp [U]; positivity
  obtain ⟨d, hd, hdep, hfirst, hband, hroot⟩ := exists_marginal_decay_mesh hn'
  change n * decayMesh d ≤ T at hfirst
  change Real.sqrt (n * L) / Real.sqrt (decayMesh d) ≤ 12 * T at hband
  change Real.sqrt n ≤ 2 * T at hroot
  let M := 18 * U * Real.sqrt (n * L)
  have hM : 0 ≤ M := by positivity
  have hw := marginal_energy_le_decayMesh hxs hz second d hM
    (fun s hs q => localized_norm_le_horizon hxs hn' (show (xs.length : ℝ) ≤ n from le_rfl)
      hs hd hdep second q)
  have hN : m^2 + n ≤ U * n := insertion_budget_le_horizon hn' le_rfl
  have hE : Real.sqrt (energy K xs) ≤ U * Real.sqrt n := energy_sqrt_le_horizon hxs hn' le_rfl
  have hp0 : 0 ≤ -pot K xs z := neg_nonneg.mpr (step_pot_le_zero hz)
  have hp1 : -pot K xs z ≤ 1 := by
    rw [energy_cons K_even, K_zero] at hg
    linarith
  have h₁ : (m^2 + n) * decayMesh d ≤ U * T := by
    calc
      _ ≤ (U * n) * decayMesh d := mul_le_mul_of_nonneg_right hN (decayMesh_pos d).le
      _ = U * (n * decayMesh d) := by ring
      _ ≤ U * T := mul_le_mul_of_nonneg_left hfirst hU0
  have hbase : (6 / (decayMesh 0)^2) = 24576 := by norm_num [decayMesh, decayWidth]
  have h₂ : (6 / (decayMesh 0)^2) * Real.sqrt (energy K xs) * (-pot K xs z) ≤ 49152 * (U * T) := by
    rw [hbase]
    have hEb := hE.trans (mul_le_mul_of_nonneg_left hroot hU0)
    calc
      _ ≤ (24576 * Real.sqrt (energy K xs)) * 1 := mul_le_mul_of_nonneg_left hp1 (by positivity)
      _ ≤ (24576 * (U * (2 * T))) * 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEb (by norm_num)) (by norm_num)
      _ = _ := by ring
  have h₃ : (3600 / Real.sqrt (decayMesh d)) * M * (-pot K xs z) ≤ 777600 * (U * T) := by
    calc
      _ ≤ ((3600 / Real.sqrt (decayMesh d)) * M) * 1 :=
        mul_le_mul_of_nonneg_left hp1 (by positivity)
      _ = (3600 * 18 * U) * (Real.sqrt (n * L) / Real.sqrt (decayMesh d)) := by dsimp [M]; ring
      _ ≤ (3600 * 18 * U) * (12 * T) := mul_le_mul_of_nonneg_left hband (by positivity)
      _ = _ := by ring
  change energy (marginalKernel second) xs ≤
    (m^2 + n) * decayMesh d +
      (6 / (decayMesh 0)^2) * Real.sqrt (energy K xs) * (-pot K xs z) +
      (3600 / Real.sqrt (decayMesh d)) * M * (-pot K xs z) at hw
  change energy (marginalKernel second) xs ≤
    1000000 * U * n ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ)
  have hEq : 1000000 * U * n ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) = 1000000 * (U * T) := by
    dsimp [T]
    ring
  rw [hEq]
  linarith [show 0 ≤ U * T by positivity]

end GreedyDiscrepancy.Torus
