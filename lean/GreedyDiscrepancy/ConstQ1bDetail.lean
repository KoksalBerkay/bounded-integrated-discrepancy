import GreedyDiscrepancy.ConstQ1bRecords
import GreedyDiscrepancy.ConstQ1bBandPhase

/-!
# Reduction of M2 to the detail bound

The detail energy at the dyadic scale `dyScale (j+1)` is
`q1bDetail xs j = hScale (dyScale (j+1)) xs - hScale (dyScale j) xs / 4`.
On the binary path it equals `min(φ/6, 1/24)` in the folded phase `φ` (a plateau at `1/24`).
If the detail energies are eventually at most `1/24 + ε` at all scales, then every scale energy
is at most `4^{-k} hScale(dyScale 0) + (4/3)(1/24 + ε)`. The coarse term is at most the energy,
which is `O(log n)`, and it decays like `4^{-√(log₂ n)}` in the strip. This gives the pointwise
pair bound and hence M2 (`q1b_M2_of_detail`).
-/

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Filter Fourier

/-- The detail energy between the scales `dyScale j` and `dyScale (j+1)`. -/
noncomputable def q1bDetail (xs : List ℝ) (j : ℕ) : ℝ :=
  hScale (dyScale (j+1)) xs - hScale (dyScale j) xs / 4

lemma hScale_nonneg (s : ℝ) (xs : List ℝ) : 0 ≤ hScale s xs :=
  tsum_nonneg fun k => mul_nonneg (tentW_nonneg _ _) (by positivity)

lemma hScale_le_energy (xs : List ℝ) (j : ℕ) : hScale (dyScale j) xs ≤ energy xs := by
  have h := scale_identity xs
  rw [energyF_B2] at h
  exact h.summable.le_tsum j (fun i _ => hScale_nonneg _ _) |>.trans_eq h.tsum_eq

/-- **Coarse-to-fine induction.** If the detail energies on `[0, k)` are at most `D`, then
`hScale (dyScale k) ≤ hScale (dyScale 0) / 4^k + (4/3) D`. -/
lemma hScale_le_of_detail (xs : List ℝ) {D : ℝ} (hD0 : 0 ≤ D) :
    ∀ k : ℕ, (∀ i < k, q1bDetail xs i ≤ D) →
      hScale (dyScale k) xs ≤ hScale (dyScale 0) xs / 4 ^ k + 4 / 3 * D := by
  intro k
  induction k with
  | zero => intro _; simp; linarith
  | succ k ih =>
    intro h
    have hk := ih (fun i hi => h i (by omega))
    have hd := h k (by omega)
    unfold q1bDetail at hd
    have h4 : (4 : ℝ) ^ (k + 1) = 4 ^ k * 4 := pow_succ _ _
    have hpos : (0 : ℝ) < 4 ^ k := by positivity
    have hc := hScale_nonneg (dyScale 0) xs
    rw [h4]
    have : hScale (dyScale 0) xs / (4 ^ k * 4) = hScale (dyScale 0) xs / 4 ^ k / 4 := by
      field_simp
    rw [this]
    linarith

/-- Anchored induction: detail bounds on `[j₀, j₀ + k)` give
`hScale (dyScale (j₀ + k)) ≤ hScale (dyScale j₀) / 4^k + (4/3) D`. -/
lemma hScale_le_of_detail_from (xs : List ℝ) (j₀ : ℕ) {D : ℝ} (hD0 : 0 ≤ D) :
    ∀ k : ℕ, (∀ i, j₀ ≤ i → i < j₀ + k → q1bDetail xs i ≤ D) →
      hScale (dyScale (j₀ + k)) xs ≤ hScale (dyScale j₀) xs / 4 ^ k + 4 / 3 * D := by
  intro k
  induction k with
  | zero => intro _; simp; linarith
  | succ k ih =>
    intro h
    have hk := ih (fun i hi1 hi2 => h i hi1 (by omega))
    have hd := h (j₀ + k) (by omega) (by omega)
    unfold q1bDetail at hd
    have h4 : (4 : ℝ) ^ (k + 1) = 4 ^ k * 4 := pow_succ _ _
    have hpos : (0 : ℝ) < 4 ^ k := by positivity
    have hc := hScale_nonneg (dyScale j₀) xs
    rw [show j₀ + (k + 1) = j₀ + k + 1 by ring, h4]
    have : hScale (dyScale j₀) xs / (4 ^ k * 4) = hScale (dyScale j₀) xs / 4 ^ k / 4 := by
      field_simp
    rw [this]
    linarith

/-- The coarse term decays faster than any multiple of `log₂ n` along the strip depth. -/
lemma q1b_coarse_decay (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, B * Real.logb 2 (a : ℝ) / 2 ^ q1bSharpDepth a ≤ ε := by
  -- with m = Nat.log 2 a and t = Nat.sqrt m:  log₂ a < m + 1 ≤ (t+1)^2, and (t+1)^2 / 4^t → 0
  have hpoly : Tendsto (fun t : ℕ => ((t:ℝ) + 1) ^ 2 / (2:ℝ) ^ t) atTop (nhds 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 2)
    have h2 : Tendsto (fun t : ℕ => ((t:ℝ)) ^ 2 / (2:ℝ) ^ t * 4 + 2 * ((t:ℝ) / (2:ℝ) ^ t) * 2 * 2 +
        1 / (2:ℝ) ^ t) atTop (nhds (0 * 4 + 2 * 0 * 2 * 2 + 0)) := by
      have h3 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
      simp only [pow_one] at h3
      refine ((h1.mul_const 4).add ((h3.const_mul 2).mul_const 2 |>.mul_const 2)).add ?_
      have h4 := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
      refine h4.congr (fun t => ?_)
      simp [Function.comp, one_div]
    simp only [mul_zero, zero_mul, add_zero] at h2
    refine squeeze_zero (fun t => by positivity) (fun t => ?_) h2
    have hp : (0:ℝ) < 2 ^ t := by positivity
    rw [div_le_iff₀ hp]
    have : ((t:ℝ) ^ 2 / 2 ^ t * 4 + 2 * ((t:ℝ) / 2 ^ t) * 2 * 2 + 1 / 2 ^ t) * 2 ^ t =
        4 * (t:ℝ) ^ 2 + 8 * t + 1 := by field_simp; ring
    rw [this]; nlinarith [sq_nonneg (t:ℝ)]
  have hB : Tendsto (fun t : ℕ => |B| * (((t:ℝ) + 1) ^ 2 / (2:ℝ) ^ t)) atTop (nhds 0) := by
    simpa using hpoly.const_mul |B|
  obtain ⟨T, hT⟩ := (hB.eventually (ge_mem_nhds hε)).exists_forall_of_atTop
  -- Nat.sqrt (Nat.log 2 a) → ∞
  have hsq : Tendsto (fun a : ℕ => q1bSharpDepth a) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨2 ^ (b * b), fun a ha => ?_⟩
    unfold q1bSharpDepth
    have hlog : b * b ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by norm_num) ha
    exact Nat.le_sqrt.2 hlog
  filter_upwards [hsq.eventually_ge_atTop T, eventually_ge_atTop 1] with a ha ha1
  set t := q1bSharpDepth a
  have hlog : Real.logb 2 (a:ℝ) ≤ ((t:ℝ) + 1) ^ 2 := by
    have hm : Real.logb 2 (a:ℝ) < (Nat.log 2 a : ℝ) + 1 := by
      have hlt : (a:ℝ) < 2 ^ (Nat.log 2 a + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) a
      have ha0 : (0:ℝ) < a := by exact_mod_cast ha1
      have := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) ha0 hlt
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
      push_cast at this; linarith
    have hs : ((Nat.log 2 a : ℕ) : ℝ) + 1 ≤ ((t:ℝ) + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt' (Nat.log 2 a)
      have h' : Nat.log 2 a + 1 ≤ (t + 1) ^ 2 := by unfold t q1bSharpDepth; nlinarith [this]
      exact_mod_cast h'
    linarith
  have hT' := hT t ha
  have hpos : (0:ℝ) < 2 ^ t := by positivity
  have hlog0 : 0 ≤ Real.logb 2 (a:ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast ha1)
  calc B * Real.logb 2 (a:ℝ) / 2 ^ t ≤ |B| * (((t:ℝ) + 1) ^ 2 / 2 ^ t) := by
        rw [mul_div_assoc]
        exact mul_le_mul (le_abs_self B) (div_le_div_of_nonneg_right hlog hpos.le)
          (div_nonneg hlog0 hpos.le) (abs_nonneg B)
    _ ≤ ε := hT'

/-- **M2 from the detail bound.** Suppose that for every `ε > 0`, eventually, the detail energies of `xs n`
are at most `1/24 + ε` at every scale `j` with `q1bSharpDepth/2 ≤ j` and `j + q1bSharpDepth ≤ log₂ |xs n|`, that is,
away from the coarsest scales (seed effects) and the youngest scales (relative depth below the strip cutoff). Then the
uncovered budget M2 holds, and with it the sharp eventual bound `1/18`. -/
theorem q1b_M2_of_detail (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1) = x i :: xs i) (hg : ∀ i, IsStep B2 (xs i) (x i))
    (hD : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ j, q1bSharpDepth (xs n).length / 2 ≤ j →
      j + q1bSharpDepth (xs n).length ≤ Nat.log 2 (xs n).length → q1bDetail (xs n) j ≤ 1/24 + ε) :
    Q1bM2 xs := by
  apply q1b_M2_of_pointwise_pairs
  intro ε hε
  obtain ⟨B, hB⟩ := q1b_sharp_quotient_bounded xs x hx hg
  have hl : ∀ t, (xs t).length = (xs 0).length + t := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [hx t, List.length_cons, ih]; ring
  have hlen : Tendsto (fun n => (xs n).length) atTop atTop := by
    have hfun : (fun n => (xs n).length) = fun n => (xs 0).length + n := funext hl
    rw [hfun]; exact tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩
  have hdecay := (hlen.eventually (q1b_coarse_decay (|B|) (ε/4) (by linarith)))
  have hlen2 := hlen.eventually (eventually_ge_atTop 2)
  filter_upwards [hD (ε/8) (by linarith), hB, hdecay, hlen2] with n hDn hBn hdec h2 i hi _
  set a := (xs n).length
  set d := q1bSharpDepth a
  set j₀ := d / 2
  set k := d + 2*i
  have hlogpos : 0 < Real.logb 2 (a:ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < a by omega))
  have hE : energy (xs n) ≤ |B| * Real.logb 2 (a:ℝ) := by
    have := (div_le_iff₀ hlogpos).1 hBn
    nlinarith [le_abs_self B]
  have hpairs : 2 * i + 2 * d + 2 ≤ Nat.log 2 a := by
    have : i < (Nat.log 2 a - 2 * d) / 2 := hi
    omega
  have hdepth : ∀ m, d ≤ m → m + d ≤ Nat.log 2 a →
      hScale (dyScale m) (xs n) ≤ ε/4 + 4/3 * (1/24 + ε/8) := by
    intro m hm hm2
    have hjm : j₀ ≤ m := by omega
    have h1 := hScale_le_of_detail_from (xs n) j₀ (by linarith : (0:ℝ) ≤ 1/24 + ε/8) (m - j₀)
      (fun i' hi1 hi2 => hDn i' hi1 (by omega))
    rw [show j₀ + (m - j₀) = m by omega] at h1
    have h2' := hScale_le_energy (xs n) j₀
    have hexp : d ≤ 2 * (m - j₀) := by omega
    have h4m : (2:ℝ) ^ d ≤ 4 ^ (m - j₀) := by
      calc (2:ℝ) ^ d ≤ 2 ^ (2 * (m - j₀)) := pow_le_pow_right₀ (by norm_num) hexp
        _ = 4 ^ (m - j₀) := by rw [pow_mul]; norm_num
    have hpos : (0:ℝ) < 2 ^ d := by positivity
    have h3 : hScale (dyScale j₀) (xs n) / 4 ^ (m - j₀) ≤ ε/4 := by
      calc hScale (dyScale j₀) (xs n) / 4 ^ (m - j₀) ≤ hScale (dyScale j₀) (xs n) / 2 ^ d :=
            div_le_div_of_nonneg_left (hScale_nonneg _ _) hpos h4m
        _ ≤ |B| * Real.logb 2 (a:ℝ) / 2 ^ d := div_le_div_of_nonneg_right (h2'.trans hE) hpos.le
        _ ≤ ε/4 := hdec
    linarith
  have hk1 := hdepth k (by omega) (by omega)
  have hk2 := hdepth (k+1) (by omega) (by omega)
  show hScale (dyScale k) (xs n) + hScale (dyScale (k+1)) (xs n) ≤ 1/9 + ε
  linarith

/-- **M2 from the k-step detail bound DB_k.** For a fixed `k ≥ 1`, suppose that for every `ε > 0`, eventually,
`hScale (dyScale (j + k)) ≤ hScale (dyScale j) / 4^k + (1/18)(1 - 4^{-k}) + ε` at every scale `j` with
`q1bSharpDepth/2 ≤ j` and `j + k + q1bSharpDepth ≤ log₂ |xs n|`. Then M2 holds. Single bands may exceed `1/24`, provided
the excess is compensated within `k` octaves. -/
theorem q1b_M2_of_detail_k (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1) = x i :: xs i) (hg : ∀ i, IsStep B2 (xs i) (x i)) (k : ℕ) (hk : 1 ≤ k)
    (hD : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ j, q1bSharpDepth (xs n).length / 2 ≤ j →
      j + k + q1bSharpDepth (xs n).length ≤ Nat.log 2 (xs n).length →
      hScale (dyScale (j + k)) (xs n) ≤ hScale (dyScale j) (xs n) / 4 ^ k + 1/18 * (1 - 1 / 4 ^ k) + ε) :
    Q1bM2 xs := by
  apply q1b_M2_of_pointwise_pairs
  intro ε hε
  set q : ℝ := 4 ^ k
  have hq : 1 < q := one_lt_pow₀ (by norm_num) (by omega)
  have hq0 : 0 < q := by linarith
  -- choose the per-step slack so that the accumulated slack is ε/8
  set η : ℝ := ε / 8 * (q - 1) / q
  have hη : 0 < η := by positivity
  obtain ⟨B, hB⟩ := q1b_sharp_quotient_bounded xs x hx hg
  have hl : ∀ t, (xs t).length = (xs 0).length + t := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [hx t, List.length_cons, ih]; ring
  have hlen : Tendsto (fun n => (xs n).length) atTop atTop := by
    have hfun : (fun n => (xs n).length) = fun n => (xs 0).length + n := funext hl
    rw [hfun]; exact tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩
  -- decay: anchors lie at most k scales below j₀ + k, so use 2^d ≤ 4^{m-j₀-k} with an extra margin
  have hdecay := (hlen.eventually (q1b_coarse_decay (|B| * 4 ^ k) (ε/4) (by linarith)))
  have hlen2 := hlen.eventually (eventually_ge_atTop 2)
  filter_upwards [hD η hη, hB, hdecay, hlen2] with n hDn hBn hdec h2 i hi _
  set a := (xs n).length
  set d := q1bSharpDepth a
  set j₀ := d / 2
  have hlogpos : 0 < Real.logb 2 (a:ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < a by omega))
  have hE : energy (xs n) ≤ |B| * Real.logb 2 (a:ℝ) := by
    have := (div_le_iff₀ hlogpos).1 hBn
    nlinarith [le_abs_self B]
  have hpairs : 2 * i + 2 * d + 2 ≤ Nat.log 2 a := by
    have : i < (Nat.log 2 a - 2 * d) / 2 := hi
    omega
  set c : ℝ := 1/18 * (1 - 1 / q) + η
  have hc0 : 0 ≤ c := by
    have : 0 ≤ 1 - 1 / q := by rw [sub_nonneg, div_le_one hq0]; linarith
    positivity
  have hcq : c * q / (q - 1) = 1/18 + ε/8 := by
    have hq1 : q - 1 ≠ 0 := by linarith
    simp only [c, η]; field_simp [hq1, hq0.ne']
  have hdepth : ∀ m, d ≤ m → m + d ≤ Nat.log 2 a →
      hScale (dyScale m) (xs n) ≤ ε/4 + (1/18 + ε/8) := by
    intro m hm hm2
    -- anchor r = j₀ + (m - j₀) % k, steps of size k
    set M := (m - j₀) / k
    set ρ := (m - j₀) % k
    set r := j₀ + ρ
    have hdm : M * k + ρ = m - j₀ := Nat.div_add_mod' (m - j₀) k
    have hρk : ρ < k := Nat.mod_lt _ (by omega)
    have hmr : m = r + M * k := by simp only [r]; omega
    let A : ℕ → ℝ := fun t => hScale (dyScale (r + t * k)) (xs n)
    have hA : ∀ t, t < M → A (t+1) ≤ A t / q + c := by
      intro t ht
      have hj1 : j₀ ≤ r + t * k := by simp only [r]; omega
      have htk : (t + 1) * k ≤ M * k := Nat.mul_le_mul_right k ht
      have hj2 : r + t * k + k + d ≤ Nat.log 2 a := by
        have e : (t + 1) * k = t * k + k := by ring
        omega
      have := hDn (r + t * k) hj1 hj2
      simp only [A]
      rw [show r + (t + 1) * k = r + t * k + k by ring]
      have hcdef : c = 1/18 * (1 - 1 / q) + η := rfl
      linarith
    -- apply the recursion bound on t ≤ M
    have hrec : ∀ t, t ≤ M → A t ≤ A 0 / q ^ t + c * q / (q - 1) := by
      intro t ht
      induction t with
      | zero => have : 0 ≤ c * q / (q - 1) := div_nonneg (mul_nonneg hc0 hq0.le) (by linarith)
                simp; linarith
      | succ t ih =>
        have ih' := ih (by omega)
        have hstep := hA t (by omega)
        have hqt : (0:ℝ) < q ^ t := by positivity
        have e1 : A 0 / q ^ (t+1) = A 0 / q ^ t / q := by rw [pow_succ]; field_simp
        have hq1 : q - 1 ≠ 0 := by linarith
        have e2 : c * q / (q - 1) = (c * q / (q - 1)) / q + c := by
          field_simp [hq1, hq0.ne']; ring
        calc A (t+1) ≤ A t / q + c := hstep
          _ ≤ (A 0 / q ^ t + c * q / (q - 1)) / q + c := by
              have := div_le_div_of_nonneg_right ih' hq0.le; linarith
          _ = A 0 / q ^ (t+1) + c * q / (q - 1) := by rw [e1]; nth_rewrite 2 [e2]; ring
    have hM := hrec M le_rfl
    have hAM : A M = hScale (dyScale m) (xs n) := by simp only [A]; rw [← hmr]
    rw [hAM, hcq] at hM
    -- the anchor term: A 0 ≤ energy, and q^M * 4^k ≥ 2^d
    have hA0 : A 0 ≤ energy (xs n) := by simp only [A]; simpa using hScale_le_energy (xs n) r
    have hexp : d ≤ 2 * (M * k + k) := by omega
    have hpow : (2:ℝ) ^ d ≤ q ^ M * 4 ^ k := by
      calc (2:ℝ) ^ d ≤ 2 ^ (2 * (M * k + k)) := pow_le_pow_right₀ (by norm_num) hexp
        _ = q ^ M * 4 ^ k := by
          simp only [q]; rw [← pow_mul, ← pow_add, pow_mul]; norm_num; ring_nf
    have hpos : (0:ℝ) < 2 ^ d := by positivity
    have hqM : (0:ℝ) < q ^ M := by positivity
    have h4k : (0:ℝ) < 4 ^ k := by positivity
    have hanchor : A 0 / q ^ M ≤ ε/4 := by
      have h1 : A 0 / q ^ M = A 0 * 4 ^ k / (q ^ M * 4 ^ k) := by field_simp
      rw [h1]
      calc A 0 * 4 ^ k / (q ^ M * 4 ^ k) ≤ A 0 * 4 ^ k / 2 ^ d := by
            apply div_le_div_of_nonneg_left _ hpos hpow
            exact mul_nonneg (le_trans (hScale_nonneg _ _) (le_refl _)) h4k.le
        _ ≤ |B| * 4 ^ k * Real.logb 2 (a:ℝ) / 2 ^ d := by
            apply div_le_div_of_nonneg_right _ hpos.le
            have := mul_le_mul_of_nonneg_right (hA0.trans hE) h4k.le
            linarith
        _ ≤ ε/4 := hdec
    linarith
  have hk1 := hdepth (d + 2*i) (by omega) (by omega)
  have hk2 := hdepth (d + 2*i + 1) (by omega) (by omega)
  show hScale (dyScale (d + 2*i)) (xs n) + hScale (dyScale (d + 2*i+1)) (xs n) ≤ 1/9 + ε
  linarith

/-- The folded phase at scale `j` is the fold of twice the folded phase at scale `j+1`. -/
lemma phase_fold_succ (n j : ℕ) :
    phase n j = min (2 * phase n (j+1)) (1 - 2 * phase n (j+1)) := by
  have hN : 0 < 2 ^ (j+1) := by positivity
  have hρ : n % 2 ^ (j+1+1) < 2 * 2 ^ (j+1) :=
    calc n % 2 ^ (j+1+1) < 2 ^ (j+1+1) := Nat.mod_lt _ (by positivity)
      _ = 2 * 2 ^ (j+1) := by ring
  have hmod : n % 2 ^ (j+1) = (n % 2 ^ (j+1+1)) % 2 ^ (j+1) :=
    (Nat.mod_mod_of_dvd n (pow_dvd_pow 2 (by omega))).symm
  have hNr : (0:ℝ) < 2 ^ (j+1) := by positivity
  have h2 : (2:ℝ) ^ (j+1+1) = 2 * 2 ^ (j+1) := by rw [pow_succ]; ring
  unfold phase
  rw [hmod]
  generalize hR : n % 2 ^ (j+1+1) = ρ at hρ ⊢
  rw [h2]
  set t : ℝ := (ρ : ℝ) / (2 * 2 ^ (j+1))
  rcases Nat.lt_or_ge ρ (2 ^ (j+1)) with h | h
  · rw [Nat.mod_eq_of_lt h]
    have hx : (ρ:ℝ) / 2 ^ (j+1) = 2 * t := by simp only [t]; field_simp
    have hlt : t ≤ 1/2 := by
      have : (ρ:ℝ) < 2 ^ (j+1) := by exact_mod_cast h
      simp only [t]; rw [div_le_iff₀ (by positivity)]; linarith
    rw [hx, min_eq_left (by linarith : t ≤ 1 - t)]
  · have hsub : ρ % 2 ^ (j+1) = ρ - 2 ^ (j+1) := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    have hx : ((ρ - 2 ^ (j+1) : ℕ) : ℝ) / 2 ^ (j+1) = 2 * t - 1 := by
      rw [Nat.cast_sub h]; push_cast; simp only [t]; field_simp
    have hge : 1/2 ≤ t := by
      have : (2:ℝ) ^ (j+1) ≤ ρ := by exact_mod_cast h
      simp only [t]; rw [le_div_iff₀ (by positivity)]; linarith
    rw [hx, min_eq_right (by linarith : 1 - t ≤ t)]
    rw [min_comm]; congr 1 <;> ring

/-- The phase inequality behind the binary plateau: `gS p - gS (fold (2p)) / 4 ≤ 1/24` (for every real `p`). -/
lemma gS_detail_le (p : ℝ) :
    gS p - gS (min (2 * p) (1 - 2 * p)) / 4 ≤ 1 / 24 := by
  unfold gS
  rcases le_total (2 * p) (1 - 2 * p) with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

/-- **DB holds on binary histories**: every detail energy of the greedy configuration from the empty list is
at most `1/24`, with equality on the plateau of phases `[1/4, 1/2]`. -/
theorem q1b_binary_detail_le {xs : List ℝ} (hx : GreedyFrom B2 [] xs) (j : ℕ) :
    q1bDetail xs j ≤ 1 / 24 := by
  unfold q1bDetail
  rw [q1b_hScale_binary_phase (j+1) hx, q1b_hScale_binary_phase j hx, phase_fold_succ xs.length j]
  exact gS_detail_le _

private lemma detail_reached (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (hg : ∀ i, IsStep B2 (xs i) (x i)) (n : ℕ) :
    GreedyFrom B2 (xs 0) (xs n) := by
  induction n with
  | zero => exact .base
  | succ n ih => rw [hx]; exact ih.step (hg n)

/-- **M2 from the detail bound on the uncovered scales beyond a fixed transition band.** For a fixed `R`, suppose that for every `ε > 0`, eventually, the detail
energies are at most `1/24 + ε` at every scale `j` of the uncovered strip past its first `R` scales: `depth + 2u + R ≤ j` and `j + depth ≤ log₂ |xs n|`,
where `u` is the covered pair count. Then M2 holds. Covered (matched) scales and the coarse end need no hypothesis: the
induction is anchored at scale `depth + 2u + R` with the uniform per-scale bound `q1b_sharp_dyScale_uniform`. -/
theorem q1b_M2_of_uncovered_detail_from (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1) = x i :: xs i) (hg : ∀ i, IsStep B2 (xs i) (x i)) (R : ℕ)
    (hD : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ j,
      q1bSharpDepth (xs n).length +
        2 * q1bSharpCoveredCount (xs n).length (q1bSharpMatchedLength (xs 0).length (xs n)) + R ≤ j →
      j + q1bSharpDepth (xs n).length ≤ Nat.log 2 (xs n).length → q1bDetail (xs n) j ≤ 1/24 + ε) :
    Q1bM2 xs := by
  intro ε hε
  set K : ℝ := 3/4 * (2 + ((xs 0).length : ℝ)) ^ 2
  have hK : 0 ≤ K := by positivity
  -- r with K / 4^r ≤ ε/8
  obtain ⟨r, hr⟩ : ∃ r : ℕ, K / 4 ^ r ≤ ε / 8 := by
    have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4))
    obtain ⟨r, hr⟩ := (ht.eventually_ge_atTop (8 * K / ε)).exists
    refine ⟨r, ?_⟩
    have h4 : (0:ℝ) < 4 ^ r := by positivity
    rw [div_le_iff₀ h4]
    have := (div_le_iff₀ hε).1 hr
    nlinarith
  have hl : ∀ t, (xs t).length = (xs 0).length + t := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [hx t, List.length_cons, ih]; ring
  have hlen : Tendsto (fun n => (xs n).length) atTop atTop := by
    have hfun : (fun n => (xs n).length) = fun n => (xs 0).length + n := funext hl
    rw [hfun]; exact tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩
  -- the fixed cost 2 K (r+R+1) is eventually below (ε/2) Nat.log 2 len
  have hlog : Tendsto (fun n => ((Nat.log 2 (xs n).length : ℕ) : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun a : ℕ => Nat.log 2 a) atTop atTop := by
      refine tendsto_atTop_atTop.2 fun b => ⟨2 ^ b, fun a ha => Nat.le_log_of_pow_le (by norm_num) ha⟩
    exact tendsto_natCast_atTop_atTop.comp (h1.comp hlen)
  have hfix := hlog.eventually_ge_atTop (2 * (2 * K + 1) * (r + R + 1) / ε)
  filter_upwards [hD (ε/16) (by linarith), hfix] with n hDn hfixn
  set a := (xs n).length
  set d := q1bSharpDepth a
  set u := q1bSharpCoveredCount a (q1bSharpMatchedLength (xs 0).length (xs n))
  set p := q1bSharpPairs a
  have hreach := detail_reached xs x hx hg n
  have hunif : ∀ j, hScale (dyScale j) (xs n) ≤ K := fun j => q1b_sharp_dyScale_uniform hreach j
  -- each uncovered pair is at most 1/9 + ε/2, or at most 2K for the first r + R pairs
  have hpair : ∀ i < p - u, q1bSharpPair (xs n) (d + 2*(u+i)) - 1/9 ≤
      (if r + R ≤ 2 * i then ε/2 else 2 * K) := by
    intro i hi
    have hpu : u + i < p := by omega
    have hpairs : 2 * (u + i) + 2 * d + 2 ≤ Nat.log 2 a := by
      have : u + i < (Nat.log 2 a - 2 * d) / 2 := hpu
      omega
    unfold q1bSharpPair
    split_ifs with hri
    · -- anchored induction from j₀ = d + 2u
      have hbound : ∀ m, d + 2*u + 2*i ≤ m → m + d ≤ Nat.log 2 a →
          hScale (dyScale m) (xs n) ≤ ε/8 + 4/3 * (1/24 + ε/16) := by
        intro m hm hm2
        have h1 := hScale_le_of_detail_from (xs n) (d + 2*u + R) (by linarith : (0:ℝ) ≤ 1/24 + ε/16)
          (m - (d + 2*u + R)) (fun i' hi1 hi2 => hDn i' hi1 (by omega))
        rw [show d + 2*u + R + (m - (d + 2*u + R)) = m by omega] at h1
        have h4 : (4:ℝ) ^ r ≤ 4 ^ (m - (d + 2*u + R)) := pow_le_pow_right₀ (by norm_num) (by omega)
        have h4p : (0:ℝ) < 4 ^ r := by positivity
        have h3 : hScale (dyScale (d + 2*u + R)) (xs n) / 4 ^ (m - (d + 2*u + R)) ≤ ε/8 :=
          calc hScale (dyScale (d + 2*u + R)) (xs n) / 4 ^ (m - (d + 2*u + R))
              ≤ hScale (dyScale (d + 2*u + R)) (xs n) / 4 ^ r :=
                div_le_div_of_nonneg_left (hScale_nonneg _ _) h4p h4
            _ ≤ K / 4 ^ r := div_le_div_of_nonneg_right (hunif _) h4p.le
            _ ≤ ε/8 := hr
        linarith
      have hk1 := hbound (d + 2*(u+i)) (by omega) (by omega)
      have hk2 := hbound (d + 2*(u+i) + 1) (by omega) (by omega)
      linarith
    · have := hunif (d + 2*(u+i)); have := hunif (d + 2*(u+i)+1); linarith
  -- sum: at most (r+R+1) pairs pay 2K, the others ε/2 each; there are at most log₂ a / 2 pairs
  change (∑ i ∈ Finset.range (p - u), (q1bSharpPair (xs n) (d + 2*(u+i)) - 1/9)) ≤ ε * (Nat.log 2 a : ℝ)
  have hsum : (∑ i ∈ Finset.range (p - u), (q1bSharpPair (xs n) (d + 2*(u+i)) - 1/9)) ≤
      ∑ i ∈ Finset.range (p - u), (if r + R ≤ 2 * i then ε/2 else 2 * K) :=
    Finset.sum_le_sum fun i hi => hpair i (Finset.mem_range.1 hi)
  have hsplit : (∑ i ∈ Finset.range (p - u), (if r + R ≤ 2 * i then ε/2 else 2 * K)) ≤
      (p - u : ℕ) * (ε/2) + (r + R + 1) * (2 * K) := by
    have hle : ∀ i ∈ Finset.range (p - u), (if r + R ≤ 2 * i then ε/2 else 2 * K) ≤
        ε/2 + (if i < r + R then 2 * K else 0) := by
      intro i _
      split_ifs <;> linarith
    calc _ ≤ ∑ i ∈ Finset.range (p - u), (ε/2 + (if i < r + R then 2 * K else 0)) := Finset.sum_le_sum hle
      _ = (p - u : ℕ) * (ε/2) + ∑ i ∈ Finset.range (p - u), (if i < r + R then 2 * K else 0) := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ (p - u : ℕ) * (ε/2) + (r + R + 1) * (2 * K) := by
          have : ∑ i ∈ Finset.range (p - u), (if i < r + R then 2 * K else 0) ≤
              ∑ i ∈ Finset.range (r + R), 2 * K := by
            rw [← Finset.sum_filter]
            calc ∑ i ∈ (Finset.range (p - u)).filter (fun i => i < r + R), 2 * K
                ≤ ∑ i ∈ Finset.range (r + R), 2 * K := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg
                  · intro i hi; simp at hi ⊢; exact hi.2
                  · intro _ _ _; linarith
              _ = _ := rfl
          simp at this; nlinarith
  have hpu : ((p - u : ℕ) : ℝ) ≤ (Nat.log 2 a : ℝ) := by
    have : p - u ≤ Nat.log 2 a := by
      have : p ≤ Nat.log 2 a := Nat.div_le_self _ _ |>.trans (Nat.sub_le _ _)
      omega
    exact_mod_cast this
  have hfix' : 2 * (2 * K + 1) * (r + R + 1) ≤ ε * (Nat.log 2 a : ℝ) := by
    have := (div_le_iff₀ hε).1 hfixn; linarith
  nlinarith

/-- **M2 from the detail bound on the uncovered scales only** (the case `R = 0`). -/
theorem q1b_M2_of_uncovered_detail (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1) = x i :: xs i) (hg : ∀ i, IsStep B2 (xs i) (x i))
    (hD : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ j,
      q1bSharpDepth (xs n).length +
        2 * q1bSharpCoveredCount (xs n).length (q1bSharpMatchedLength (xs 0).length (xs n)) ≤ j →
      j + q1bSharpDepth (xs n).length ≤ Nat.log 2 (xs n).length → q1bDetail (xs n) j ≤ 1/24 + ε) :
    Q1bM2 xs :=
  q1b_M2_of_uncovered_detail_from xs x hx hg 0 fun ε hε => (hD ε hε).mono fun _ h j hj => h j (by simpa using hj)

end GreedyDiscrepancy.Circle
