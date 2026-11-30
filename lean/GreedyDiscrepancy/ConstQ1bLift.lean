import GreedyDiscrepancy.ConstQ1bCoupling
import GreedyDiscrepancy.EnergyDecay
import Mathlib.Analysis.SpecificLimits.Normed

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Finset Filter
open scoped Topology

/-- An antipodal lift of a list, recorded by successive pairs modulo one. -/
inductive Q1bLift : List ℝ → List ℝ → Prop
  | nil : Q1bLift [] []
  | pair {xs ys : List ℝ} {a b : ℝ} (h : Q1bLift xs ys)
      (hab : Int.fract (b-a) = 1/2) : Q1bLift (b :: a :: xs) (2*a :: ys)

private lemma insert_energy (xs : List ℝ) (a : ℝ) :
    energy (a :: xs) = energy xs + 1/6 + 2*pot B2 xs a := by
  have hb (b : ℝ) : B2 (b-a) = B2 (a-b) := by
    rw [show b-a = -(a-b) by ring, B2_neg]
  have hzero : B2 0 = 1/6 := by norm_num [B2]
  unfold energy pot
  simp only [List.map_cons, List.sum_cons, sub_self, hzero, hb]
  rw [List.sum_map_add]
  ring

private lemma pair_kernel {a b : ℝ} (hab : Int.fract (b-a)=1/2) (t : ℝ) :
    B2 (t-b) + B2 (t-a) = B2 (2*t-2*a)/2 := by
  have h := Int.fract_add_floor (b-a)
  rw [hab] at h
  rw [show t-b = (t-a+1/2) + ((-⌊b-a⌋-1 : ℤ) : ℝ) by push_cast; linarith,
    B2_kernel.int_shift, show 2*t-2*a=2*(t-a) by ring, add_comm]
  exact B2_duplication (t-a)

private lemma pair_B2 {a b : ℝ} (hab : Int.fract (b-a)=1/2) : B2 (b-a) = -1/12 := by
  unfold B2
  rw [hab]
  norm_num

lemma Q1bLift.length_eq {xs ys : List ℝ} (h : Q1bLift xs ys) :
    xs.length = 2*ys.length := by
  induction h with
  | nil => rfl
  | pair _ _ ih => simp only [List.length_cons]; omega

lemma Q1bLift.pot_eq {xs ys : List ℝ} (h : Q1bLift xs ys) (t : ℝ) :
    pot B2 xs t = pot B2 ys (2*t)/2 := by
  induction h with
  | nil => simp [pot_nil]
  | pair _ hab ih =>
    simp only [pot_cons, ih]
    linarith only [pair_kernel hab t]

lemma Q1bLift.energy_eq {xs ys : List ℝ} (h : Q1bLift xs ys) : energy xs = energy ys := by
  induction h with
  | nil => rfl
  | @pair xs ys a b h hab ih =>
    have hp : pot B2 ys (2*b) = pot B2 ys (2*a) := by
      have hf := Int.fract_add_floor (b-a)
      rw [hab] at hf
      rw [show 2*b = 2*a + ((2*⌊b-a⌋+1 : ℤ) : ℝ) by push_cast; linarith,
        pot_int_shift B2_kernel]
    rw [insert_energy, insert_energy xs, pot_cons, insert_energy ys, h.pot_eq,
      h.pot_eq, hp, pair_B2 hab, ih]
    ring

lemma Q1bLift.step_iff {xs ys : List ℝ} (h : Q1bLift xs ys) (a : ℝ) :
    IsStep B2 xs a ↔ IsStep B2 ys (2*a) := by
  constructor
  · intro ha v
    have hs := ha (v/2)
    rw [h.pot_eq, h.pot_eq, show 2*(v/2)=v by ring] at hs
    linarith only [hs]
  · intro ha t
    rw [h.pot_eq, h.pot_eq]
    exact div_le_div_of_nonneg_right (ha (2*t)) (by norm_num)

lemma Q1bLift.next_pair {xs ys : List ℝ} (h : Q1bLift xs ys) {a b : ℝ}
    (ha : IsStep B2 xs a) (hb : IsStep B2 (a :: xs) b) :
    Q1bLift (b :: a :: xs) (2*a :: ys) := by
  have hsame : pot B2 xs (a+1/2) = pot B2 xs a := by
    rw [h.pot_eq, h.pot_eq, show 2*(a+1/2)=(2*a)+((1 : ℤ) : ℝ) by norm_num; ring,
      pot_int_shift B2_kernel]
  have he : Even xs.length := ⟨ys.length, by rw [h.length_eq]; omega⟩
  apply h.pair (halfTurn_lock_of_small_potential_gap ha hb he ?_)
  rw [hsame, sub_self]
  positivity

lemma Q1bLift.mid_energy {xs ys : List ℝ} (h : Q1bLift xs ys) (a : ℝ) :
    energy (a :: xs) = (energy ys + energy (2*a :: ys))/2 + 1/12 := by
  rw [insert_energy xs, insert_energy ys, h.energy_eq, h.pot_eq]
  ring

/-- Passage to the doubled quotient preserves the sup-distance of normalized
potentials for exactly lifted configurations. -/
theorem q1b_lift_scaled_distance_iff {xs ys zs ws : List ℝ}
    (h : Q1bLift xs ys) (g : Q1bLift zs ws) (δ : ℝ) :
    (∀ t : ℝ, |(xs.length:ℝ)*pot B2 xs t-(zs.length:ℝ)*pot B2 zs t| ≤ δ) ↔
    (∀ t : ℝ, |(ys.length:ℝ)*pot B2 ys t-(ws.length:ℝ)*pot B2 ws t| ≤ δ) := by
  have heq (t : ℝ) : (xs.length:ℝ)*pot B2 xs t-(zs.length:ℝ)*pot B2 zs t =
      (ys.length:ℝ)*pot B2 ys (2*t)-(ws.length:ℝ)*pot B2 ws (2*t) := by
    rw [h.length_eq,g.length_eq,h.pot_eq,g.pot_eq]
    push_cast
    ring
  constructor
  · intro hu t
    have ht := hu (t/2)
    rw [heq,show 2*(t/2)=t by ring] at ht
    exact ht
  · intro hu t
    rw [heq]
    exact hu (2*t)

/-- Every continuation from an antipodal lift projects to a greedy continuation
at half the number of insertions, for every manner of breaking ties. -/
theorem q1b_lift_continuation
    (xs : ℕ → List ℝ) (a b : ℕ → ℝ) (ys₀ : List ℝ)
    (hinit : Q1bLift (xs 0) ys₀)
    (hx : ∀ i, xs (i+1) = b i :: a i :: xs i)
    (ha : ∀ i, IsStep B2 (xs i) (a i))
    (hb : ∀ i, IsStep B2 (a i :: xs i) (b i)) :
    ∃ ys : ℕ → List ℝ, ys 0 = ys₀ ∧
      (∀ i, ys (i+1) = 2*a i :: ys i) ∧
      ∀ i, Q1bLift (xs i) (ys i) ∧ GreedyFrom B2 ys₀ (ys i) ∧
        energy (xs i) = energy (ys i) ∧
        energy (a i :: xs i) = (energy (ys i) + energy (ys (i+1)))/2 + 1/12 := by
  let ys : ℕ → List ℝ := Nat.rec ys₀ fun i prev => 2*a i :: prev
  have hy (i : ℕ) : ys (i+1) = 2*a i :: ys i := rfl
  have h (i : ℕ) : Q1bLift (xs i) (ys i) ∧ GreedyFrom B2 ys₀ (ys i) := by
    induction i with
    | zero => exact ⟨hinit, GreedyFrom.base⟩
    | succ i ih =>
      rw [hx, hy]
      exact ⟨ih.1.next_pair (ha i) (hb i), ih.2.step ((ih.1.step_iff _).1 (ha i))⟩
  exact ⟨ys, rfl, hy, fun i => ⟨(h i).1, (h i).2, (h i).1.energy_eq, (h i).1.mid_energy _⟩⟩

/-- The ordered antipodal lift of a single list. -/
noncomputable def q1bLiftList (ys : List ℝ) : List ℝ :=
  ys.flatMap fun y => [y/2+1/2, y/2]

lemma q1bLiftList_rel (ys : List ℝ) : Q1bLift (q1bLiftList ys) ys := by
  induction ys with
  | nil => exact .nil
  | cons a ys ih =>
    change Q1bLift ((a/2+1/2) :: (a/2) :: q1bLiftList ys) (a :: ys)
    have h := ih.pair (a := a/2) (b := a/2+1/2) (by
      rw [show a/2+1/2-a/2=1/2 by ring]
      exact Int.fract_eq_self.mpr (by norm_num))
    simpa only [show 2*(a/2)=a by ring] using h

/-- A prescribed quotient step lifts to a greedy pair. -/
theorem q1b_lift_step {xs ys : List ℝ} (h : Q1bLift xs ys) {y : ℝ}
    (hy : IsStep B2 ys y) :
    IsStep B2 xs (y/2) ∧ IsStep B2 ((y/2) :: xs) (y/2+1/2) := by
  have ha : IsStep B2 xs (y/2) := (h.step_iff _).2 (by
    rwa [show 2*(y/2)=y by ring])
  refine ⟨ha, fun t => ?_⟩
  have hsame : pot B2 xs (y/2+1/2) = pot B2 xs (y/2) := by
    rw [h.pot_eq, h.pot_eq, show 2*(y/2+1/2)=2*(y/2)+((1 : ℤ) : ℝ) by norm_num; ring,
      pot_int_shift B2_kernel]
  have hl : -1/12 ≤ B2 (t-y/2) := by
    unfold B2
    nlinarith only [sq_nonneg (Int.fract (t-y/2)-1/2)]
  rw [pot_cons, pot_cons, hsame, show y/2+1/2-y/2=1/2 by ring]
  rw [B2_eq_on (by norm_num) (by norm_num)]
  linarith only [hl, ha t]

/-- Mean over the right-closed window `(q,q+M]`. -/
noncomputable def q1bWindowAverage (f : ℕ → ℝ) (q M : ℕ) : ℝ :=
  (∑ i ∈ range M, f (q+i+1)) / M

private lemma window_sum_double (f g : ℕ → ℝ) (m q : ℕ) (hq : m ≤ q)
    (he : ∀ n ≥ m, g (2*n) = f n)
    (ho : ∀ n ≥ m, g (2*n+1) = (f n+f (n+1))/2+1/12) (M : ℕ) :
    (∑ i ∈ range (2*M), g (2*q+i+1)) =
      2*(∑ i ∈ range M, f (q+i+1)) + M/12 + (f q-f (q+M))/2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2*(M+1) = (2*M+1)+1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, show 2*q+(2*M)+1 = 2*(q+M)+1 by omega,
      show 2*q+(2*M+1)+1 = 2*(q+M+1) by omega, ho _ (by omega), he _ (by omega),
      ← Nat.add_assoc q M 1]
    push_cast
    ring

/-- Exact right-closed shell mean after one antipodal lift. -/
theorem q1b_window_average_double (f g : ℕ → ℝ) (m q M : ℕ) (hq : m ≤ q) (hM : 0 < M)
    (he : ∀ n ≥ m, g (2*n) = f n)
    (ho : ∀ n ≥ m, g (2*n+1) = (f n+f (n+1))/2+1/12) :
    q1bWindowAverage g (2*q) (2*M) =
      q1bWindowAverage f q M+1/24+(f q-f (q+M))/(4*M) := by
  unfold q1bWindowAverage
  rw [window_sum_double f g m q hq he ho M]
  push_cast
  have h : (M : ℝ) ≠ 0 := by positivity
  field_simp
  ring

noncomputable def q1bOctaveAverage (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  q1bWindowAverage f (2^k) (2^k)

lemma q1b_octave_average_double (f g : ℕ → ℝ) (m k : ℕ) (hk : m ≤ 2^k)
    (he : ∀ n ≥ m, g (2*n) = f n)
    (ho : ∀ n ≥ m, g (2*n+1) = (f n+f (n+1))/2+1/12) :
    q1bOctaveAverage g (k+1) = q1bOctaveAverage f k+1/24+
      (f (2^k)-f (2^(k+1)))/(4*(2:ℝ)^k) := by
  unfold q1bOctaveAverage
  rw [pow_succ' (2 : ℕ), q1b_window_average_double f g m _ _ hk (by positivity) he ho]
  push_cast
  rw [two_mul]

private lemma endpoint_term_tendsto (f : ℕ → ℝ) (A B : ℝ)
    (h : ∀ᶠ k : ℕ in atTop, |f (2^k)| ≤ A*k+B) :
    Tendsto (fun k : ℕ => (f (2^k)-f (2^(k+1)))/(4*(2:ℝ)^k)) atTop (𝓝 0) := by
  have hn : Tendsto (fun k : ℕ => (k : ℝ)/(2:ℝ)^k) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)
  have h₁ : Tendsto (fun k : ℕ => 1/(2:ℝ)^k) atTop (𝓝 0) := by
    simpa only [pow_zero] using tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ)<2)
  have hlim : Tendsto (fun k : ℕ => (A/2)*((k:ℝ)/(2:ℝ)^k) +
      ((A+2*B)/4)*(1/(2:ℝ)^k)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hn.const_mul (A/2)).add (h₁.const_mul ((A+2*B)/4))
  refine squeeze_zero_norm' ?_ hlim
  have h' := (tendsto_add_atTop_nat 1).eventually h
  filter_upwards [h, h'] with k hk hk'
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ)<4*(2:ℝ)^k)]
  calc
    _ ≤ (|f (2^k)| + |f (2^(k+1))|)/(4*(2:ℝ)^k) := by
      exact div_le_div_of_nonneg_right (abs_sub _ _) (by positivity)
    _ ≤ ((A*(k:ℝ)+B) + (A*((k:ℝ)+1)+B))/(4*(2:ℝ)^k) := by
      apply div_le_div_of_nonneg_right ?_ (by positivity)
      exact add_le_add hk (by simpa only [Nat.cast_add, Nat.cast_one] using hk')
    _ = _ := by ring

/-- If a greedy path and its antipodal lift have asymptotically equal absolute
octave means, the original consecutive octave increments approach `1/24`. -/
theorem q1b_equal_lift_means_force_increment (f g : ℕ → ℝ) (m : ℕ) (A B : ℝ)
    (he : ∀ n ≥ m, g (2*n) = f n)
    (ho : ∀ n ≥ m, g (2*n+1) = (f n+f (n+1))/2+1/12)
    (hbound : ∀ᶠ k : ℕ in atTop, |f (2^k)| ≤ A*k+B)
    (hag : Tendsto (fun k : ℕ => q1bOctaveAverage g (k+1) - q1bOctaveAverage f (k+1))
      atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => q1bOctaveAverage f (k+1) - q1bOctaveAverage f k) atTop (𝓝 (1/24)) := by
  have h := ((endpoint_term_tendsto f A B hbound).const_add (1/24)).sub hag
  simp only [add_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop m] with k hk
  have hm := hk.trans (Nat.lt_two_pow_self (n := k)).le
  have heq := q1b_octave_average_double f g m k hm he ho
  linarith only [heq]

/-- If the original octave increments converge, a lift changes the limiting
same-octave offset by the difference between `1/24` and that increment. -/
theorem q1b_lift_offset_of_increment (f g : ℕ → ℝ) (m : ℕ) (A B γ : ℝ)
    (he : ∀ n ≥ m, g (2*n) = f n)
    (ho : ∀ n ≥ m, g (2*n+1) = (f n+f (n+1))/2+1/12)
    (hbound : ∀ᶠ k : ℕ in atTop, |f (2^k)| ≤ A*k+B)
    (hinc : Tendsto (fun k : ℕ => q1bOctaveAverage f (k+1) - q1bOctaveAverage f k)
      atTop (𝓝 γ)) :
    Tendsto (fun k : ℕ => q1bOctaveAverage g (k+1)-q1bOctaveAverage f (k+1))
      atTop (𝓝 (1/24-γ)) := by
  have h := ((endpoint_term_tendsto f A B hbound).const_add (1/24)).sub hinc
  simp only [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop m] with k hk
  have hm := hk.trans (Nat.lt_two_pow_self (n := k)).le
  have heq := q1b_octave_average_double f g m k hm he ho
  linarith only [heq]

/-- The logarithmic bound gives the endpoint hypothesis in the mean comparison. -/
theorem q1b_lift_endpoints_log_bound (xs : ℕ → List ℝ) (init : List ℝ)
    (hg : ∀ n ≥ init.length, GreedyFrom B2 init (xs n))
    (hl : ∀ n ≥ init.length, (xs n).length = n) :
    ∀ᶠ k : ℕ in atTop,
      |energy (xs (2^k))| ≤ (1219/500 : ℝ)*k + energyDecayAdd init.length := by
  filter_upwards [eventually_ge_atTop init.length] with k hk
  have hm := hk.trans (Nat.lt_two_pow_self (n := k)).le
  have h := b2_energy_log_decay (hg _ hm)
  rw [hl _ hm] at h
  push_cast at h
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2), mul_one] at h
  have hnon : 0 ≤ energy (xs (2^k)) := by
    rw [b2_energy_eq]
    exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one
      (fun t _ => sq_nonneg (Kp (xs (2^k)) t)))
  simpa only [abs_of_nonneg hnon] using h

/-- One refinement of the even and odd energy values under an antipodal lift. -/
noncomputable def q1bRefinement (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n%2=0 then f (n/2) else (f (n/2)+f (n/2+1))/2+1/12

noncomputable def q1bRepeatedLift (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => f
  | d+1 => q1bRefinement (q1bRepeatedLift f d)

private lemma refinement_even (f : ℕ → ℝ) (n : ℕ) : q1bRefinement f (2*n) = f n := by
  rw [q1bRefinement, if_pos (by omega), show 2*n/2=n by omega]

private lemma refinement_odd (f : ℕ → ℝ) (n : ℕ) :
    q1bRefinement f (2*n+1) = (f n+f (n+1))/2+1/12 := by
  rw [q1bRefinement, if_neg (by omega), show (2*n+1)/2=n by omega]

/-- Inside a refined interval the two endpoint energies are linearly
interpolated and the remaining correction is the binary energy. -/
theorem q1b_lift_energy_interpolate (f : ℕ → ℝ) (n d i : ℕ) (hi : i ≤ 2^d) :
    q1bRepeatedLift f d (2^d*n+i) = e i +
      (1-(i:ℝ)/(2:ℝ)^d)*f n+((i:ℝ)/(2:ℝ)^d)*(f (n+1)-1/6) := by
  induction d generalizing i with
  | zero => interval_cases i <;> simp [q1bRepeatedLift]
  | succ d ih =>
    rw [q1bRepeatedLift, pow_succ' (2 : ℕ)]
    have hbound : i ≤ 2*2^d := by simpa only [pow_succ' (2 : ℕ)] using hi
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · let r := i/2
      have hr : i=2*r := by dsimp [r]; omega
      have hrange : r ≤ 2^d := by omega
      rw [hr,show 2*2^d*n+2*r=2*(2^d*n+r) by ring,refinement_even,ih r hrange,e_even]
      push_cast
      rw [pow_succ']
      field_simp
    · let r := i/2
      have hr : i=2*r+1 := by dsimp [r]; omega
      have hrange : r+1 ≤ 2^d := by omega
      rw [hr,show 2*2^d*n+(2*r+1)=2*(2^d*n+r)+1 by ring,refinement_odd,e_odd,
        ih r (by omega),Nat.add_assoc,ih (r+1) hrange]
      push_cast
      rw [pow_succ']
      field_simp
      ring

/-- Refined peaks grow by at most `d/18` above the larger endpoint energy,
up to the uniform finite error in the one-seed theorem. -/
theorem q1b_lift_interval_upper (f : ℕ → ℝ) (n d i : ℕ) (hi : i ≤ 2^d) :
    q1bRepeatedLift f d (2^d*n+i) ≤ max (f n) (f (n+1)) + (d:ℝ)/18 + 2/9 := by
  rw [q1b_lift_energy_interpolate f n d i hi]
  have hui : (i:ℝ)/(2:ℝ)^d ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0<(2:ℝ)^d),one_mul]
    exact_mod_cast hi
  have hun : 0 ≤ (i:ℝ)/(2:ℝ)^d := by positivity
  have hmax := add_le_add (mul_le_mul_of_nonneg_left (le_max_left (f n) (f (n+1)))
    (sub_nonneg.mpr hui)) (mul_le_mul_of_nonneg_left
      (show f (n+1)-1/6 ≤ max (f n) (f (n+1)) by linarith only [le_max_right (f n) (f (n+1))]) hun)
  have heb : e i ≤ (d:ℝ)/18+2/9 := by
    by_cases hii : i=0
    · subst i; rw [e_zero]; positivity
    · have he := e_upper i (by omega)
      have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
        (show 0<(i:ℝ) by exact_mod_cast (Nat.pos_of_ne_zero hii)) (show (i:ℝ)≤(2:ℝ)^d by exact_mod_cast hi)
      rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] at hl
      linarith
  linarith only [hmax,heb]

/-- The refined interval has a peak at least `d/18` above its right endpoint,
up to a uniform error, whenever the original upward step is at most `1/6`. -/
theorem q1b_lift_interval_lower (f : ℕ → ℝ) (n d : ℕ) (hd : 2 ≤ d)
    (hstep : f (n+1) ≤ f n+1/6) :
    ∃ i : ℕ, 0 < i ∧ i ≤ 2^d ∧
      f (n+1)+(d:ℝ)/18-2/9 ≤ q1bRepeatedLift f d (2^d*n+i) := by
  let i := 2^d/3
  have hipow : 4 ≤ (2:ℕ)^d := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hd
  have hi : i ≤ 2^d := Nat.div_le_self _ _
  have hip : 0 < i := by dsimp [i]; omega
  refine ⟨i,hip,hi,?_⟩
  rw [q1b_lift_energy_interpolate f n d i hi]
  have hui : (i:ℝ)/(2:ℝ)^d ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0<(2:ℝ)^d),one_mul]
    exact_mod_cast hi
  have hl := mul_le_mul_of_nonneg_left (show f (n+1)-1/6 ≤ f n by linarith) (sub_nonneg.mpr hui)
  have he := e_lower d hd
  change (d:ℝ)/18-1/18≤e i at he
  linarith only [hl,he]

/-- Every exact greedy energy step increases by at most the kernel diagonal. -/
theorem q1b_greedy_increment_upper {xs : List ℝ} {a : ℝ} (ha : IsStep B2 xs a) :
    energy (a::xs) ≤ energy xs+1/6 := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (intervalIntegrable_const (c := pot B2 xs a)) ((pot_continuous B2_continuous xs).intervalIntegrable _ _)
    (fun t _ => ha t)
  rw [integral_pot B2_kernel B2_continuous B2_integral,intervalIntegral.integral_const] at h
  have hp : pot B2 xs a ≤ 0 := by simpa using h
  rw [insert_energy]
  linarith only [hp]

theorem q1b_greedy_decrement_bound {init xs : List ℝ} (hxs : GreedyFrom B2 init xs) (a : ℝ) :
    energy xs ≤ energy (a::xs) + 11/6 + init.length := by
  rw [insert_energy]
  linarith only [(abs_le.mp (b2_pot_bounded hxs a)).1]

/-- The maximum energy over the right-closed window `(q,q+M]`. -/
noncomputable def q1bWindowPeak (f : ℕ → ℝ) (q M : ℕ) (h : 0 < M) : ℝ :=
  (range M).sup' ⟨0,mem_range.mpr h⟩ (fun j => f (q+j+1))

/-- An exact `d`-fold lift adds a peak of at least `d/18-2/9` to every
right-closed window when the quotient obeys the greedy upward-step bound. -/
theorem q1b_lift_window_peak_lower (f : ℕ → ℝ) (q M d : ℕ) (hM : 0 < M) (hd : 2 ≤ d)
    (hstep : ∀ n, q ≤ n → n < q+M → f (n+1) ≤ f n+1/6) :
    q1bWindowPeak f q M hM + (d:ℝ)/18-2/9 ≤
      q1bWindowPeak (q1bRepeatedLift f d) (2^d*q) (2^d*M) (by positivity) := by
  have hpos : 0 < (2:ℕ)^d := by positivity
  have hne : (range M).Nonempty := ⟨0,mem_range.mpr hM⟩
  have hex := (Finset.le_sup'_iff (H := hne) (f := fun j => f (q+j+1))).mp
    (show q1bWindowPeak f q M hM ≤ q1bWindowPeak f q M hM from le_rfl)
  obtain ⟨j,hj,hmax⟩ := hex
  have hj' := mem_range.mp hj
  obtain ⟨i,hi₀,hi₁,hi⟩ := q1b_lift_interval_lower f (q+j) d hd (hstep _ (by omega) (by omega))
  have hM' : 2^d*j + (i-1) < 2^d*M := by
    have hm := Nat.mul_le_mul_left ((2:ℕ)^d) (show j+1 ≤ M by omega)
    rw [Nat.mul_add,Nat.mul_one] at hm
    omega
  have hright := Finset.le_sup' (s := range (2^d*M))
    (fun t => q1bRepeatedLift f d (2^d*q+t+1)) (mem_range.mpr hM')
  have hindex : (2:ℕ)^d*q+(2^d*j+(i-1))+1 = 2^d*(q+j)+i := by
    rw [Nat.mul_add]
    omega
  rw [hindex] at hright
  exact (by linarith only [hmax,hi] : q1bWindowPeak f q M hM + (d:ℝ)/18-2/9 ≤
    q1bRepeatedLift f d (2^d*(q+j)+i)).trans hright

/-- All refined peaks have the binary growth rate above the two endpoint
energies. For a right-closed window the left boundary is included in the upper bound. -/
theorem q1b_lift_window_peak_upper (f : ℕ → ℝ) (q M d : ℕ) (hM : 0 < M) :
    q1bWindowPeak (q1bRepeatedLift f d) (2^d*q) (2^d*M) (by positivity) ≤
      max (f q) (q1bWindowPeak f q M hM) + (d:ℝ)/18+2/9 := by
  unfold q1bWindowPeak at ⊢
  apply Finset.sup'_le
  intro j hj
  let H : ℕ := 2^d
  have hH : 0 < H := by dsimp [H]; positivity
  have hj' : j < H*M := mem_range.mp hj
  let k := j/H
  let l := j%H+1
  have hk : k<M := (Nat.div_lt_iff_lt_mul hH).2 (by rwa [Nat.mul_comm])
  have hl : l≤H := Nat.mod_lt _ hH
  have hidx : H*q+j+1=H*(q+k)+l := by
    have he := Nat.mod_add_div j H
    dsimp [k,l]
    rw [Nat.mul_add]
    omega
  have hright : f (q+k+1) ≤ q1bWindowPeak f q M hM :=
    Finset.le_sup' (fun t => f (q+t+1)) (mem_range.mpr hk)
  have hleft : f (q+k) ≤ max (f q) (q1bWindowPeak f q M hM) := by
    by_cases hk0 : k=0
    · rw [hk0,add_zero]; exact le_max_left _ _
    · have hpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hsm : f (q+(k-1)+1) ≤ q1bWindowPeak f q M hM :=
        Finset.le_sup' (fun t => f (q+t+1)) (mem_range.mpr ((Nat.sub_le k 1).trans_lt hk))
      rw [Nat.add_assoc,Nat.sub_add_cancel hpos] at hsm
      exact hsm.trans (le_max_right _ _)
  change q1bRepeatedLift f d (H*q+j+1) ≤ _
  rw [hidx]
  have h := q1b_lift_interval_upper f (q+k) d l hl
  have hmax := max_le hleft (hright.trans (le_max_right (f q) (q1bWindowPeak f q M hM)))
  have haux : max (f (q+k)) (f (q+k+1)) + (d:ℝ)/18+2/9 ≤
      max (f q) (q1bWindowPeak f q M hM) + (d:ℝ)/18+2/9 := by
    linarith only [hmax]
  exact h.trans haux

#print axioms q1b_lift_continuation
#print axioms q1b_lift_step
#print axioms q1b_lift_scaled_distance_iff
#print axioms q1b_window_average_double
#print axioms q1b_equal_lift_means_force_increment
#print axioms q1b_lift_offset_of_increment
#print axioms q1b_lift_endpoints_log_bound
#print axioms q1b_lift_energy_interpolate
#print axioms q1b_lift_interval_upper
#print axioms q1b_lift_interval_lower
#print axioms q1b_lift_window_peak_lower
#print axioms q1b_lift_window_peak_upper

end GreedyDiscrepancy.Circle
