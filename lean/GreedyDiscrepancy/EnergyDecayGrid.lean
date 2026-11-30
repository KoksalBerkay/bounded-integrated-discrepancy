import GreedyDiscrepancy.CircleExtras
import GreedyDiscrepancy.OneSeed
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Coprime.Lemmas

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

/-- At a greedy insertion, the right slope of the potential vanishes. -/
theorem Kp_eq_zero_of_isStep {xs : List ℝ} {x : ℝ} (hx : IsStep B2 xs x) :
    Kp xs x = 0 := by
  have hne (y : ℝ) (hy : y ∈ xs) : Int.fract (x - y) ≠ 0 := by
    have h : (0 : ℝ) < xs.length := by exact_mod_cast List.length_pos_of_mem hy
    exact ne_of_gt ((by positivity : 0 < (1 : ℝ) / (2 * xs.length)).trans_le (b2_separation hx hy).1)
  have he : Km xs x = Kp xs x := by
    unfold Km Kp
    congr 1
    apply List.map_congr_left
    intro y hy
    rw [show y - x = -(x - y) by ring, Int.fract_neg (hne y hy)]
    ring
  have hs := slopes_at_max hx
  rw [he] at hs
  exact le_antisymm hs.1 hs.2

private lemma Kp_eq_floors (xs : List ℝ) (x : ℝ) :
    Kp xs x = xs.sum - (xs.length : ℝ) * x + (xs.length : ℝ) / 2 +
      (((xs.map fun y => ⌊x - y⌋).sum : ℤ) : ℝ) := by
  induction xs with
  | nil => simp [Kp]
  | cons y ys ih =>
    simp only [Kp, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, Int.cast_add]
    rw [Int.fract]
    ring

/-- A greedy point is a vertex of a quadratic branch of the potential. -/
theorem b2_isStep_modular {xs : List ℝ} {x : ℝ} (hx : IsStep B2 xs x) :
    ∃ j : ℤ, (xs.length : ℝ) * x = xs.sum - (xs.length : ℝ) / 2 + j := by
  have hs := Kp_eq_zero_of_isStep hx
  rw [Kp_eq_floors] at hs
  refine ⟨(xs.map fun y => ⌊x - y⌋).sum + (xs.length : ℤ), ?_⟩
  push_cast only [Int.cast_add, Int.cast_natCast]
  linarith only [hs]

/-- Two consecutive greedy insertions satisfy the modular stationarity identity. -/
theorem b2_consecutive_stationarity {xs : List ℝ} {x y : ℝ}
    (hx : IsStep B2 xs x) (hy : IsStep B2 (x :: xs) y) :
    Int.fract (((xs.length : ℝ) + 1) * (y - x)) = 1 / 2 := by
  have h₁ := Kp_eq_zero_of_isStep hx
  have h₂ := Kp_eq_zero_of_isStep hy
  rw [Kp_eq_floors] at h₁ h₂
  simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one] at h₂
  let z : ℤ := ((x :: xs).map fun u => ⌊y - u⌋).sum - (xs.map fun u => ⌊x - u⌋).sum
  have he : ((xs.length : ℝ) + 1) * (y - x) = 1 / 2 + (z : ℝ) := by
    dsimp [z]
    simp only [Int.cast_sub, List.map_cons, List.sum_cons, Int.cast_add] at h₂ ⊢
    nlinarith only [h₁, h₂]
  rw [he, Int.fract_add_intCast, Int.fract_eq_self.mpr (by norm_num : (1 / 2 : ℝ) ∈ Set.Ico 0 1)]

/-- An odd multiplier cannot turn a dyadic circle distance into a half turn unless
that distance was already a half turn. -/
theorem fract_eq_half_of_odd_mul_of_dyadic {J k : ℕ} (hJ : 0 < J) (hk : Odd k) {d : ℝ}
    (hd : Int.fract ((2 : ℝ) ^ J * d) = 0)
    (hkd : Int.fract ((k : ℝ) * d) = 1 / 2) : Int.fract d = 1 / 2 := by
  let e := d - 1 / 2
  obtain ⟨m, hm⟩ := hk
  obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp hd
  have hde : ∃ a : ℤ, (2 : ℝ) ^ J * e = a := by
    refine ⟨z - (2 : ℤ) ^ (J - 1), ?_⟩
    simp only [e, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, mul_sub, hz]
    have he : (2 : ℝ) ^ J * (1 / 2) = 2 ^ (J - 1) := by
      conv_lhs => rw [show J = (J - 1) + 1 by omega, pow_succ]
      ring
    rw [he]
  have hke : ∃ a : ℤ, (k : ℝ) * e = a := by
    have hfloor := Int.fract_add_floor ((k : ℝ) * d)
    rw [hkd] at hfloor
    refine ⟨⌊(k : ℝ) * d⌋ - (m : ℤ), ?_⟩
    have hc : (k : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
    dsimp [e]
    push_cast
    rw [mul_sub, show (k : ℝ) * (1 / 2) = m + 1 / 2 by rw [hc]; ring]
    linarith only [hfloor]
  have hc : IsCoprime (k : ℤ) ((2 : ℤ) ^ J) := by
    exact (Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_right.mpr ⟨m, hm⟩)).pow_right
  obtain ⟨u, v, huv⟩ := hc
  obtain ⟨a, ha⟩ := hde
  obtain ⟨b, hb⟩ := hke
  have hcast := congrArg (fun i : ℤ => (i : ℝ)) huv
  push_cast at hcast
  have he : e = ((u * b + v * a : ℤ) : ℝ) := by
    push_cast
    calc
      e = ((u : ℝ) * k + (v : ℝ) * 2 ^ J) * e := by rw [hcast, one_mul]
      _ = _ := by rw [add_mul, mul_assoc, mul_assoc, ha, hb]
  rw [show d = 1 / 2 + ((u * b + v * a : ℤ) : ℝ) by dsimp [e] at he; linarith only [he],
    Int.fract_add_intCast, Int.fract_eq_self.mpr (by norm_num : (1 / 2 : ℝ) ∈ Set.Ico 0 1)]

/-- Full translates of the mesh of spacing `2⁻ᴶ`, with membership taken modulo one. -/
def FullDyadicGrid (J : ℕ) (xs : List ℝ) : Prop :=
  xs.length = 2 ^ J ∧ ∃ a : ℝ, ∀ t : ℝ,
    (∃ x ∈ xs, Int.fract (t - x) = 0) ↔ Int.fract ((2 : ℝ) ^ J * (t - a)) = 0

private def HalfTurnClosed (xs : List ℝ) : Prop :=
  ∀ x ∈ xs, ∃ y ∈ xs, Int.fract (y - x) = 1 / 2

private lemma fract_half : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
  Int.fract_eq_self.mpr (by norm_num)

private lemma antipode_symm {x y : ℝ} (hxy : Int.fract (y - x) = 1 / 2) :
    Int.fract (x - y) = 1 / 2 := by
  rw [show x - y = -(y - x) by ring, Int.fract_neg (by rw [hxy]; norm_num), hxy]
  norm_num

private lemma fract_diff_eq_zero_of_eq_half {a b : ℝ}
    (ha : Int.fract a = 1 / 2) (hb : Int.fract b = 1 / 2) : Int.fract (a - b) = 0 := by
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp (ha.trans hb.symm)
  rw [hz, Int.fract_intCast]

private lemma two_pow_mul_half_isInt (J : ℕ) (hJ : 0 < J) :
    (2 : ℝ) ^ J * (1 / 2) = (((2 : ℤ) ^ (J - 1) : ℤ) : ℝ) := by
  push_cast
  conv_lhs => rw [show J = (J - 1) + 1 by omega, pow_succ]
  ring

private lemma FullDyadicGrid.halfTurnClosed {J : ℕ} (hJ : 0 < J) {xs : List ℝ}
    (h : FullDyadicGrid J xs) : HalfTurnClosed xs := by
  obtain ⟨_, a, ha⟩ := h
  intro x hx
  have hxg := (ha x).mp ⟨x, hx, by simp⟩
  obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.mp hxg
  have he : Int.fract ((2 : ℝ) ^ J * (x + 1 / 2 - a)) = 0 := by
    rw [show (2 : ℝ) ^ J * (x + 1 / 2 - a) = 2 ^ J * (x - a) + 2 ^ J * (1 / 2) by ring,
      ← hk, two_pow_mul_half_isInt J hJ, ← Int.cast_add, Int.fract_intCast]
  obtain ⟨y, hy, hxy⟩ := (ha _).mpr he
  obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp hxy
  refine ⟨y, hy, ?_⟩
  rw [show y - x = 1 / 2 + ((-z : ℤ) : ℝ) by push_cast; linarith,
    Int.fract_add_intCast, fract_half]

private lemma HalfTurnClosed.remove_pair {xs : List ℝ} {x y : ℝ}
    (h : HalfTurnClosed (y :: x :: xs)) (hxy : Int.fract (y - x) = 1 / 2)
    (hx : IsStep B2 xs x) (hy : IsStep B2 (x :: xs) y) : HalfTurnClosed xs := by
  intro t ht
  obtain ⟨z, hz, hzt⟩ := h t (by simp [ht])
  rcases List.mem_cons.mp hz with hzy | hz
  · subst z
    have he : Int.fract (x - t) = 0 := by
      have hh := fract_diff_eq_zero_of_eq_half hzt hxy
      rwa [show y - t - (y - x) = x - t by ring] at hh
    have hn : 0 < (xs.length : ℝ) := by exact_mod_cast List.length_pos_of_mem ht
    have := (b2_separation hx ht).1
    rw [he] at this
    exact False.elim ((not_le_of_gt (by positivity : (0 : ℝ) < 1 / (2 * xs.length))) this)
  rcases List.mem_cons.mp hz with hzx | hz
  · subst z
    have he : Int.fract (y - t) = 0 := by
      have hh := fract_diff_eq_zero_of_eq_half hzt (antipode_symm hxy)
      rwa [show x - t - (x - y) = y - t by ring] at hh
    have := (b2_separation hy (List.mem_cons_of_mem _ ht)).1
    rw [he] at this
    exact False.elim ((not_le_of_gt (by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; positivity :
      (0 : ℝ) < 1 / (2 * (x :: xs).length))) this)
  · exact ⟨z, hz, hzt⟩

private lemma two_seed_of_halfTurnClosed {J : ℕ} (hJ : 0 < J) {a b : ℝ} {xs : List ℝ}
    (hxs : GreedyFrom B2 [b, a] xs) (hev : Even xs.length)
    (hhalf : HalfTurnClosed xs)
    (hdy : ∀ x ∈ xs, ∀ y ∈ xs, Int.fract ((2 : ℝ) ^ J * (x - y)) = 0) :
    Int.fract (b - a) = 1 / 2 := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases hxs with
    | base =>
      obtain ⟨y, hy, hya⟩ := hhalf a (by simp)
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hya
      · have hy' : y = a := by simpa using hy
        subst y
        simp at hya
    | @step ys y hys hy =>
      cases hys with
      | base =>
        obtain ⟨k, hk⟩ := hev
        simp only [List.length_cons, List.length_nil] at hk
        omega
      | @step zs x hzs hx =>
        have hodd : Odd (zs.length + 1) := by
          obtain ⟨k, hk⟩ := hev
          simp only [List.length_cons] at hk
          exact ⟨k - 1, by omega⟩
        have hxy : Int.fract (y - x) = 1 / 2 := fract_eq_half_of_odd_mul_of_dyadic
          hJ hodd (hdy y (by simp) x (by simp)) (by simpa using b2_consecutive_stationarity hx hy)
        have heven : Even zs.length := by
          obtain ⟨k, hk⟩ := hev
          simp only [List.length_cons] at hk
          exact ⟨k - 1, by omega⟩
        exact ih zs.length (by simp only [List.length_cons] at hn; omega) hzs heven
          (hhalf.remove_pair hxy hx hy) (fun u hu v hv => hdy u (by simp [hu]) v (by simp [hv])) rfl

/-- A two-point seed that reaches a full dyadic grid must be antipodal. -/
theorem b2_two_seed_antipodal_of_fullDyadicGrid {a b : ℝ} {xs : List ℝ} {J : ℕ}
    (hxs : GreedyFrom B2 [b, a] xs) (hgrid : FullDyadicGrid J xs) :
    Int.fract (b - a) = 1 / 2 := by
  have hlen : 2 ≤ xs.length := by
    clear hgrid
    induction hxs with
    | base => simp
    | step _ _ ih => simp only [List.length_cons]; omega
  have hJ : 0 < J := by
    by_contra! hn
    have he : J = 0 := by omega
    rw [hgrid.1, he, pow_zero] at hlen
    omega
  refine two_seed_of_halfTurnClosed hJ hxs ?_ (hgrid.halfTurnClosed hJ) ?_
  · rw [hgrid.1, show J = (J - 1) + 1 by omega, pow_succ]
    exact ⟨2 ^ (J - 1), by omega⟩
  · obtain ⟨_, t, ht⟩ := hgrid
    intro x hx y hy
    obtain ⟨u, hu⟩ := Int.fract_eq_zero_iff.mp ((ht x).mp ⟨x, hx, by simp⟩)
    obtain ⟨v, hv⟩ := Int.fract_eq_zero_iff.mp ((ht y).mp ⟨y, hy, by simp⟩)
    rw [show (2 : ℝ) ^ J * (x - y) = ((u - v : ℤ) : ℝ) by
      push_cast
      rw [hu, hv]
      ring, Int.fract_intCast]

private inductive DyadicPairs : List ℝ → List ℝ → Prop
  | nil : DyadicPairs [] []
  | cons {xs ys : List ℝ} {a b : ℝ} (hp : DyadicPairs xs ys)
      (hab : Int.fract (b - a) = 1 / 2) : DyadicPairs (b :: a :: xs) (2 * a :: ys)

private lemma DyadicPairs.length_eq {xs ys : List ℝ} (h : DyadicPairs xs ys) :
    xs.length = 2 * ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons]; omega

private lemma antipode_lift {a b : ℝ} (hab : Int.fract (b - a) = 1 / 2) :
    ∃ z : ℤ, b = a + 1 / 2 + z := by
  have hf := Int.fract_add_floor (b - a)
  rw [hab] at hf
  exact ⟨⌊b - a⌋, by linarith⟩

private lemma DyadicPairs.potential {xs ys : List ℝ} (h : DyadicPairs xs ys) (t : ℝ) :
    pot B2 xs t = pot B2 ys (2 * t) / 2 := by
  induction h with
  | nil => simp [pot_nil]
  | @cons xs ys a b hp hab ih =>
    obtain ⟨z, hz⟩ := antipode_lift hab
    have hb : B2 (t - b) = B2 (t - a + 1 / 2) := by
      rw [show t - b = (t - a + 1 / 2) + ((-z - 1 : ℤ) : ℝ) by push_cast; linarith,
        B2_kernel.int_shift]
    simp only [pot_cons, hb, ih]
    rw [show 2 * t - 2 * a = 2 * (t - a) by ring]
    linarith only [B2_duplication (t - a)]

private lemma DyadicPairs.step {xs ys : List ℝ} {x : ℝ} (h : DyadicPairs xs ys)
    (hx : IsStep B2 xs x) : IsStep B2 ys (2 * x) := by
  intro t
  have hh := hx (t / 2)
  rw [h.potential, h.potential, show 2 * (t / 2) = t by ring] at hh
  linarith

private lemma B2_min_eq (t : ℝ) : B2 t = (Int.fract t - 1 / 2) ^ 2 - 1 / 12 := by
  unfold B2
  ring

private lemma DyadicPairs.next_antipode {xs ys : List ℝ} {a b : ℝ} (h : DyadicPairs xs ys)
    (ha : IsStep B2 xs a) (hb : IsStep B2 (a :: xs) b) :
    Int.fract (b - a) = 1 / 2 := by
  have hhalf : pot B2 xs (a + 1 / 2) = pot B2 xs a := by
    rw [h.potential, h.potential, show 2 * (a + 1 / 2) = 2 * a + ((1 : ℤ) : ℝ) by norm_num; ring,
      pot_int_shift B2_kernel]
  have hb' := hb (a + 1 / 2)
  rw [pot_cons, pot_cons, hhalf, show a + 1 / 2 - a = 1 / 2 by ring,
    B2_min_eq (b - a), B2_min_eq (1 / 2), fract_half] at hb'
  have he : (Int.fract (b - a) - 1 / 2) ^ 2 ≤ 0 := by linarith only [hb', ha b]
  nlinarith only [he]

private lemma greedyFrom_nil_pairs {xs : List ℝ} (h : GreedyFrom B2 [] xs) :
    (∃ ys, GreedyFrom B2 [] ys ∧ DyadicPairs xs ys) ∨
    (∃ a zs ys, xs = a :: zs ∧ GreedyFrom B2 [] ys ∧ DyadicPairs zs ys ∧
      IsStep B2 zs a) := by
  induction h with
  | base => exact Or.inl ⟨[], .base, .nil⟩
  | @step xs b _ hb ih =>
    rcases ih with ⟨ys, hy, hp⟩ | ⟨a, zs, ys, rfl, hy, hp, ha⟩
    · exact Or.inr ⟨b, xs, ys, rfl, hy, hp, hb⟩
    · exact Or.inl ⟨_, hy.step (hp.step ha), hp.cons (hp.next_antipode ha hb)⟩

private lemma pair_cover {a b t : ℝ} (hab : Int.fract (b - a) = 1 / 2) :
    (Int.fract (t - b) = 0 ∨ Int.fract (t - a) = 0) ↔ Int.fract (2 * t - 2 * a) = 0 := by
  obtain ⟨z, hz⟩ := antipode_lift hab
  constructor
  · intro h
    rcases h with h | h
    · obtain ⟨w, hw⟩ := Int.fract_eq_zero_iff.mp h
      refine Int.fract_eq_zero_iff.mpr ⟨2 * w + 2 * z + 1, ?_⟩
      push_cast
      linarith
    · obtain ⟨w, hw⟩ := Int.fract_eq_zero_iff.mp h
      refine Int.fract_eq_zero_iff.mpr ⟨2 * w, ?_⟩
      push_cast
      linarith
  · intro h
    obtain ⟨w, hw⟩ := Int.fract_eq_zero_iff.mp h
    rcases Int.emod_two_eq_zero_or_one w with he | ho
    · right
      refine Int.fract_eq_zero_iff.mpr ⟨w / 2, ?_⟩
      have h : (w : ℝ) = 2 * ((w / 2 : ℤ) : ℝ) := by exact_mod_cast (show w = 2 * (w / 2) by omega)
      linarith
    · left
      refine Int.fract_eq_zero_iff.mpr ⟨w / 2 - z, ?_⟩
      have h : (w : ℝ) = 2 * ((w / 2 : ℤ) : ℝ) + 1 := by
        exact_mod_cast (show w = 2 * (w / 2) + 1 by omega)
      push_cast
      linarith

private lemma DyadicPairs.cover {xs ys : List ℝ} (h : DyadicPairs xs ys) (t : ℝ) :
    (∃ x ∈ xs, Int.fract (t - x) = 0) ↔ (∃ y ∈ ys, Int.fract (2 * t - y) = 0) := by
  induction h with
  | nil => simp
  | cons _ hab ih =>
    simp only [List.mem_cons, exists_eq_or_imp]
    rw [← or_assoc, pair_cover hab, ih]

/-- Every one-seed continuation at a power-of-two size is a full dyadic grid. -/
theorem b2_fullDyadicGrid_of_greedyFrom_nil {xs : List ℝ} (hxs : GreedyFrom B2 [] xs)
    {J : ℕ} (hlen : xs.length = 2 ^ J) : FullDyadicGrid J xs := by
  induction J generalizing xs with
  | zero =>
    have hx : xs.length = 1 := by simpa using hlen
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hx
    exact ⟨hlen, a, by simp⟩
  | succ J ih =>
    have heven : Even xs.length := by
      rw [hlen, pow_succ]
      exact ⟨2 ^ J, by omega⟩
    rcases greedyFrom_nil_pairs hxs with ⟨ys, hy, hp⟩ | ⟨a, zs, ys, rfl, _, hp, _⟩
    · have hylen : ys.length = 2 ^ J := by
        rw [pow_succ] at hlen
        have := hp.length_eq
        omega
      obtain ⟨_, o, ho⟩ := ih hy hylen
      refine ⟨hlen, o / 2, fun t => ?_⟩
      rw [hp.cover, ho, pow_succ]
      rw [show (2 : ℝ) ^ J * 2 * (t - o / 2) = 2 ^ J * (2 * t - o) by ring]
    · obtain ⟨k, hk⟩ := heven
      have := hp.length_eq
      simp only [List.length_cons] at hk
      omega

private lemma greedyFrom_nil_of_antipodal_seed {a b : ℝ} (hab : Int.fract (b - a) = 1 / 2)
    {xs : List ℝ} (hxs : GreedyFrom B2 [b, a] xs) : GreedyFrom B2 [] xs := by
  induction hxs with
  | base =>
    refine (GreedyFrom.base.step (x := a) (by simp [IsStep, pot_nil])).step ?_
    intro t
    simp only [pot_cons, pot_nil, add_zero, B2_min_eq, hab, sub_self, zero_pow (by decide : 2 ≠ 0)]
    nlinarith [sq_nonneg (Int.fract (t - a) - 1 / 2)]
  | step _ hx ih => exact ih.step hx

/-- For every dyadic size at least two, a two-point seed has a greedy continuation
that fills a full grid exactly if the seed is antipodal. -/
theorem b2_two_seed_reaches_fullDyadicGrid_iff (a b : ℝ) {J : ℕ} (hJ : 0 < J) :
    (∃ xs, GreedyFrom B2 [b, a] xs ∧ FullDyadicGrid J xs) ↔ Int.fract (b - a) = 1 / 2 := by
  constructor
  · rintro ⟨xs, hxs, hgrid⟩
    exact b2_two_seed_antipodal_of_fullDyadicGrid hxs hgrid
  · intro hab
    obtain ⟨xs, hxs, hlen⟩ := exists_greedyFrom B2_kernel B2_continuous [b, a] (2 ^ J - 2)
    have hs : 2 ≤ 2 ^ J := Nat.le_trans (by decide : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right (by decide) hJ)
    have hn : xs.length = 2 ^ J := by simp only [List.length_cons, List.length_nil] at hlen; omega
    exact ⟨xs, hxs, b2_fullDyadicGrid_of_greedyFrom_nil (greedyFrom_nil_of_antipodal_seed hab hxs) hn⟩

end GreedyDiscrepancy.Circle
