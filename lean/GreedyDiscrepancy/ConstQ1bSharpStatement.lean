import GreedyDiscrepancy.ConstQ1bNearWindow
import GreedyDiscrepancy.EnergyDecay

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Filter Fourier Finset

/-- The uncovered paired budget in eventual, unnormalized form. -/
def Q1bM2 (xs : ℕ → List ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    q1bSharpUncoveredExcess (xs 0).length (xs n) ≤ ε*(Nat.log 2 (xs n).length:ℝ)

/-- The eventual pointwise bound on the uncovered pairs implies the budget. -/
theorem q1b_M2_of_pointwise_pairs (xs : ℕ → List ℝ)
    (hP : ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, ∀ i < q1bSharpPairs (xs n).length,
      q1bSharpCoveredCount (xs n).length (q1bSharpMatchedLength (xs 0).length (xs n)) ≤ i →
      q1bSharpPair (xs n) (q1bSharpDepth (xs n).length+2*i) ≤ 1/9+ε) :
    Q1bM2 xs := by
  intro ε hε
  filter_upwards [hP ε hε] with n hn
  let a := (xs n).length
  let p := q1bSharpPairs a
  let u := q1bSharpCoveredCount a (q1bSharpMatchedLength (xs 0).length (xs n))
  have hup : u ≤ p := min_le_left _ _
  change ∀ i < p, u ≤ i → q1bSharpPair (xs n) (q1bSharpDepth a+2*i) ≤ 1/9+ε at hn
  change (∑ i ∈ range (p-u),
    (q1bSharpPair (xs n) (q1bSharpDepth a+2*(u+i))-1/9)) ≤ ε*(Nat.log 2 a:ℝ)
  calc
    _ ≤ ∑ _i ∈ range (p-u), ε := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.1 hi
      exact sub_le_iff_le_add.2 (by
        simpa only [add_comm (1/9 : ℝ) ε] using hn (u+i) (by omega) (by omega))
    _ = ((p-u:ℕ):ℝ)*ε := by simp
    _ ≤ _ := by
      rw [mul_comm ε]
      apply mul_le_mul_of_nonneg_right _ hε.le
      exact_mod_cast (show p-u ≤ Nat.log 2 a by
        have hc := (q1b_sharp_cutoff_arithmetic a).1
        dsimp only [p]
        omega)

private lemma q1b_statement_reached (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (hg : ∀ i, IsStep B2 (xs i) (x i)) (n : ℕ) :
    GreedyFrom B2 (xs 0) (xs n) := by
  induction n with
  | zero => exact .base
  | succ n ih => rw [hx]; exact ih.step (hg n)

/-- The unused part of the covered-pair allocation. -/
noncomputable def q1bSharpCoveredDeficit (m : ℕ) (ys : List ℝ) : ℝ :=
  max 0 ((q1bSharpCoveredCount ys.length (q1bSharpMatchedLength m ys):ℝ)/9 -
    q1bSharpCovered m ys)

lemma q1b_sharp_strip_le_energy (ys : List ℝ) : q1bSharpStrip ys ≤ energy ys := by
  let L := q1bSharpDepth ys.length
  let p := q1bSharpPairs ys.length
  let f := fun i => hScale (dyScale i) ys
  have hE := scale_identity ys
  rw [energyF_B2] at hE
  have hs := hE.summable.sum_le_tsum (range (L+2*p))
    (fun i _ => q1b_sharp_hScale_nonneg ys (dyScale i))
  change ∑ i ∈ range (L+2*p), f i ≤ ∑' i, f i at hs
  rw [hE.tsum_eq,sum_range_add,q1b_sharp_pair_sum f L p] at hs
  have hL : 0 ≤ ∑ i ∈ range L, f i :=
    sum_nonneg fun i _ => q1b_sharp_hScale_nonneg ys (dyScale i)
  change (∑ i ∈ range L, f i) + q1bSharpStrip ys ≤ energy ys at hs
  linarith only [hs,hL]

/-- The total-energy budget pays the covered deficit and separates the two
nonnegative endpoint errors. -/
theorem q1b_sharp_covered_deficit_identity (m : ℕ) (ys : List ℝ) :
    energy ys + q1bSharpCoveredDeficit m ys - (q1bSharpPairs ys.length:ℝ)/9 =
      q1bSharpUncoveredExcess m ys + (energy ys - q1bSharpStrip ys) +
        max 0 (q1bSharpCovered m ys -
          (q1bSharpCoveredCount ys.length (q1bSharpMatchedLength m ys):ℝ)/9) := by
  have hs := q1b_sharp_strip_excess_split m ys
  unfold q1bSharpCoveredDeficit
  rcases le_total (q1bSharpCovered m ys)
      ((q1bSharpCoveredCount ys.length (q1bSharpMatchedLength m ys):ℝ)/9) with h | h
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
    linarith only [hs]
  · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
    linarith only [hs]

lemma q1b_sharp_nat_sqrt_error (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (A : ℝ) (hA : 0 ≤ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      A*((q1bSharpDepth (xs n).length:ℝ)+1) ≤ ε*(Nat.log 2 (xs n).length:ℝ) := by
  filter_upwards [q1b_sharp_sqrt_error xs x hx A hA (show 0 < ε/2 by positivity),
    (eventually_ge_atTop 2 : ∀ᶠ n : ℕ in atTop, 2 ≤ n)] with n hn hn₂
  let a := (xs n).length
  let J := Nat.log 2 a
  have ha : 2 ≤ a := by
    dsimp only [a]
    rw [q1b_sharp_length xs x hx]
    omega
  have hJ : 1 ≤ J := Nat.le_log_of_pow_le (by decide) (by simpa using ha)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by exact_mod_cast (show 0 < a by omega) : 0 < (a:ℝ))
    (by exact_mod_cast (Nat.lt_pow_succ_log_self (b := 2) (by decide) a).le :
      (a:ℝ) ≤ (2:ℝ)^(J+1))
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one,Nat.cast_add,Nat.cast_one] at hlog
  have hlog₂ : Real.logb 2 (a:ℝ) ≤ 2*(J:ℝ) := by
    have hJ' : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
    linarith only [hlog,hJ']
  exact hn.2.trans (by
    have hh := mul_le_mul_of_nonneg_left hlog₂ (show 0 ≤ ε/2 by positivity)
    linarith only [hh])

/-- The sharp uncovered estimate is equivalent to a total-energy estimate
that pays the actual covered deficit. -/
theorem q1b_M2_iff_energy_with_covered_deficit (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (hg : ∀ i, IsStep B2 (xs i) (x i)) :
    Q1bM2 xs ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      energy (xs n) + q1bSharpCoveredDeficit (xs 0).length (xs n) ≤
        (1/18+ε)*(Nat.log 2 (xs n).length:ℝ) := by
  let m : ℝ := (xs 0).length
  let C : ℝ := 3/4*(2+m)^2
  let D : ℝ := 2*((2/3)*m^2+(7/3+m))
  let c : ℝ := 25+2*m
  let B : ℝ := 1/18+2*c+c^2
  constructor
  · intro h ε hε
    have hA : 0 ≤ 2*C+D+B := by dsimp [C,D,B,c,m]; positivity
    filter_upwards [h (ε/2) (by positivity),
      q1b_sharp_nat_sqrt_error xs x hx (2*C+D+B) hA (show 0 < ε/2 by positivity)] with n hn he
    have hi := q1b_sharp_covered_deficit_identity (xs 0).length (xs n)
    let L : ℝ := q1bSharpDepth (xs n).length
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hcut := q1b_sharp_end_cutoff xs x hx hg n
    change energy (xs n) ≤ q1bSharpStrip (xs n)+C*(2*L+1)+D at hcut
    have hf := q1b_sharp_covered_from_box (xs 0).length (xs n)
      (show 0 ≤ c by dsimp [c,m]; positivity) (fun H d hm hd => by
        have hc := q1b_matched_box_of_greedy (q1b_statement_reached xs x hx hg n) hm hd
        dsimp only [c,m]
        linarith only [hc])
    change _ ≤ B*(L+1) at hf
    have hmax := max_le (show 0 ≤ B*(L+1) by dsimp [B,c,m]; positivity) hf
    have hp : 2*(q1bSharpPairs (xs n).length:ℝ) ≤ (Nat.log 2 (xs n).length:ℝ) := by
      exact_mod_cast (show 2*q1bSharpPairs (xs n).length ≤ Nat.log 2 (xs n).length by
        have hh := (q1b_sharp_cutoff_arithmetic (xs n).length).1
        omega)
    have hCD : C*(2*L+1)+D ≤ (2*C+D)*(L+1) := by
      have hC : 0 ≤ C := by dsimp [C,m]; positivity
      have hD : 0 ≤ D := by dsimp [D,m]; positivity
      nlinarith only [hC,mul_nonneg hD hL]
    change (2*C+D+B)*(L+1) ≤ _ at he
    linarith only [hi,hn,he,hcut,hmax,hp,hCD]
  · intro h ε hε
    filter_upwards [h (ε/2) (by positivity),
      q1b_sharp_nat_sqrt_error xs x hx (1/9) (by norm_num) (show 0 < ε/2 by positivity)] with n hn he
    have hi := q1b_sharp_covered_deficit_identity (xs 0).length (xs n)
    have hs := q1b_sharp_strip_le_energy (xs n)
    have hm := le_max_left (0:ℝ) (q1bSharpCovered (xs 0).length (xs n) -
      (q1bSharpCoveredCount (xs n).length
        (q1bSharpMatchedLength (xs 0).length (xs n)):ℝ)/9)
    have hpair : (Nat.log 2 (xs n).length:ℝ) ≤
        2*(q1bSharpPairs (xs n).length:ℝ)+2*(q1bSharpDepth (xs n).length:ℝ)+1 := by
      exact_mod_cast (show Nat.log 2 (xs n).length ≤
        2*q1bSharpPairs (xs n).length+2*q1bSharpDepth (xs n).length+1 by
        have hh := q1b_sharp_cutoff_arithmetic (xs n).length
        omega)
    linarith only [hi,hs,hm,hpair,hn,he]

/-- The quotient is eventually bounded above for every exact greedy continuation,
independently of the sharp paired budget. -/
theorem q1b_sharp_quotient_bounded (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (hg : ∀ i, IsStep B2 (xs i) (x i)) :
    atTop.IsBoundedUnder (·≤·)
      (fun n : ℕ => energy (xs n)/Real.logb 2 ((xs n).length:ℝ)) := by
  let A := energyDecayAdd (xs 0).length
  have hA : 0 ≤ A := by dsimp [A, energyDecayAdd]; positivity
  apply isBoundedUnder_of_eventually_le (a := (1219/500 : ℝ)+1)
  filter_upwards [q1b_sharp_sqrt_error xs x hx A hA zero_lt_one] with n h
  obtain ⟨hpos,hcut⟩ := h
  rw [one_mul] at hcut
  have hB : A ≤ Real.logb 2 ((xs n).length:ℝ) := by
    apply le_trans _ hcut
    have hL : 0 ≤ (q1bSharpDepth (xs n).length:ℝ) := by positivity
    nlinarith only [mul_nonneg hA hL]
  apply (div_le_iff₀ hpos).2
  have hD := b2_energy_log_decay (q1b_statement_reached xs x hx hg n)
  change _ ≤ _ + A at hD
  linarith only [hD,hB]

/-- The sharp eventual coefficient follows from the uncovered paired budget. -/
theorem q1b_sharp_eventually_of_M2 (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (hg : ∀ i, IsStep B2 (xs i) (x i))
    (hM2 : Q1bM2 xs) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      energy (xs n) ≤ (1/18+ε)*Real.logb 2 ((xs n).length:ℝ) := by
  intro ε hε
  let T := fun n : ℕ => Real.logb 2 ((xs n).length:ℝ)
  have hls := q1b_sharp_of_uncovered_budget xs x hx hg hM2
  have hb := q1b_sharp_quotient_bounded xs x hx hg
  have he : ∀ᶠ n in atTop, energy (xs n)/T n < 1/18+ε :=
    eventually_lt_of_limsup_lt (hls.trans_lt (lt_add_of_pos_right _ hε)) hb
  filter_upwards [he, q1b_sharp_sqrt_error xs x hx 0 le_rfl zero_lt_one] with n hn hp
  exact ((div_lt_iff₀ hp.1).1 hn).le

/-- Conditional master theorem in the eventual, boundedness and limsup forms. -/
theorem q1b_sharp_master_of_M2 (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (hg : ∀ i, IsStep B2 (xs i) (x i))
    (hM2 : Q1bM2 xs) :
    (∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      energy (xs n) ≤ (1/18+ε)*Real.logb 2 ((xs n).length:ℝ)) ∧
    atTop.IsBoundedUnder (·≤·)
      (fun n : ℕ => energy (xs n)/Real.logb 2 ((xs n).length:ℝ)) ∧
    Filter.limsup (fun n : ℕ => energy (xs n)/Real.logb 2 ((xs n).length:ℝ)) atTop ≤ 1/18 :=
  ⟨q1b_sharp_eventually_of_M2 xs x hx hg hM2, q1b_sharp_quotient_bounded xs x hx hg,
    q1b_sharp_of_uncovered_budget xs x hx hg hM2⟩

end GreedyDiscrepancy.Circle

#print axioms GreedyDiscrepancy.Circle.q1b_M2_of_pointwise_pairs
#print axioms GreedyDiscrepancy.Circle.q1b_sharp_covered_deficit_identity
#print axioms GreedyDiscrepancy.Circle.q1b_M2_iff_energy_with_covered_deficit
#print axioms GreedyDiscrepancy.Circle.q1b_sharp_quotient_bounded
#print axioms GreedyDiscrepancy.Circle.q1b_sharp_eventually_of_M2
#print axioms GreedyDiscrepancy.Circle.q1b_sharp_master_of_M2
