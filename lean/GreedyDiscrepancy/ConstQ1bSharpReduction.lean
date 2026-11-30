import GreedyDiscrepancy.ConstQ1bMatchedContact
import GreedyDiscrepancy.ConstQ1bForwardRegime
import Mathlib.Data.Nat.Sqrt

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Finset Filter Fourier

lemma q1b_sharp_dyScale_reciprocal (j : ℕ) :
    dyScale j = 1 / ((2 ^ (j+1) : ℕ) : ℝ) := by
  simp [dyScale]

lemma q1b_sharp_hScale_nonneg (xs : List ℝ) (s : ℝ) : 0 ≤ hScale s xs :=
  tsum_nonneg fun k => mul_nonneg (tentW_nonneg s k) (by positivity)

lemma q1b_sharp_dyScale_uniform {init xs : List ℝ} (hg : GreedyFrom B2 init xs)
    (j : ℕ) : hScale (dyScale j) xs ≤ 3/4 * (2+(init.length:ℝ))^2 := by
  rw [q1b_sharp_dyScale_reciprocal]
  let N : ℕ := 2^(j+1)
  have hN : 2 ≤ N := by
    dsimp [N]
    exact Nat.le_self_pow (by omega) 2
  apply q1b_hScale_le_mesh (by omega : 1 ≤ N)
  intro α
  let B : ℝ := 2 + (init.length : ℝ)
  have hper (u : ℝ) : Qp xs (α+(u+1)) = Qp xs (α+u) := by
    rw [← add_assoc, Qp_per]
  have hQ : Cover.LogChordBound (fun u => Qp xs (α+u)) (1 / (N : ℝ)) B := by
    intro u v w hu hv hw
    have hpos : 0 < (1:ℝ)/N := by positivity
    have hc := Qp_chordGap_log_uniform hg (a := α + u) (t := α + v) (b := α + w)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have he : B / 2 = 1 + (init.length : ℝ) / 2 := by dsimp [B]; ring
    simpa only [he, chordGap, add_sub_add_left_eq_sub] using hc
  have h := Cover.sum_sq_le_log hper hQ (by dsimp [B]; positivity) hN
  apply (div_le_iff₀ (show 0 < (2 : ℝ) * N by positivity)).mpr
  linarith only [h, show 3/4*B^2*(2*N)=(N:ℝ)*(3/2*B^2) by ring]

lemma q1b_sharp_hScale_linear (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1) = x i :: xs i) (hg : ∀ i, IsStep B2 (xs i) (x i))
    (hr : ∀ i, GreedyFrom B2 (xs 0) (xs i)) (n j : ℕ) :
    hScale (dyScale j) (xs n) ≤
      ((2/3 : ℝ)*((xs 0).length:ℝ)^2 + (n:ℝ)*(7/3+((xs 0).length:ℝ))) * dyScale j := by
  let N : ℕ := 2^(j+1)
  have hN : 2 ≤ N := Nat.le_self_pow (by omega) 2
  have hs : 0 < dyScale j := by unfold dyScale; positivity
  have hs₂ : dyScale j ≤ 1/2 := by
    rw [q1b_sharp_dyScale_reciprocal]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  have hu := q1b_hScale_window_upper xs x hx hr 0 n hN
  dsimp only at hu
  rw [zero_add, ← q1b_sharp_dyScale_reciprocal] at hu
  have h0 := q1b_hScale_seed_le xs x hx hg hs hs₂
  nlinarith only [hu, h0, mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (dyScale j))]

lemma q1b_sharp_dyScale_geometric (k J : ℕ) :
    dyScale (k+J) = (1/2:ℝ)^k * (1/2)^J / 2 := by
  simp [dyScale, pow_add, one_div]
  ring

lemma q1b_sharp_hScale_tail (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1) = x i :: xs i) (hg : ∀ i, IsStep B2 (xs i) (x i))
    (hr : ∀ i, GreedyFrom B2 (xs 0) (xs i)) (n J : ℕ) :
    ∑' k, hScale (dyScale (k+J)) (xs n) ≤
      ((2/3 : ℝ)*((xs 0).length:ℝ)^2 + (n:ℝ)*(7/3+((xs 0).length:ℝ))) * (1/2:ℝ)^J := by
  let C : ℝ := (2/3 : ℝ)*((xs 0).length:ℝ)^2 + (n:ℝ)*(7/3+((xs 0).length:ℝ))
  have hs : Summable (fun k => hScale (dyScale (k+J)) (xs n)) :=
    (summable_nat_add_iff J).2 (scale_identity (xs n)).summable
  have hg₂ := summable_geometric_two.mul_right (C*(1/2:ℝ)^J/2)
  have he (k : ℕ) : C*dyScale (k+J) = (1/2:ℝ)^k * (C*(1/2:ℝ)^J/2) := by
    rw [q1b_sharp_dyScale_geometric]; ring
  have hu : ∀ k, hScale (dyScale (k+J)) (xs n) ≤ (1/2:ℝ)^k * (C*(1/2:ℝ)^J/2) := by
    intro k
    rw [← he]
    exact q1b_sharp_hScale_linear xs x hx hg hr n (k+J)
  calc
    _ ≤ ∑' k : ℕ, (1/2:ℝ)^k * (C*(1/2:ℝ)^J/2) := hs.tsum_le_tsum hu hg₂
    _ = _ := by rw [tsum_mul_right, tsum_geometric_two]; dsimp [C]; ring

/-- The square-root end cutoff used in the mesoscopic strip. -/
def q1bSharpDepth (a : ℕ) : ℕ := Nat.sqrt (Nat.log 2 a)

/-- The count of disjoint pairs whose two bands are in the strip. -/
def q1bSharpPairs (a : ℕ) : ℕ := (Nat.log 2 a - 2*q1bSharpDepth a)/2

noncomputable def q1bSharpPair (xs : List ℝ) (k : ℕ) : ℝ :=
  hScale (dyScale k) xs + hScale (dyScale (k+1)) xs

noncomputable def q1bSharpStrip (xs : List ℝ) : ℝ :=
  ∑ i ∈ range (q1bSharpPairs xs.length), q1bSharpPair xs (q1bSharpDepth xs.length + 2*i)

lemma q1b_sharp_pair_sum (A : ℕ → ℝ) (L N : ℕ) :
    ∑ i ∈ range (2*N), A (L+i) =
      ∑ i ∈ range N, (A (L+2*i)+A (L+2*i+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1)=2*N+1+1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, show L+(2*N+1)=L+2*N+1 by omega]
    ring

lemma q1b_sharp_cutoff_arithmetic (a : ℕ) :
    q1bSharpDepth a + 2*q1bSharpPairs a ≤ Nat.log 2 a ∧
      Nat.log 2 a - (q1bSharpDepth a+2*q1bSharpPairs a) ≤ q1bSharpDepth a+1 := by
  have h : q1bSharpDepth a ≤ Nat.log 2 a := Nat.sqrt_le_self _
  unfold q1bSharpPairs
  omega

lemma q1b_sharp_length (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1) = x i :: xs i) (i : ℕ) :
    (xs i).length = (xs 0).length+i := by
  induction i with
  | zero => simp
  | succ i ih => rw [hx, List.length_cons, ih, Nat.add_assoc]

lemma q1b_sharp_log_lower {a : ℕ} (ha : 0 < a) :
    (Nat.log 2 a : ℝ) ≤ Real.logb 2 (a:ℝ) := by
  have hp := Nat.pow_log_le_self 2 ha.ne'
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (show 0 < (2:ℝ)^Nat.log 2 a by positivity)
    (show (2:ℝ)^Nat.log 2 a ≤ (a:ℝ) by exact_mod_cast hp)
  simpa only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2), mul_one] using hh

lemma q1b_sharp_end_cutoff (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1) = x i :: xs i) (hg : ∀ i, IsStep B2 (xs i) (x i))
    (n : ℕ) :
    let m : ℝ := (xs 0).length
    let C : ℝ := 3/4*(2+m)^2
    let L : ℝ := q1bSharpDepth (xs n).length
    energy (xs n) ≤ q1bSharpStrip (xs n) + C*(2*L+1)+2*((2/3)*m^2+(7/3+m)) := by
  let a := (xs n).length
  let J := Nat.log 2 a
  let L := q1bSharpDepth a
  let p := q1bSharpPairs a
  let m : ℝ := (xs 0).length
  let C : ℝ := 3/4*(2+m)^2
  let A := fun i => hScale (dyScale i) (xs n)
  have hr (i : ℕ) : GreedyFrom B2 (xs 0) (xs i) := by
    induction i with
    | zero => exact .base
    | succ i ih => rw [hx]; exact ih.step (hg i)
  have hC (i : ℕ) : A i ≤ C := q1b_sharp_dyScale_uniform (hr n) i
  have hcpart (s t : ℕ) : ∑ i ∈ range t, A (s+i) ≤ (t:ℝ)*C := by
    calc
      _ ≤ ∑ _i ∈ range t, C := sum_le_sum fun i _ => hC (s+i)
      _ = _ := by simp
  have hcut := q1b_sharp_cutoff_arithmetic a
  have hN : L+2*p ≤ J := hcut.1
  have hR : (J-(L+2*p):ℕ) ≤ L+1 := hcut.2
  have hR' : ((J-(L+2*p):ℕ):ℝ) ≤ (L:ℝ)+1 := by exact_mod_cast hR
  have hEb : energy (xs n) =
      (∑ i ∈ range L, A i) + q1bSharpStrip (xs n) +
        (∑ i ∈ range (J-(L+2*p)), A (L+2*p+i)) + ∑' i, A (i+J) := by
    have hs := (scale_identity (xs n)).summable.sum_add_tsum_nat_add J
    rw [(scale_identity (xs n)).tsum_eq, energyF_B2] at hs
    change (∑ i ∈ range J, A i) + ∑' i, A (i+J) = energy (xs n) at hs
    have hmid : (∑ i ∈ range (2*p), A (L+i)) = q1bSharpStrip (xs n) := by
      simpa only [q1bSharpStrip, q1bSharpPair, A, add_assoc] using q1b_sharp_pair_sum A L p
    have hfin : ∑ i ∈ range J, A i = (∑ i ∈ range L, A i)+q1bSharpStrip (xs n)+
        ∑ i ∈ range (J-(L+2*p)), A (L+2*p+i) := by
      calc
        _ = ∑ i ∈ range ((L+2*p)+(J-(L+2*p))), A i := by rw [Nat.add_sub_of_le hN]
        _ = _ := by rw [sum_range_add, sum_range_add, hmid]
    rw [← hs, hfin]
  have ha : (a:ℝ) ≤ 2^(J+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (b := 2) (by decide) a).le
  have hn : (n:ℝ) ≤ (a:ℝ) := by
    exact_mod_cast (show n ≤ a by dsimp [a]; rw [q1b_sharp_length xs x hx]; omega)
  have hpow : (1/2:ℝ)^J = 1/(2:ℝ)^J := one_div_pow _ _
  have hgeom : (n:ℝ)*(1/2:ℝ)^J ≤ 2 := by
    rw [hpow, mul_one_div, div_le_iff₀ (by positivity)]
    exact hn.trans (ha.trans_eq (pow_succ' _ _))
  have hgeom₀ : (1/2:ℝ)^J ≤ 2 :=
    (pow_le_one₀ (by norm_num) (by norm_num)).trans (by norm_num)
  have ht := q1b_sharp_hScale_tail xs x hx hg hr n J
  have htail : ∑' i, A (i+J) ≤ 2*((2/3)*m^2+(7/3+m)) := by
    dsimp only [A]
    apply ht.trans
    change ((2/3)*m^2+(n:ℝ)*(7/3+m))*(1/2:ℝ)^J ≤ _
    calc
      _ = ((2/3)*m^2)*(1/2:ℝ)^J+(7/3+m)*((n:ℝ)*(1/2:ℝ)^J) := by ring
      _ ≤ ((2/3)*m^2)*2+(7/3+m)*2 :=
        add_le_add (mul_le_mul_of_nonneg_left hgeom₀ (by positivity))
          (mul_le_mul_of_nonneg_left hgeom (by dsimp [m]; positivity))
      _ = _ := by ring
  have hleft := hcpart 0 L
  simp only [zero_add] at hleft
  have hright := (hcpart (L+2*p) (J-(L+2*p))).trans
    (mul_le_mul_of_nonneg_right hR' (by positivity))
  change energy (xs n) ≤ q1bSharpStrip (xs n) + C*(2*(L:ℝ)+1)+2*((2/3)*m^2+(7/3+m))
  linarith only [hEb,hleft,hright,htail]

lemma q1b_sharp_sqrt_error (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1) = x i :: xs i) (A : ℝ) (hA : 0 ≤ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 0 < Real.logb 2 ((xs n).length:ℝ) ∧
      A*((q1bSharpDepth (xs n).length:ℝ)+1) ≤ ε*Real.logb 2 ((xs n).length:ℝ) := by
  have hl : Tendsto (fun n => Real.logb 2 ((xs n).length:ℝ)) atTop atTop := by
    apply (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp
    have hi : Tendsto (fun n : ℕ => (xs n).length) atTop atTop := by
      refine (tendsto_add_atTop_nat (xs 0).length).congr ?_
      intro n
      rw [q1b_sharp_length xs x hx n, Nat.add_comm]
    exact tendsto_natCast_atTop_atTop.comp hi
  let d := max 1 (2*A/ε)
  have hd : 1 ≤ d := le_max_left _ _
  filter_upwards [tendsto_atTop.1 hl (d^2),
    (eventually_ge_atTop 1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n)] with n hn hn₀
  let v := Real.logb 2 ((xs n).length:ℝ)
  have hv : 0 < v := by
    have ht := mul_le_mul hd hd (by norm_num) (by linarith)
    nlinarith only [hn, ht]
  have ha : 0 < (xs n).length := by rw [q1b_sharp_length xs x hx]; omega
  have hJ := q1b_sharp_log_lower ha
  let s := Real.sqrt v
  have hss : s^2=v := Real.sq_sqrt hv.le
  have hs : d ≤ s := by
    have h := Real.sqrt_le_sqrt hn
    rwa [Real.sqrt_sq (by linarith : 0 ≤ d)] at h
  have hL : ((q1bSharpDepth (xs n).length:ℕ):ℝ)^2 ≤ v := by
    apply le_trans _ hJ
    exact_mod_cast Nat.sqrt_le' (Nat.log 2 (xs n).length)
  have hLs : (q1bSharpDepth (xs n).length:ℝ) ≤ s := by
    have h := Real.sqrt_le_sqrt hL
    rwa [Real.sqrt_sq (by positivity)] at h
  have hcoef : 2*A ≤ ε*s := by
    have h := (le_max_right 1 (2*A/ε)).trans hs
    have hh := (div_le_iff₀ hε).1 h
    linarith only [hh]
  refine ⟨hv, ?_⟩
  calc
    _ ≤ A*(s+1) := mul_le_mul_of_nonneg_left (by linarith only [hLs]) hA
    _ ≤ A*(2*s) := mul_le_mul_of_nonneg_left (by linarith) hA
    _ = (2*A)*s := by ring
    _ ≤ (ε*s)*s := mul_le_mul_of_nonneg_right hcoef (by linarith)
    _ = ε*v := by rw [← hss]; ring

/-- Conditional sharp theorem for a genuine greedy continuation. The sole
hypothesis beyond exact greediness is the signed budget of the physical strip. -/
theorem q1b_sharp_of_mesoscopic_budget (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1) = x i :: xs i) (hg : ∀ i, IsStep B2 (xs i) (x i))
    (hgap : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      q1bSharpStrip (xs n) - (q1bSharpPairs (xs n).length:ℝ)/9 ≤
        ε*Real.logb 2 ((xs n).length:ℝ)) :
    Filter.limsup (fun n : ℕ => energy (xs n)/Real.logb 2 ((xs n).length:ℝ)) atTop ≤ 1/18 := by
  let m : ℝ := (xs 0).length
  let C : ℝ := 3/4*(2+m)^2
  let D : ℝ := 2*((2/3)*m^2+(7/3+m))
  let T := fun n => Real.logb 2 ((xs n).length:ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D,m]; positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  apply limsup_le_of_le
  · refine isCoboundedUnder_le_of_le atTop (x := 0) fun n => div_nonneg ?_ ?_
    · rw [← energyF_B2, ← (scale_identity (xs n)).tsum_eq]
      exact tsum_nonneg (fun j => q1b_sharp_hScale_nonneg _ _)
    · by_cases hn : (xs n).length = 0
      · simp [hn]
      · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ (xs n).length by omega))
  filter_upwards [hgap (ε/2) (by positivity),
    q1b_sharp_sqrt_error xs x hx (2*C+D) (by positivity) (show 0 < ε/2 by positivity),
    (eventually_ge_atTop 1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n)] with n hbudget ⟨hpos,hcut⟩ hn
  let L : ℝ := q1bSharpDepth (xs n).length
  have ha : 0 < (xs n).length := by rw [q1b_sharp_length xs x hx]; omega
  have hp : 2*(q1bSharpPairs (xs n).length:ℝ) ≤ T n := by
    have h₁ := (q1b_sharp_cutoff_arithmetic (xs n).length).1
    have h₂ : 2*q1bSharpPairs (xs n).length ≤ Nat.log 2 (xs n).length := by omega
    exact (by exact_mod_cast h₂ : 2*(q1bSharpPairs (xs n).length:ℝ) ≤
      (Nat.log 2 (xs n).length : ℝ)).trans (q1b_sharp_log_lower ha)
  have hE := q1b_sharp_end_cutoff xs x hx hg n
  change energy (xs n) ≤ q1bSharpStrip (xs n)+C*(2*L+1)+D at hE
  change (2*C+D)*(L+1) ≤ ε/2*T n at hcut
  have herror : C*(2*L+1)+D ≤ ε/2*T n := by
    have hl : 0 ≤ L := by dsimp [L]; positivity
    nlinarith only [hcut, mul_nonneg hD hl, hC]
  change energy (xs n)/T n ≤ 1/18+ε
  rw [div_le_iff₀ hpos]
  linarith only [hE,herror,hbudget,hp]

/-- The configuration is stored with the newest site first. The completed
binary block and the final fragment are matched independently modulo one. -/
def q1bSharpMatched (m : ℕ) (ys : List ℝ) (H : ℕ) : Prop :=
  (∃ j : ℕ, H = 2^j) ∧ m+H+ys.length%H ≤ ys.length ∧
  ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1/4 ∧ ∃ C T : List ℝ,
    GreedyFrom B2 [] C ∧ GreedyFrom B2 [] T ∧
      List.Forall₂ (fun y z : ℝ => ∃ k : ℤ, |y-z-(k:ℝ)| ≤ δ/H)
        ((ys.drop (ys.length%H)).take H) C ∧
      List.Forall₂ (fun y z : ℝ => ∃ k : ℤ, |y-z-(k:ℝ)| ≤ δ/H)
        (ys.take (ys.length%H)) T

noncomputable def q1bSharpMatchedLength (m : ℕ) (ys : List ℝ) : ℕ := by
  classical
  exact ((range (ys.length+1)).filter (q1bSharpMatched m ys)).sup id

def q1bSharpCoveredCount (a H : ℕ) : ℕ :=
  min (q1bSharpPairs a) ((Nat.log 2 H - q1bSharpDepth a)/2)

noncomputable def q1bSharpCovered (m : ℕ) (ys : List ℝ) : ℝ :=
  ∑ i ∈ range (q1bSharpCoveredCount ys.length (q1bSharpMatchedLength m ys)),
    q1bSharpPair ys (q1bSharpDepth ys.length+2*i)

noncomputable def q1bSharpUncoveredExcess (m : ℕ) (ys : List ℝ) : ℝ :=
  let u := q1bSharpCoveredCount ys.length (q1bSharpMatchedLength m ys)
  ∑ i ∈ range (q1bSharpPairs ys.length-u),
    (q1bSharpPair ys (q1bSharpDepth ys.length+2*(u+i))-1/9)

lemma q1b_sharp_covered_index {a H i : ℕ} (hi : i < q1bSharpPairs a) :
    i < q1bSharpCoveredCount a H ↔ 4*2^(q1bSharpDepth a+2*i) ≤ H := by
  let k := q1bSharpDepth a+2*i
  have hp : 4*2^k = 2^(k+2) := by rw [pow_add (2:ℕ) k 2]; exact Nat.mul_comm _ _
  change i < q1bSharpCoveredCount a H ↔ 4*2^k ≤ H
  rw [hp]
  constructor
  · intro h
    have hm : i < (Nat.log 2 H-q1bSharpDepth a)/2 := lt_of_lt_of_le h (min_le_right _ _)
    have hlog : k+2 ≤ Nat.log 2 H := by dsimp [k]; omega
    have hH : H ≠ 0 := by intro he; simp [he] at hlog
    exact (Nat.pow_le_pow_right (by decide) hlog).trans (Nat.pow_log_le_self 2 hH)
  · intro h
    have hlog := Nat.le_log_of_pow_le (by decide) h
    have hh : i < (Nat.log 2 H-q1bSharpDepth a)/2 := by dsimp [k] at hlog; omega
    unfold q1bSharpCoveredCount
    exact lt_min hi hh

lemma q1b_sharp_strip_excess_split (m : ℕ) (ys : List ℝ) :
    q1bSharpStrip ys - (q1bSharpPairs ys.length:ℝ)/9 =
      (q1bSharpCovered m ys -
        (q1bSharpCoveredCount ys.length (q1bSharpMatchedLength m ys):ℝ)/9) +
      q1bSharpUncoveredExcess m ys := by
  let u := q1bSharpCoveredCount ys.length (q1bSharpMatchedLength m ys)
  let p := q1bSharpPairs ys.length
  let Q := fun i => q1bSharpPair ys (q1bSharpDepth ys.length+2*i)
  have h : u ≤ p := min_le_left _ _
  have he := Nat.add_sub_of_le h
  have hcast : ((p-u : ℕ):ℝ) = (p:ℝ)-u := Nat.cast_sub h
  change (∑ i ∈ range p, Q i) - (p:ℝ)/9 =
      (∑ i ∈ range u, Q i) - (u:ℝ)/9 + ∑ i ∈ range (p-u), (Q (u+i)-1/9)
  have hsum : ∑ i ∈ range p, Q i =
      (∑ i ∈ range u, Q i)+(∑ i ∈ range (p-u), Q (u+i)) := by
    rw [← sum_range_add, he]
  rw [hsum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hcast]
  ring

/-- Conditional conclusion in the notation of the master argument.
The matched-window comparison and the uncovered interval budget remain explicit. -/
theorem q1b_sharp_of_M2 (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1) = x i :: xs i) (hg : ∀ i, IsStep B2 (xs i) (x i))
    (hnear : ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      q1bSharpCovered (xs 0).length (xs n) -
        (q1bSharpCoveredCount (xs n).length (q1bSharpMatchedLength (xs 0).length (xs n)):ℝ)/9 ≤
          C*((q1bSharpDepth (xs n).length:ℝ)+1))
    (hM2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      q1bSharpUncoveredExcess (xs 0).length (xs n) ≤ ε*(Nat.log 2 (xs n).length:ℝ)) :
    Filter.limsup (fun n : ℕ => energy (xs n)/Real.logb 2 ((xs n).length:ℝ)) atTop ≤ 1/18 := by
  apply q1b_sharp_of_mesoscopic_budget xs x hx hg
  intro ε hε
  obtain ⟨C,hC,hnear⟩ := hnear
  filter_upwards [hM2 (ε/2) (by positivity),
    q1b_sharp_sqrt_error xs x hx C hC (show 0<ε/2 by positivity),
    (eventually_ge_atTop 1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n)] with n hfar ⟨_,herror⟩ hn
  have ha : 0 < (xs n).length := by rw [q1b_sharp_length xs x hx]; omega
  have hf := hfar.trans (mul_le_mul_of_nonneg_left (q1b_sharp_log_lower ha) (by positivity))
  rw [q1b_sharp_strip_excess_split (xs 0).length (xs n)]
  linarith only [hf, hnear n, herror]

end GreedyDiscrepancy.Circle

#print axioms GreedyDiscrepancy.Circle.q1b_sharp_dyScale_uniform
#print axioms GreedyDiscrepancy.Circle.q1b_sharp_hScale_linear
#print axioms GreedyDiscrepancy.Circle.q1b_sharp_hScale_tail
#print axioms GreedyDiscrepancy.Circle.q1b_sharp_end_cutoff
#print axioms GreedyDiscrepancy.Circle.q1b_sharp_sqrt_error
#print axioms GreedyDiscrepancy.Circle.q1b_sharp_of_mesoscopic_budget
#print axioms GreedyDiscrepancy.Circle.q1b_sharp_covered_index
#print axioms GreedyDiscrepancy.Circle.q1b_sharp_strip_excess_split
#print axioms GreedyDiscrepancy.Circle.q1b_sharp_of_M2
