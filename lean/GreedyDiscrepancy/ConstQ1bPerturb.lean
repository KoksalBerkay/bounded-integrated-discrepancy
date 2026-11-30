import GreedyDiscrepancy.ConstQ1bReverse
import GreedyDiscrepancy.ConstQ1bShadow

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

/-- The potential perturbation from moving the sites of an antipodal seed
outward by `d`, while keeping their sum fixed. -/
noncomputable def q1bCenteredPerturb (d t : ℝ) : ℝ :=
  B2 (t+d)+B2 (t-1/2-d)-B2 t-B2 (t-1/2)

private lemma centered_low {d t : ℝ} (hd : 0 ≤ d) (hD : d ≤ 1/4)
    (ht : 0 ≤ t) (hT : t ≤ 1/2) : q1bCenteredPerturb d t = -d+2*d^2 := by
  unfold q1bCenteredPerturb
  rw [← B2_add_one (t-1/2-d), ← B2_add_one (t-1/2),
    B2_eq_on (by linarith : 0 ≤ t+d) (by linarith),
    B2_eq_on (by linarith : 0 ≤ t-1/2-d+1) (by linarith),
    B2_eq_on ht (by linarith : t ≤ 1),
    B2_eq_on (by linarith : 0 ≤ t-1/2+1) (by linarith)]
  ring

private lemma centered_ramp_up {d t : ℝ} (hd : 0 ≤ d) (hD : d ≤ 1/4)
    (ht : 1/2 ≤ t) (hT : t ≤ 1/2+d) : q1bCenteredPerturb d t = -d+2*d^2+2*(t-1/2) := by
  unfold q1bCenteredPerturb
  rw [← B2_add_one (t-1/2-d),
    B2_eq_on (by linarith : 0 ≤ t+d) (by linarith),
    B2_eq_on (by linarith : 0 ≤ t-1/2-d+1) (by linarith),
    B2_eq_on (by linarith : 0 ≤ t) (by linarith),
    B2_eq_on (by linarith : 0 ≤ t-1/2) (by linarith)]
  ring

private lemma centered_high {d t : ℝ} (hd : 0 ≤ d)
    (ht : 1/2+d ≤ t) (hT : t ≤ 1-d) : q1bCenteredPerturb d t = d+2*d^2 := by
  unfold q1bCenteredPerturb
  rw [B2_eq_on (by linarith : 0 ≤ t+d) (by linarith),
    B2_eq_on (by linarith : 0 ≤ t-1/2-d) (by linarith),
    B2_eq_on (by linarith : 0 ≤ t) (by linarith),
    B2_eq_on (by linarith : 0 ≤ t-1/2) (by linarith)]
  ring

private lemma centered_ramp_down {d t : ℝ} (hd : 0 ≤ d) (hD : d ≤ 1/4)
    (ht : 1-d ≤ t) (hT : t ≤ 1) : q1bCenteredPerturb d t = -d+2*d^2+2*(1-t) := by
  unfold q1bCenteredPerturb
  rw [show t+d=(t+d-1)+1 by ring,B2_add_one,
    B2_eq_on (by linarith : 0 ≤ t+d-1) (by linarith),
    B2_eq_on (by linarith : 0 ≤ t-1/2-d) (by linarith),
    B2_eq_on (by linarith : 0 ≤ t) hT,
    B2_eq_on (by linarith : 0 ≤ t-1/2) (by linarith)]
  ring

private lemma centered_int_shift (d t : ℝ) (z : ℤ) :
    q1bCenteredPerturb d (t+z) = q1bCenteredPerturb d t := by
  unfold q1bCenteredPerturb
  rw [show t+(z:ℝ)+d=(t+d)+z by ring, show t+(z:ℝ)-1/2-d=(t-1/2-d)+z by ring,
    show t+(z:ℝ)-1/2=(t-1/2)+z by ring]
  simp only [B2_kernel.int_shift]

/-- The seed perturbation has two plateaux, whose heights differ by `2*d`. -/
theorem q1b_centered_perturb_bounds (d t : ℝ) (hd : 0 ≤ d) (hD : d ≤ 1/4) :
    -d+2*d^2 ≤ q1bCenteredPerturb d t ∧ q1bCenteredPerturb d t ≤ d+2*d^2 := by
  have hshift : q1bCenteredPerturb d t = q1bCenteredPerturb d (Int.fract t) := by
    conv_lhs => rw [← Int.fract_add_floor t]
    exact centered_int_shift d _ _
  rw [hshift]
  let r := Int.fract t
  have h0 : 0 ≤ r := Int.fract_nonneg t
  have h1 : r ≤ 1 := (Int.fract_lt_one t).le
  change -d+2*d^2 ≤ q1bCenteredPerturb d r ∧ q1bCenteredPerturb d r ≤ d+2*d^2
  by_cases hL : r ≤ 1/2
  · rw [centered_low hd hD h0 hL]
    constructor <;> linarith only [hd]
  by_cases hR : r ≤ 1/2+d
  · rw [centered_ramp_up hd hD (by linarith) hR]
    constructor <;> linarith only [hL,hR]
  by_cases hM : r ≤ 1-d
  · rw [centered_high hd (by linarith) hM]
    constructor <;> linarith only [hd]
  rw [centered_ramp_down hd hD (by linarith) h1]
  constructor <;> linarith only [hM,h1]

private lemma centered_difference (us : List ℝ) (d t : ℝ) :
    pot B2 (us++[1/2+d,-d]) t =
      pot B2 (us++[1/2,0]) t + q1bCenteredPerturb d t := by
  induction us with
  | nil =>
    simp only [List.nil_append, pot_cons, pot_nil, q1bCenteredPerturb, sub_zero]
    rw [show t-(1/2+d)=t-1/2-d by ring, sub_neg_eq_add]
    ring
  | cons a us ih =>
    simp only [List.cons_append,pot_cons,ih]
    ring

private lemma B2_at_least_half (t : ℝ) : -1/12 ≤ B2 t := by
  unfold B2
  nlinarith only [sq_nonneg (Int.fract t-1/2)]

private lemma B2_half : B2 (1/2) = -1/12 := by
  rw [B2_eq_on (by norm_num) (by norm_num)]
  norm_num

/-- At a full dyadic grid, a deliberate first tie choice forces an exact
shadowing failure on the next move once the centered perturbation exceeds
`1/(H*(H+1))`. -/
theorem q1b_centered_break_at_dyadic
    (us : List ℝ) (J : ℕ) (hJ : 0 < J) {d : ℝ} (hd : 0 ≤ d)
    (hgrid : FullDyadicGrid J (us++[1/2,0]))
    (hdmax : d ≤ 1/(2*(2:ℝ)^J)) (hdmin : 1/((2:ℝ)^J*((2:ℝ)^J+1)) < 2*d) :
    let a := 1/(2*(2:ℝ)^J)
    IsStep B2 (us++[1/2+d,-d]) a ∧ IsStep B2 (us++[1/2,0]) a ∧
      ∀ b, IsStep B2 (a::us++[1/2+d,-d]) b → ¬ IsStep B2 (a::us++[1/2,0]) b := by
  let X := us++[1/2+d,-d]
  let Y := us++[1/2,0]
  let H := (2:ℝ)^J
  let a : ℝ := 1/(2*H)
  let b := a+1/2
  let c := b-1/(H+1)
  change IsStep B2 X a ∧ IsStep B2 Y a ∧ ∀ z, IsStep B2 (a::X) z → ¬IsStep B2 (a::Y) z
  have hpow : H = (2:ℝ)^(J-1)*2 := by
    dsimp [H]
    conv_lhs => rw [show J=J-1+1 by omega,pow_succ]
  have hH : 2 ≤ H := by rw [hpow]; have hh : (1:ℝ)≤(2:ℝ)^(J-1) := one_le_pow₀ (by norm_num); linarith
  have hH0 : 0 < H := by linarith
  have hf (t : ℝ) : pot B2 Y t = B2 (H*t)/H := q1b_anchored_dyadic_potential hgrid (by simp) t
  have hX (t : ℝ) : pot B2 X t = pot B2 Y t+q1bCenteredPerturb d t := centered_difference us d t
  have ha0 : 0 < a := by dsimp [a]; positivity
  have haH : H*a=1/2 := by dsimp [a]; field_simp
  have ha1 : a ≤ 1/4 := by
    dsimp [a]
    rw [div_le_iff₀ (by positivity : 0<2*H)]
    linarith
  have hd' : d ≤ a := hdmax
  have hD : d ≤ 1/4 := hd'.trans ha1
  have hlow := centered_low hd hD ha0.le (by linarith : a ≤ 1/2)
  have hYa : IsStep B2 Y a := by
    intro t
    rw [hf,hf,haH,B2_half]
    exact div_le_div_of_nonneg_right (B2_at_least_half _) hH0.le
  have hXa : IsStep B2 X a := by
    intro t
    rw [hX,hX,hlow]
    exact add_le_add (hYa t) (q1b_centered_perturb_bounds d t hd hD).1
  refine ⟨hXa,hYa,fun z hzx hzy => ?_⟩
  have hC0 : 0 ≤ c := by
    have h : 1/(H+1) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity : 0<H+1)]
      linarith
    dsimp [c,b]
    linarith
  have hC1 : c ≤ 1/2 := by
    have h : a ≤ 1/(H+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    dsimp [c,b]
    linarith
  have hhigh := centered_high hd (show 1/2+d ≤ b by dsimp [b]; linarith)
    (show b ≤ 1-d by dsimp [b]; linarith)
  have hlowC := centered_low hd hD hC0 hC1
  let k : ℤ := (2:ℤ)^(J-1)
  have hk : (k:ℝ)=(2:ℝ)^(J-1) := by dsimp [k]; norm_cast
  have hbshift : H*b=(1/2:ℝ)+(k:ℝ) := by dsimp [b]; nlinarith only [haH,hpow,hk]
  have hcs : H*c = (1/2 + 1/(H+1)) + ((k-1 : ℤ):ℝ) := by
    dsimp only [c]
    rw [mul_sub,hbshift,Int.cast_sub,Int.cast_one]
    field_simp
    ring
  have hfrac : 1/(H+1) ≤ 1/2 := by rw [div_le_iff₀ (by positivity : 0<H+1)]; linarith
  have hpB : B2 (H*b)= -1/12 := by rw [hbshift,B2_kernel.int_shift,B2_half]
  have hpC : B2 (H*c)=(1/(H+1))^2-1/12 := by
    rw [hcs,B2_kernel.int_shift,B2_eq_on
      (by positivity : 0 ≤ 1/2 + 1/(H+1)) (by linarith)]
    ring
  have hpairC : B2 (c-a)=(1/(H+1))^2-1/12 := by
    have hn : 0 ≤ 1/(H+1) := by positivity
    have hle : (1:ℝ)/2-1/(H+1) ≤ 1 := by linarith only [hn]
    rw [show c-a=1/2-1/(H+1) by dsimp [c,b]; ring,B2_eq_on
      (by linarith : 0≤1/2-1/(H+1)) hle]
    ring
  have hpairB : B2 (b-a)= -1/12 := by rw [show b-a=1/2 by dsimp [b]; ring,B2_half]
  have hgap : pot B2 (a::X) c - pot B2 (a::X) b = 1/(H*(H+1))-2*d := by
    rw [pot_cons,pot_cons,hX,hX,hf,hf,hpC,hpB,hpairC,hpairB,hlowC,hhigh]
    field_simp
    ring
  have hYb : pot B2 Y b = pot B2 Y a := by rw [hf,hf,hpB,haH,B2_half]
  have hEven : Even Y.length := by
    have hY : Y.length=2^J := hgrid.1
    rw [hY,show J=J-1+1 by omega,pow_succ]
    exact ⟨2^(J-1),by omega⟩
  have hza := halfTurn_lock_of_small_potential_gap hYa hzy hEven (by
    change pot B2 Y b - pot B2 Y a < _
    rw [hYb,sub_self]
    positivity)
  have hz := Int.fract_add_floor (z-a)
  rw [hza] at hz
  have hzb : pot B2 (a::X) z = pot B2 (a::X) b := by
    rw [show z=b+(⌊z-a⌋:ℝ) by dsimp [b]; linarith, pot_int_shift B2_kernel]
  linarith only [hzx c,hgap,hzb,hdmin]

/-- The matching lower threshold for any tie choice follows from quantization
and the exact oscillation bound of the centered perturbation. -/
theorem q1b_centered_small_step (us : List ℝ) {d x : ℝ} (hd : 0 ≤ d) (hD : d ≤ 1/4)
    (hgreedy : GreedyFrom B2 [] (us++[1/2,0])) (hstep : IsStep B2 (us++[1/2+d,-d]) x)
    (hlen : 2*d < 1/(2*((us++[1/2,0] : List ℝ).length:ℝ)*
      (((us++[1/2,0] : List ℝ).length:ℝ)+1))) : IsStep B2 (us++[1/2,0]) x := by
  refine binary_shadow_step (by simp) (by simp) ⟨0,?_⟩ hgreedy hstep ?_
  · simp only [List.sum_append,List.sum_cons,List.sum_nil,Int.cast_zero]
    ring
  · intro u v
    rw [centered_difference us d u, centered_difference us d v]
    have hu := (q1b_centered_perturb_bounds d u hd hD).2
    have hv := (q1b_centered_perturb_bounds d v hd hD).1
    linarith only [hu,hv,hlen]

private lemma centered_binary_base : GreedyFrom B2 [] [1/2,0] := by
  have h : IsStep B2 ([] : List ℝ) 0 := by simp [IsStep,pot_nil]
  obtain ⟨ha,hb⟩ := q1b_lift_step (Q1bLift.nil) h
  simpa only [zero_div,zero_add] using (GreedyFrom.base.step ha).step hb

/-- Some tie schedule leaves the aligned comparison by size `H+2` whenever
the dyadic breaking threshold holds. The prefix before the break is common. -/
theorem q1b_centered_departure_by_dyadic (J : ℕ) (hJ : 0 < J) {d : ℝ} (hd : 0 ≤ d)
    (hdmax : d ≤ 1/(2*(2:ℝ)^J)) (hdmin : 1/((2:ℝ)^J*((2:ℝ)^J+1)) < 2*d) :
    ∃ us : List ℝ, ∃ x : ℝ, (us++[1/2,0]).length ≤ 2^J+1 ∧
      GreedyFrom B2 [1/2+d,-d] (us++[1/2+d,-d]) ∧
      GreedyFrom B2 [] (us++[1/2,0]) ∧ IsStep B2 (us++[1/2+d,-d]) x ∧
      ¬ IsStep B2 (us++[1/2,0]) x := by
  let A : List ℝ := [1/2+d,-d]
  let B : List ℝ := [1/2,0]
  let H : ℕ := 2^J
  change ∃ us : List ℝ, ∃ x : ℝ, (us++B).length ≤ H+1 ∧
    GreedyFrom B2 A (us++A) ∧ GreedyFrom B2 [] (us++B) ∧ IsStep B2 (us++A) x ∧
    ¬ IsStep B2 (us++B) x
  by_contra! hno
  have hsync {xs : List ℝ} (hx : GreedyFrom B2 A xs) : xs.length ≤ H →
      ∃ us, xs=us++A ∧ GreedyFrom B2 [] (us++B) := by
    induction hx with
    | base => intro _; exact ⟨[],rfl,centered_binary_base⟩
    | @step xs a hx ha ih =>
      intro hl
      obtain ⟨us,rfl,hg⟩ := ih (by simp only [List.length_cons] at hl; omega)
      have hs : (us++B).length ≤ H+1 := by
        simp only [List.length_cons,List.length_append] at hl ⊢
        change us.length+2+1≤H at hl
        change us.length+2≤H+1
        omega
      exact ⟨a::us,rfl,hg.step (hno us a hs hx hg ha)⟩
  have hH : 2 ≤ H := by
    dsimp [H]
    rw [show J=J-1+1 by omega,pow_succ]
    have h : 0 < (2:ℕ)^(J-1) := by positivity
    omega
  obtain ⟨xs,hx,hlen⟩ := exists_greedyFrom B2_kernel B2_continuous A (H-2)
  have hlen' : xs.length=H := by change xs.length=2+(H-2) at hlen; omega
  obtain ⟨us,rfl,hy⟩ := hsync hx hlen'.le
  have hlen'' : (us++B).length=2^J := by
    simp only [List.length_append] at hlen' ⊢
    exact hlen'
  have hgrid := b2_fullDyadicGrid_of_greedyFrom_nil hy hlen''
  obtain ⟨hXa,hYa,hstop⟩ := q1b_centered_break_at_dyadic us J hJ hd hgrid hdmax hdmin
  let a : ℝ := 1/(2*(2:ℝ)^J)
  obtain ⟨b,hb⟩ := exists_step B2_kernel B2_continuous (a::us++A)
  have hlim : ((a::us)++B).length ≤ H+1 := by
    change ((a::(us++B)).length ≤ H+1)
    rw [List.length_cons,hlen'']
  exact hstop b hb (hno (a::us) b hlim (hx.step hXa) (hy.step hYa) hb)

/-- A uniform lower bound on the length of the binary transient of the centered seed. -/
theorem q1b_centered_shadow_below_scale {xs : List ℝ} {d : ℝ} (hd : 0 ≤ d) (hD : d ≤ 1/4)
    (hx : GreedyFrom B2 [1/2+d,-d] xs)
    (hsmall : 2*d*(xs.length:ℝ)^2 ≤ 1/9) :
    ∃ us, xs=us++[1/2+d,-d] ∧ GreedyFrom B2 [] (us++[1/2,0]) := by
  induction hx with
  | base => exact ⟨[],rfl,centered_binary_base⟩
  | @step xs a hx ha ih =>
    have hle : 2*d*(xs.length:ℝ)^2 ≤ 2*d*((a::xs).length:ℝ)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,le_add_iff_nonneg_right,zero_le_one]
    obtain ⟨us,rfl,hg⟩ := ih (hle.trans hsmall)
    refine ⟨a::us,rfl,hg.step (q1b_centered_small_step us hd hD hg ha ?_)⟩
    let n : ℝ := ((us++[1/2,0] : List ℝ).length:ℝ)
    have hN : 1 ≤ n := by
      simp only [n,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_add,Nat.cast_one]
      linarith only [Nat.cast_nonneg (α := ℝ) us.length]
    have hbs : 2*d*n^2 ≤ 1/9 := by
      simpa only [n, List.length_append,List.length_cons,List.length_nil] using hle.trans hsmall
    change 2*d < 1/(2*n*(n+1))
    rw [lt_div_iff₀ (by positivity : 0<2*n*(n+1))]
    have hden : 2*n*(n+1) ≤ 4*n^2 := by nlinarith only [mul_nonneg (by linarith : 0≤n) (sub_nonneg.mpr hN)]
    have hm := mul_le_mul_of_nonneg_left hden (by positivity : 0≤2*d)
    linarith only [hm,hbs]

/-- A dyadic scale within a factor of two of the inverse square root of the
perturbation satisfies the two conditions in the departure theorem. -/
theorem q1b_centered_departure_scale {d : ℝ} (hd : 0 < d) (hD : 2*d ≤ 1/16) :
    ∃ J : ℕ, 0 < J ∧ 1 ≤ 2*d*((2:ℝ)^J)^2 ∧ 2*d*((2:ℝ)^J)^2 < 4 ∧
      d ≤ 1/(2*(2:ℝ)^J) ∧ 1/((2:ℝ)^J*((2:ℝ)^J+1)) < 2*d := by
  have hd' : 0 < 2*d := by positivity
  have ht := (Filter.tendsto_atTop.1
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)) (max 1 (1/(2*d)))).exists
  obtain ⟨j,hj⟩ := ht
  have hbig (j : ℕ) : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have he : ∃ j : ℕ, (1:ℝ) ≤ 2*d*((2:ℝ)^j)^2 := by
    have hc := (div_le_iff₀ hd').mp ((le_max_right (1:ℝ) _).trans hj)
    refine ⟨j,hc.trans ?_⟩
    have hpos := mul_nonneg (sub_nonneg.mpr (hbig j)) (show 0 ≤ (2:ℝ)^j by positivity)
    have hb : (2:ℝ)^j ≤ ((2:ℝ)^j)^2 := by nlinarith only [hpos]
    simpa only [mul_comm _ (2*d)] using mul_le_mul_of_nonneg_left hb hd'.le
  let J := Nat.find he
  have hJ₁ : 1 ≤ 2*d*((2:ℝ)^J)^2 := Nat.find_spec he
  have hJ : 0 < J := by
    by_contra! hj0
    have hz : J = 0 := by omega
    rw [hz, pow_zero, one_pow, mul_one] at hJ₁
    linarith only [hJ₁,hD]
  have hPrev : 2*d*((2:ℝ)^(J-1))^2 < 1 := lt_of_not_ge (Nat.find_min he (by omega))
  have hExp : (2:ℝ)^J = (2:ℝ)^(J-1)*2 := by
    conv_lhs => rw [show J=J-1+1 by omega,pow_succ]
  have hJ₂ : 2*d*((2:ℝ)^J)^2 < 4 := by rw [hExp]; nlinarith only [hPrev]
  refine ⟨J,hJ,hJ₁,hJ₂,?_,?_⟩
  · have hp : 0 < (2:ℝ)^J := by positivity
    rw [le_div_iff₀ (by positivity : 0<2*(2:ℝ)^J)]
    have hh := mul_lt_mul_of_pos_left hJ₂ hd'
    have hsq : (2*d*(2:ℝ)^J)^2 < 1 := by nlinarith only [hh,hD]
    have hnon := sq_nonneg ((2*d)*(2:ℝ)^J-1)
    nlinarith only [hsq,hnon]
  · have hp : 0 < (2:ℝ)^J := by positivity
    rw [div_lt_iff₀ (by positivity : 0<(2:ℝ)^J*((2:ℝ)^J+1))]
    nlinarith only [hJ₁,mul_pos hd' hp]

private lemma centered_slope_on_ramp (us : List ℝ) {t d : ℝ} (hD : d ≤ 1/4)
    (ht : 1/2 < t) (hT : t < 1/2+d) :
    Kp (us++[1/2+d,-d]) t-Kp (us++[1/2,0]) t = -1 := by
  induction us with
  | nil =>
    have h₁ : Int.fract (t-1/2-d)=t-1/2-d+1 := by
      rw [← Int.fract_add_one]
      exact Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
    have h₂ : Int.fract (t+d)=t+d := Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
    have h₃ : Int.fract (t-1/2)=t-1/2 := Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
    have h₄ : Int.fract t=t := Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
    simp only [List.nil_append,Kp,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,sub_zero,
      show t-(1/2+d)=t-1/2-d by ring,sub_neg_eq_add,h₁,h₂,h₃,h₄]
    ring
  | cons a us ih =>
    simp only [List.cons_append,Kp,List.map_cons,List.sum_cons] at ih ⊢
    rw [add_sub_add_left_eq_sub,ih]

private lemma greedy_cons_inv {init xs : List ℝ} {a : ℝ}
    (h : GreedyFrom B2 init (a::xs)) (hl : init.length < (a::xs).length) :
    GreedyFrom B2 init xs ∧ IsStep B2 xs a := by
  cases h with
  | base => exact (lt_irrefl _ hl).elim
  | step h₁ h₂ => exact ⟨h₁,h₂⟩

private lemma greedy_common_at {A B us : List ℝ}
    (ha : GreedyFrom B2 A (us++A)) (hb : GreedyFrom B2 [] (us++B)) {y : ℝ} (hy : y∈us) :
    ∃ vs, IsStep B2 (vs++A) y ∧ IsStep B2 (vs++B) y := by
  induction us with
  | nil => simp at hy
  | cons z us ih =>
    have ha' := greedy_cons_inv ha (by
      change A.length < (z::(us++A)).length
      simp only [List.length_cons,List.length_append]
      omega)
    have hb' := greedy_cons_inv hb (by simp)
    rcases List.mem_cons.mp hy with rfl | h
    · exact ⟨us,ha'.2,hb'.2⟩
    · exact ih ha'.1 hb'.1 h

/-- Every tie schedule must leave the centered binary comparison before any
dyadic grid fine enough to place a site inside the perturbation ramp. -/
theorem q1b_centered_all_ties_depart {d : ℝ} (hD : d ≤ 1/4)
    (J : ℕ) (hJ : 0 < J) (hd : 1/(2:ℝ)^J<d)
    (us : List ℝ) (hA : GreedyFrom B2 [1/2+d,-d] (us++[1/2+d,-d]))
    (hlen : (us++[1/2,0] : List ℝ).length=2^J) : ¬ GreedyFrom B2 [] (us++[1/2,0]) := by
  intro hB
  let H := (2:ℝ)^J
  let t := 1/2+1/H
  have hp : 0 < H := by dsimp [H]; positivity
  have ht : 1/2<t := by dsimp [t]; linarith only [one_div_pos.mpr hp]
  have hT : t<1/2+d := by dsimp [t]; change 1/H<d at hd; linarith
  obtain ⟨_,c,hc⟩ := b2_fullDyadicGrid_of_greedyFrom_nil hB hlen
  obtain ⟨j,hj⟩ := Int.fract_eq_zero_iff.mp ((hc 0).mp ⟨0,by simp,by simp⟩)
  change (j:ℝ) = H*(0-c) at hj
  have hHalf : H/2 = (2:ℝ)^(J-1) := by
    dsimp [H]
    conv_lhs => rw [show J=J-1+1 by omega,pow_succ]
    ring
  have hmod : Int.fract (H*(t-c))=0 := by
    apply Int.fract_eq_zero_iff.mpr
    refine ⟨j+(2:ℤ)^(J-1)+1,?_⟩
    push_cast
    rw [hj,← hHalf]
    dsimp [t]
    field_simp
    ring
  obtain ⟨y,hy,hyf⟩ := (hc t).mpr hmod
  have hy' : y ∈ us := by
    rcases List.mem_append.mp hy with h | h
    · exact h
    · rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using h : y=1/2 ∨ y=0) with rfl | rfl
      · have hh := Int.fract_eq_self.mpr (show t-(1/2:ℝ) ∈ Set.Ico 0 1 by
          exact ⟨by linarith,by linarith⟩)
        rw [hh] at hyf
        linarith only [ht,hyf]
      · rw [sub_zero,Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩] at hyf
        linarith only [ht,hyf]
  obtain ⟨vs,hsa,hsb⟩ := greedy_common_at hA hB hy'
  obtain ⟨z,hz⟩ := Int.fract_eq_zero_iff.mp hyf
  have heq : t=y+(z:ℝ) := by linarith only [hz]
  have translate {ls : List ℝ} (hs : IsStep B2 ls y) : IsStep B2 ls t := by
    intro x
    rw [heq,pot_int_shift B2_kernel]
    exact hs x
  have hpa := Kp_eq_zero_of_isStep (translate hsa)
  have hpb := Kp_eq_zero_of_isStep (translate hsb)
  linarith only [hpa,hpb,centered_slope_on_ramp vs hD ht hT]

#print axioms q1b_centered_perturb_bounds
#print axioms q1b_centered_break_at_dyadic
#print axioms q1b_centered_small_step
#print axioms q1b_centered_departure_by_dyadic
#print axioms q1b_centered_shadow_below_scale
#print axioms q1b_centered_departure_scale
#print axioms q1b_centered_all_ties_depart

end GreedyDiscrepancy.Circle
