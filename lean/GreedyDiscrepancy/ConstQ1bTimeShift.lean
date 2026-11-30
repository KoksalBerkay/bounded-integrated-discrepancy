import GreedyDiscrepancy.ConstQ1bSharpStatement

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Filter Fourier Finset

private lemma phase_third_pow (k j : ℕ) (hj : j < k) :
    |phase (2^k/3) j - 1/3| ≤ 1/(2:ℝ)^(j+1) := by
  let H : ℕ := 2^k
  let N : ℕ := 2^(j+1)
  let b := H/3
  let r := H%3
  let s := b%N
  have hN : 0 < N := by dsimp [N]; positivity
  have hr : r < 3 := Nat.mod_lt _ (by decide)
  have hr₀ : 0 < r := by
    by_contra h
    have hz : H%3=0 := Nat.eq_zero_of_not_pos h
    have hd : 3 ∣ 2^k := Nat.dvd_iff_mod_eq_zero.2 hz
    exact (by decide : ¬ 3 ∣ (2:ℕ)) ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)
  have hs : s < N := Nat.mod_lt _ hN
  have hH : 3*b+r=H := Nat.div_add_mod H 3
  have hexp : H = N*(3*(b/N))+(3*s+r) := by
    calc
      H = 3*b+r := hH.symm
      _ = 3*(N*(b/N)+s)+r := by rw [show N*(b/N)+s=b from Nat.div_add_mod b N]
      _ = _ := by ring
  have hdiv : N ∣ H := Nat.pow_dvd_pow 2 (by omega)
  rw [hexp] at hdiv
  obtain ⟨c,hc⟩ := (Nat.dvd_add_iff_right (dvd_mul_right N (3*(b/N)))).2 hdiv
  have hc₁ : 1 ≤ c := by
    by_contra hh
    have hz : c=0 := by omega
    simp [hz] at hc
    omega
  have hc₂ : c ≤ 2 := by
    by_contra hh
    have hmul := Nat.mul_le_mul_left N (show 3 ≤ c by omega)
    omega
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hcR : 3*(s:ℝ)+(r:ℝ)=(N:ℝ)*(c:ℝ) := by exact_mod_cast hc
  have hrR : 0 ≤ (r:ℝ) ∧ (r:ℝ) ≤ 2 :=
    ⟨Nat.cast_nonneg _,by exact_mod_cast (show r ≤ 2 by omega)⟩
  have hcr : 3*((s:ℝ)/N)+(r:ℝ)/N=(c:ℝ) := by
    calc
      _ = (3*(s:ℝ)+(r:ℝ))/N := by ring
      _ = _ := by rw [hcR]; field_simp
  have he : (r:ℝ)/N ≤ 2/(N:ℝ) := div_le_div_of_nonneg_right hrR.2 hNr.le
  rw [show (2:ℝ)/N=2*(1/(N:ℝ)) by ring] at he
  have he₀ : 0 ≤ (r:ℝ)/N := div_nonneg hrR.1 hNr.le
  have hc₁r : 1 ≤ (c:ℝ) := by exact_mod_cast hc₁
  have hc₂r : (c:ℝ) ≤ 2 := by exact_mod_cast hc₂
  unfold phase
  rw [show (2:ℝ)^(j+1)=(N:ℝ) by dsimp [N]; norm_cast]
  change |min ((s:ℝ)/N) (1-(s:ℝ)/N)-1/3| ≤ 1/(N:ℝ)
  rw [abs_le]
  have hb : 0 ≤ 1/(N:ℝ) := by positivity
  constructor
  · have hl : 1/3-1/(N:ℝ) ≤ min ((s:ℝ)/N) (1-(s:ℝ)/N) :=
      le_min (by linarith only [hcr,he,hc₁r,hb]) (by linarith only [hcr,he₀,hc₂r,hb])
    linarith only [hl]
  · have hh : c=1 ∨ c=2 := by omega
    rcases hh with h | h
    · rw [h,Nat.cast_one] at hcr
      linarith only [min_le_left ((s:ℝ)/N) (1-(s:ℝ)/N),hcr,he₀,hb]
    · rw [h,Nat.cast_ofNat] at hcr
      linarith only [min_le_right ((s:ℝ)/N) (1-(s:ℝ)/N),hcr,he,hb]

private lemma binary_third_box {Z : List ℝ} (hZ : GreedyFrom B2 [] Z)
    {k d : ℕ} (hlen : Z.length=2^k/3) (hd : d ≤ k) :
    (d:ℝ)/18-1 ≤ q1bBoxEnergy (pot B2 Z) (1/2^d) := by
  rw [q1b_physical_box_prefix]
  let f : ℕ → ℝ := fun j => (1/2:ℝ)^j/4
  have hsum : ∑ j ∈ range d, f j ≤ 1 := by
    have h := (summable_geometric_two.div_const 4).sum_le_tsum (range d)
      (fun j _ => by positivity)
    change ∑ j ∈ range d, f j ≤ ∑' j, (1/2:ℝ)^j/4 at h
    rw [tsum_div_const,tsum_geometric_two] at h
    linarith only [h]
  have hpoint (j : ℕ) (hj : j ∈ range d) :
      (1:ℝ)/18 ≤ hScale (dyScale j) Z + f j := by
    rw [q1b_hScale_binary_phase j hZ,hlen]
    have hp := phase_third_pow k j ((mem_range.1 hj).trans_le hd)
    rw [← one_div_pow] at hp
    have hs := pow_le_pow_left₀ (abs_nonneg _) hp 2
    rw [sq_abs,show (1/2:ℝ)^(j+1)=(1/2)*(1/2)^j from pow_succ' _ _] at hs
    have hb : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hh : ((1/2:ℝ)*(1/2)^j)^2 ≤ (1/2:ℝ)*(1/2)^j := by
      have h₀ : 0 ≤ (1/2:ℝ)*(1/2)^j := by positivity
      have h₁ : (1/2:ℝ)*(1/2)^j ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_left hb (show 0≤(1/2:ℝ) by norm_num)
        linarith only [hm]
      nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
    unfold gS f
    nlinarith only [hs,hh]
  have h := sum_le_sum fun j (hj : j ∈ range d) => hpoint j hj
  rw [sum_add_distrib] at h
  simp only [sum_const,card_range,nsmul_eq_mul] at h
  linarith only [h,hsum]

private lemma history_drop (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (a M : ℕ) :
    (xs (a+M)).drop M = xs a := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [← Nat.add_assoc,hx]
    exact ih

private lemma history_from (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (hg : ∀ i, IsStep B2 (xs i) (x i))
    (a M : ℕ) : GreedyFrom B2 (xs a) (xs (a+M)) := by
  induction M with
  | zero => simpa using (GreedyFrom.base : GreedyFrom B2 (xs a) (xs a))
  | succ M ih => rw [← Nat.add_assoc,hx]; exact ih.step (hg (a+M))

private lemma binary_drop {A : List ℝ} (hA : GreedyFrom B2 [] A) (r : ℕ) :
    GreedyFrom B2 [] (A.drop r) := by
  induction hA generalizing r with
  | base => simpa using (GreedyFrom.base : GreedyFrom B2 [] [])
  | step h hs ih =>
    cases r with
    | zero => exact h.step hs
    | succ r => exact ih r

private lemma box_neg (P : ℝ → ℝ) (h : ℝ) : q1bBoxEnergy (-P) h = q1bBoxEnergy P h := by
  unfold q1bBoxEnergy
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [q1bBoxSlope,Pi.neg_apply]
  ring

private lemma matched_third_box {init A G Z : List ℝ} {k d : ℕ} {δ : ℝ}
    (hA : GreedyFrom B2 init A) (hG : GreedyFrom B2 A (G++A))
    (hZ : GreedyFrom B2 [] Z) (hZlen : Z.length=2^k)
    (hδ₀ : 0 ≤ δ) (hδ : δ < 1/4)
    (hm : List.Forall₂ (fun y z : ℝ => ∃ r : ℤ, |y-z-(r:ℝ)| ≤ δ/(2:ℝ)^k) G Z)
    (hd : d ≤ k) :
    (d:ℝ)/18-1-2*(23+2*(init.length:ℝ))*Real.sqrt ((d:ℝ)/18) ≤
      q1bBoxEnergy (pot B2 ((G.drop (2^k-2^k/3))++A)) (1/2^d) := by
  let r := 2^k-2^k/3
  let G' := G.drop r
  let Z' := Z.drop r
  let w : ℝ := 1/2^d
  let D : ℝ → ℝ := fun t => pot B2 G' t-pot B2 Z' t
  let S := q1bBoxEnergy (pot B2 (G'++A)) w
  let R := q1bBoxEnergy (pot B2 Z') w
  let C : ℝ := 23+2*(init.length:ℝ)
  have hw : 0 < w := by dsimp [w]; positivity
  have hZ' : GreedyFrom B2 [] Z' := binary_drop hZ r
  have hZ'len : Z'.length=2^k/3 := by
    dsimp only [Z',r]
    rw [List.length_drop,hZlen]
    omega
  have hRlo : (d:ℝ)/18-1 ≤ R := binary_third_box hZ' hZ'len hd
  have hRhi : R ≤ (d:ℝ)/18 := q1b_binary_box_le hZ' d
  have hAbox := q1b_matched_old_box hA hG hZ hZlen hδ hm hd
  have hGD (t : ℝ) : |Kp G' t-Kp Z' t|≤5/4 :=
    (q1b_Kp_approx_binary_fragment hZ' (by rw [hZ'len]; omega) hδ₀ hδ
      (List.forall₂_drop r hm) t).trans (by linarith only [hδ])
  have hD : Real.sqrt (q1bBoxEnergy D w) ≤ 2 :=
    (Real.sqrt_le_iff).2 ⟨by norm_num,
      (q1b_box_energy_of_Kp_difference G' Z' hw (by norm_num) hGD).trans (by norm_num)⟩
  have hAcont : Continuous (pot B2 A) := pot_continuous B2_continuous _
  have hFull : Continuous (pot B2 (G'++A)) := pot_continuous B2_continuous _
  have hDcont : Continuous D := (pot_continuous B2_continuous _).sub
    (pot_continuous B2_continuous _)
  have hid : pot B2 Z' = (pot B2 (G'++A)+(-pot B2 A))+(-D) := by
    funext t
    simp only [pot,List.map_append,List.sum_append,Pi.add_apply,Pi.neg_apply,D]
    ring
  have h₁ := q1b_box_sqrt_add (Q := -pot B2 A) hFull hAcont.neg w
  rw [box_neg] at h₁
  have h₂ := q1b_box_sqrt_add (P := pot B2 (G'++A)+(-pot B2 A)) (Q := -D)
    (hFull.add hAcont.neg) hDcont.neg w
  rw [← hid,box_neg] at h₂
  change Real.sqrt R ≤ _ at h₂
  change Real.sqrt S + _ ≥ _ at h₁
  have hnorm : Real.sqrt R ≤ Real.sqrt S+C := by
    dsimp only [C]
    linarith only [h₁,h₂,hAbox,hD]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hRn := q1b_box_energy_nonneg (pot B2 Z') w
  have hSn := q1b_box_energy_nonneg (pot B2 (G'++A)) w
  have hsR := Real.sq_sqrt hRn
  have hsS := Real.sq_sqrt hSn
  have hdiff : R ≤ S+2*C*Real.sqrt R := by
    by_cases h : Real.sqrt S ≤ Real.sqrt R
    · have hprod := mul_le_mul (show Real.sqrt R-Real.sqrt S ≤ C by linarith only [hnorm])
        (show Real.sqrt R+Real.sqrt S ≤ 2*Real.sqrt R by linarith only [h])
        (by positivity) hC
      nlinarith only [hprod,hsR,hsS]
    · have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg R) (le_of_not_ge h) 2
      rw [hsR,hsS] at hsq
      nlinarith only [hsq,mul_nonneg hC (Real.sqrt_nonneg R)]
  have hbound := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRhi)
    (show 0≤2*C by positivity)
  change (d:ℝ)/18-1-2*C*Real.sqrt ((d:ℝ)/18) ≤ S
  linarith only [hRlo,hdiff,hbound]

private lemma matched_time_shift (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (hg : ∀ i, IsStep B2 (xs i) (x i))
    {n k d : ℕ} (hm : q1bSharpMatched (xs 0).length (xs n) (2^k)) (hd : d ≤ k) :
    ∃ a ≤ n, n ≤ 6*a+6 ∧ n-a ≤ 2*2^k ∧
      (d:ℝ)/18-1-2*(23+2*((xs 0).length:ℝ))*Real.sqrt ((d:ℝ)/18) ≤
        q1bBoxEnergy (pot B2 (xs a)) (1/2^d) := by
  obtain ⟨_,hsize,δ,hδ₀,hδ,Z,_T,hZ,_hT,hG,_⟩ := hm
  let H : ℕ := 2^k
  let r := (xs n).length%H
  let a₀ := n-(r+H)
  let a := a₀+H/3
  let G := ((xs n).drop r).take H
  let A := ((xs n).drop r).drop H
  change (xs 0).length+H+r ≤ (xs n).length at hsize
  have hlen := q1b_sharp_length xs x hx n
  have hcut : r+H ≤ n := by omega
  have hsum : a₀+H+r=n := by dsimp only [a₀]; omega
  have hb : H/3≤H := Nat.div_le_self _ _
  have ha : a≤n := by dsimp only [a]; omega
  have hH : 0 < H := by dsimp [H]; positivity
  have hr : r < H := Nat.mod_lt _ hH
  have hph : (xs n).drop r = xs (a₀+H) := by
    rw [← hsum]
    exact history_drop xs x hx _ _
  have hpo : A=xs a₀ := by
    dsimp only [A]
    rw [hph]
    exact history_drop xs x hx _ _
  have hGA : G++A = (xs n).drop r := List.take_append_drop _ _
  have hstep : GreedyFrom B2 A (G++A) := by
    rw [hGA,hpo,hph]
    exact history_from xs x hx hg _ _
  have hold : GreedyFrom B2 (xs 0) A := by
    rw [hpo]
    simpa using history_from xs x hx hg 0 a₀
  have hGlen : G.length=H := by
    dsimp only [G]
    rw [List.length_take,List.length_drop,min_eq_left (by omega)]
  have hZlen : Z.length=2^k := hG.length_eq.symm.trans hGlen
  have ha₁ : (G.drop (H-H/3))++A=xs a := by
    have ht : H-H/3 ≤ G.length := by rw [hGlen]; omega
    rw [← List.drop_append_of_le_length ht,hGA,hph]
    rw [show a₀+H=a+(H-H/3) by dsimp only [a]; omega]
    exact history_drop xs x hx _ _
  have hmatch : List.Forall₂ (fun y z : ℝ => ∃ s : ℤ, |y-z-(s:ℝ)| ≤ δ/(2:ℝ)^k) G Z := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hG
  have hlo := matched_third_box hold hstep hZ hZlen hδ₀ hδ hmatch hd
  change _ ≤ q1bBoxEnergy (pot B2 (G.drop (H-H/3)++A)) (1/2^d) at hlo
  rw [ha₁] at hlo
  refine ⟨a,ha,?_,?_,hlo⟩
  · dsimp only [a]
    omega
  · dsimp only [a]
    omega

private noncomputable def scaleTail (A : List ℝ) (d : ℕ) : ℝ :=
  ∑' j, hScale (dyScale (j+d)) A

private lemma scaleTail_summable (A : List ℝ) (d : ℕ) :
    Summable fun j => hScale (dyScale (j+d)) A :=
  (summable_nat_add_iff d).2 (scale_identity A).summable

private lemma box_add_tail (A : List ℝ) (d : ℕ) :
    q1bBoxEnergy (pot B2 A) (1/2^d) + scaleTail A d = energy A := by
  rw [q1b_physical_box_prefix]
  have h := (scale_identity A).summable.sum_add_tsum_nat_add d
  rw [(scale_identity A).tsum_eq,energyF_B2] at h
  exact h

private lemma temporal_tail_le (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (hg : ∀ i, IsStep B2 (xs i) (x i))
    (a M d : ℕ) :
    scaleTail (xs (a+M)) d ≤ scaleTail (xs a) d +
      (M:ℝ)*(7/3+((xs 0).length:ℝ))*(1/2:ℝ)^d := by
  have hr (i : ℕ) : GreedyFrom B2 (xs 0) (xs i) := by
    induction i with
    | zero => exact .base
    | succ i ih => rw [hx]; exact ih.step (hg i)
  let C : ℝ := (M:ℝ)*(7/3+((xs 0).length:ℝ))*(1/2:ℝ)^d/2
  have hpoint (j : ℕ) : hScale (dyScale (j+d)) (xs (a+M)) ≤
      hScale (dyScale (j+d)) (xs a)+C*(1/2:ℝ)^j := by
    let N : ℕ := 2^(j+d+1)
    have hN : 2 ≤ N := Nat.le_self_pow (by omega) 2
    have h := q1b_hScale_window_upper xs x hx hr a M hN
    dsimp only at h
    rw [← q1b_sharp_dyScale_reciprocal] at h
    have hq := mul_nonneg (show 0≤(M:ℝ) by positivity) (sq_nonneg (dyScale (j+d)))
    rw [q1b_sharp_dyScale_geometric j d] at h hq ⊢
    dsimp only [C]
    linarith only [h,hq]
  have h := (scaleTail_summable (xs (a+M)) d).tsum_le_tsum hpoint
    ((scaleTail_summable (xs a) d).add (summable_geometric_two.mul_left C))
  rw [Summable.tsum_add (scaleTail_summable (xs a) d) (summable_geometric_two.mul_left C),
    tsum_mul_left,tsum_geometric_two] at h
  unfold scaleTail
  dsimp only [C] at h
  linarith only [h]

private lemma uncovered_le_tail (m : ℕ) (ys : List ℝ) :
    let p := q1bSharpPairs ys.length
    let u := q1bSharpCoveredCount ys.length (q1bSharpMatchedLength m ys)
    let d := q1bSharpDepth ys.length+2*u
    q1bSharpUncoveredExcess m ys+((p-u:ℕ):ℝ)/9 ≤ scaleTail ys d := by
  dsimp only
  let p := q1bSharpPairs ys.length
  let u := q1bSharpCoveredCount ys.length (q1bSharpMatchedLength m ys)
  let L := q1bSharpDepth ys.length
  let d := L+2*u
  let r := p-u
  let f := fun i => hScale (dyScale i) ys
  change (∑ i ∈ range r, (q1bSharpPair ys (L+2*(u+i))-1/9))+(r:ℝ)/9 ≤ scaleTail ys d
  rw [sum_sub_distrib]
  simp only [sum_const,card_range,nsmul_eq_mul]
  have hsum := (scaleTail_summable ys d).sum_le_tsum (range (2*r))
    (fun i _ => q1b_sharp_hScale_nonneg ys (dyScale (i+d)))
  change (∑ i ∈ range (2*r), f (i+d)) ≤ scaleTail ys d at hsum
  simp_rw [Nat.add_comm _ d] at hsum
  rw [q1b_sharp_pair_sum f d r] at hsum
  have he (i : ℕ) :
      q1bSharpPair ys (L+2*(u+i)) = f (d+2*i)+f (d+2*i+1) := by
    simp only [q1bSharpPair,f,d,Nat.mul_add,Nat.add_assoc]
  simp_rw [he]
  linarith only [hsum]

/-- A matched block supplies near-extremal coarse energy at an earlier time.
The fine-scale excess at the terminal is bounded by that time's total energy
with an error of order the square root of the number of octaves. -/
theorem q1b_uncovered_le_shifted_energy (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (hg : ∀ i, IsStep B2 (xs i) (x i)) (n : ℕ)
    (hopen : q1bSharpCoveredCount (xs n).length
      (q1bSharpMatchedLength (xs 0).length (xs n)) < q1bSharpPairs (xs n).length) :
    ∃ a ≤ n, n ≤ 6*a+6 ∧
      q1bSharpUncoveredExcess (xs 0).length (xs n) ≤
        energy (xs a) - (Nat.log 2 (xs n).length:ℝ)/18 +
          (60+8*((xs 0).length:ℝ))*((q1bSharpDepth (xs n).length:ℝ)+1) := by
  let m := (xs 0).length
  let N := (xs n).length
  let J := Nat.log 2 N
  let L := q1bSharpDepth N
  let p := q1bSharpPairs N
  let H := q1bSharpMatchedLength m (xs n)
  let u := q1bSharpCoveredCount N H
  let d := L+2*u
  let U := q1bSharpUncoveredExcess m (xs n)
  change u < p at hopen
  change ∃ a ≤ n, n ≤ 6*a+6 ∧ U ≤ energy (xs a)-(J:ℝ)/18+(60+8*(m:ℝ))*((L:ℝ)+1)
  have hcut₁ : L+2*p ≤ J := (q1b_sharp_cutoff_arithmetic N).1
  have hcut₂ : J ≤ L+2*p+L+1 := by
    have h := (q1b_sharp_cutoff_arithmetic N).2
    omega
  have hcutR : (J:ℝ) ≤ (L:ℝ)+2*(p:ℝ)+(L:ℝ)+1 := by exact_mod_cast hcut₂
  have hL : 0 ≤ (L:ℝ) := by positivity
  have hm : 0 ≤ (m:ℝ) := by positivity
  by_cases hu : u=0
  · refine ⟨n,le_rfl,by omega,?_⟩
    have hsplit := q1b_sharp_strip_excess_split m (xs n)
    change q1bSharpStrip (xs n)-(p:ℝ)/9 =
      ((∑ i ∈ range u, q1bSharpPair (xs n) (L+2*i))-(u:ℝ)/9)+U at hsplit
    simp only [hu,range_zero,sum_empty,Nat.cast_zero,zero_div,sub_zero,zero_add] at hsplit
    have hs := q1b_sharp_strip_le_energy (xs n)
    nlinarith only [hs,hsplit,hcutR,hL,hm,mul_nonneg hL hm]
  · have hH : H≠0 := by
      intro h
      apply hu
      simp [u,q1bSharpCoveredCount,h]
    have hMatch := q1b_matched_length_spec m (xs n) hH
    obtain ⟨k,hk⟩ := hMatch.1
    change H=2^k at hk
    have hlog : Nat.log 2 H=k := by rw [hk,Nat.log_pow (by decide)]
    have hcount : u=(k-L)/2 := by
      have ht : u=min p ((k-L)/2) := by
        change min p ((Nat.log 2 H-L)/2)=min p ((k-L)/2)
        rw [hlog]
      omega
    have hdk : d≤k := by dsimp only [d]; omega
    have hkd : k≤d+1 := by dsimp only [d]; omega
    have hdJ : d≤J := by dsimp only [d]; omega
    have hMatch' : q1bSharpMatched (xs 0).length (xs n) (2^k) := by
      change q1bSharpMatched m (xs n) H at hMatch
      exact hk ▸ hMatch
    obtain ⟨a,han,hn6,hM,hbox⟩ := matched_time_shift xs x hx hg hMatch' hdk
    refine ⟨a,han,hn6,?_⟩
    have hroot : Real.sqrt ((d:ℝ)/18) ≤ (L:ℝ)+1 := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity,?_⟩
      have hh := (Nat.lt_succ_sqrt' J).le
      have hhc : (d:ℝ) ≤ ((L:ℝ)+1)^2 := by exact_mod_cast (hdJ.trans hh)
      linarith only [hhc,Nat.cast_nonneg (α := ℝ) d]
    have hMpow : ((n-a:ℕ):ℝ) ≤ 4*(2:ℝ)^d := by
      have hp := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hkd
      have hq := hM.trans (Nat.mul_le_mul_left 2 hp)
      rw [pow_succ] at hq
      exact_mod_cast (show n-a≤4*2^d by omega)
    have hMgeom : ((n-a:ℕ):ℝ)*(1/2:ℝ)^d ≤ 4 := by
      rw [one_div_pow,mul_one_div,div_le_iff₀ (by positivity)]
      exact hMpow
    have ht := temporal_tail_le xs x hx hg a (n-a) d
    rw [Nat.add_sub_of_le han] at ht
    change scaleTail (xs n) d ≤ scaleTail (xs a) d +
      ((n-a:ℕ):ℝ)*(7/3+(m:ℝ))*(1/2:ℝ)^d at ht
    have htw : scaleTail (xs n) d ≤ scaleTail (xs a) d+4*(7/3+(m:ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hMgeom (show 0≤7/3+(m:ℝ) by positivity)
      nlinarith only [ht,hmul]
    have hE := box_add_tail (xs a) d
    have hU := uncovered_le_tail m (xs n)
    change U+((p-u:ℕ):ℝ)/9 ≤ scaleTail (xs n) d at hU
    have hdR : (d:ℝ)=(L:ℝ)+2*(u:ℝ) := by simp [d]
    have hup : u≤p := hopen.le
    rw [Nat.cast_sub hup] at hU
    change (d:ℝ)/18-1-2*(23+2*(m:ℝ))*Real.sqrt ((d:ℝ)/18) ≤ _ at hbox
    have hroot' := mul_le_mul_of_nonneg_left hroot
      (show 0≤2*(23+2*(m:ℝ)) by positivity)
    nlinarith only [hU,htw,hE,hbox,hroot',hcutR,hdR,hL,hm]

private lemma logb_le_floor_add_one {a : ℕ} (ha : 0 < a) :
    Real.logb 2 (a:ℝ) ≤ (Nat.log 2 a:ℝ)+1 := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by exact_mod_cast ha : 0 < (a:ℝ))
    (by exact_mod_cast (Nat.lt_pow_succ_log_self (b := 2) (by decide) a).le :
      (a:ℝ) ≤ (2:ℝ)^(Nat.log 2 a+1))
  simpa only [Real.logb_pow,Real.logb_self_eq_one (show (1:ℝ)<2 by norm_num),
    mul_one,Nat.cast_add,Nat.cast_one] using h

/-- A sharp total-energy bound at all late times implies the uncovered
paired budget, even if the covered phase at the original terminal is low. -/
theorem q1b_M2_of_sharp_eventually (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (hg : ∀ i, IsStep B2 (xs i) (x i))
    (hsharp : ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      energy (xs n) ≤ (1/18+ε)*Real.logb 2 ((xs n).length:ℝ)) :
    Q1bM2 xs := by
  intro ε hε
  let c : ℝ := 1/18+ε/2
  let C : ℝ := 60+8*((xs 0).length:ℝ)
  have hc : 0≤c := by dsimp [c]; positivity
  obtain ⟨b,hb⟩ := eventually_atTop.1 (hsharp (ε/2) (by positivity))
  filter_upwards [(eventually_ge_atTop (6*(b+1)+6) : ∀ᶠ n : ℕ in atTop, 6*(b+1)+6≤n),
    q1b_sharp_nat_sqrt_error xs x hx (C+c) (by dsimp [C,c]; positivity)
      (show 0<ε/2 by positivity)] with n hn he
  let m := (xs 0).length
  let p := q1bSharpPairs (xs n).length
  let u := q1bSharpCoveredCount (xs n).length (q1bSharpMatchedLength m (xs n))
  have hup : u≤p := min_le_left _ _
  by_cases hp : u=p
  · change (∑ i ∈ range (p-u), _) ≤ _
    rw [hp,Nat.sub_self,range_zero,sum_empty]
    positivity
  · obtain ⟨a,han,hn6,hU⟩ := q1b_uncovered_le_shifted_energy xs x hx hg n
      (lt_of_le_of_ne hup hp)
    have hab : b≤a := by omega
    have ha₀ : 0<(xs a).length := by rw [q1b_sharp_length xs x hx]; omega
    have hlen : (xs a).length≤(xs n).length := by
      rw [q1b_sharp_length xs x hx a,q1b_sharp_length xs x hx n]
      omega
    have hra := hb a hab
    change energy (xs a) ≤ c*Real.logb 2 ((xs a).length:ℝ) at hra
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (by exact_mod_cast ha₀ : 0<((xs a).length:ℝ))
      (by exact_mod_cast hlen : ((xs a).length:ℝ)≤((xs n).length:ℝ))
    have hlog' := hlog.trans (logb_le_floor_add_one (ha₀.trans_le hlen))
    have hmul := mul_le_mul_of_nonneg_left hlog' hc
    have he' : C*((q1bSharpDepth (xs n).length:ℝ)+1)+c ≤
        (ε/2)*(Nat.log 2 (xs n).length:ℝ) := by
      have hh := mul_nonneg hc (Nat.cast_nonneg (α := ℝ) (q1bSharpDepth (xs n).length))
      nlinarith only [he,hh]
    change _ ≤ energy (xs a)-(Nat.log 2 (xs n).length:ℝ)/18 +
      C*((q1bSharpDepth (xs n).length:ℝ)+1) at hU
    dsimp only [c] at hmul hra he'
    nlinarith only [hU,hra,hmul,he']

/-- The uncovered budget and the sharp all-time energy bound are equivalent. -/
theorem q1b_M2_iff_sharp_eventually (xs : ℕ → List ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, xs (i+1)=x i::xs i) (hg : ∀ i, IsStep B2 (xs i) (x i)) :
    Q1bM2 xs ↔ ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      energy (xs n) ≤ (1/18+ε)*Real.logb 2 ((xs n).length:ℝ) :=
  ⟨q1b_sharp_eventually_of_M2 xs x hx hg,q1b_M2_of_sharp_eventually xs x hx hg⟩

end GreedyDiscrepancy.Circle

#print axioms GreedyDiscrepancy.Circle.q1b_uncovered_le_shifted_energy
#print axioms GreedyDiscrepancy.Circle.q1b_M2_iff_sharp_eventually
