import GreedyDiscrepancy.ConstQ1bReverse

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

private lemma arc_saw_double (x : ℝ) :
    saw x+saw (x+1/2)=saw (2*x) := by
  let r := Int.fract x
  have hr₀ : 0≤r := Int.fract_nonneg _
  have hr₁ : r<1 := Int.fract_lt_one _
  have hfloor : x=r+(⌊x⌋:ℤ) := (Int.fract_add_floor x).symm
  have hh : Int.fract (x+1/2)=Int.fract (r+1/2) := by
    rw [show x+1/2=r+1/2+(⌊x⌋:ℤ) by linarith only [hfloor],Int.fract_add_intCast]
  have hd : Int.fract (2*x)=Int.fract (2*r) := by
    rw [show 2*x=2*r+((2*⌊x⌋:ℤ):ℝ) by push_cast; linarith only [hfloor],
      Int.fract_add_intCast]
  unfold saw
  rw [hh,hd]
  change 1/2-r +(1/2-Int.fract (r+1/2))=1/2-Int.fract (2*r)
  rcases lt_or_ge r (1/2) with h | h
  · rw [Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩,
      Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
    ring
  · have hf (u : ℝ) (hu : 1≤u ∧ u<2) : Int.fract u=u-1 := by
      calc
        Int.fract u = Int.fract (u-1+1) := congrArg Int.fract (by ring)
        _ = u-1 := by
          rw [Int.fract_add_one]
          exact Int.fract_eq_self.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
    rw [hf (r+1/2) ⟨by linarith,by linarith⟩,hf (2*r) ⟨by linarith,by linarith⟩]
    ring

lemma Q1bLift.Kp_eq {xs ys : List ℝ} (h : Q1bLift xs ys) (t : ℝ) :
    Kp xs t=Kp ys (2*t) := by
  induction h with
  | nil => simp [Kp]
  | @pair xs ys a b h hf ih =>
    have hfloor := Int.fract_add_floor (b-a)
    rw [hf] at hfloor
    have hshift : saw (t-b)=saw (t-a+1/2) := by
      rw [show t-b=t-a+1/2+((-⌊b-a⌋-1:ℤ):ℝ) by push_cast; linarith only [hfloor],
        saw_add_int]
    simp only [Kp_eq_saw,List.map_cons,List.sum_cons] at ih ⊢
    rw [hshift,←show 2*(t-a)=2*t-2*a by ring,←arc_saw_double,ih]
    ring

private lemma arc_binary_pair_or_extra {xs : List ℝ} (hx : GreedyFrom B2 [] xs) :
    (∃ ys, GreedyFrom B2 [] ys ∧ Q1bLift xs ys) ∨
    (∃ a zs ys, xs=a::zs ∧ GreedyFrom B2 [] ys ∧ Q1bLift zs ys ∧ IsStep B2 zs a) := by
  induction hx with
  | base => exact Or.inl ⟨[], .base, .nil⟩
  | @step xs a _ ha ih =>
    rcases ih with ⟨ys,hy,hp⟩ | ⟨b,zs,ys,rfl,hy,hp,hb⟩
    · exact Or.inr ⟨a,xs,ys,rfl,hy,hp,ha⟩
    · exact Or.inl ⟨_,hy.step ((hp.step_iff _).1 hb),hp.next_pair hb ha⟩

private lemma arc_binary_even_lift {xs : List ℝ} (h : GreedyFrom B2 [] xs) (he : Even xs.length) :
    ∃ ys, GreedyFrom B2 [] ys ∧ Q1bLift xs ys := by
  rcases arc_binary_pair_or_extra h with hh | ⟨a,zs,ys,rfl,_,hp,_⟩
  · exact hh
  · obtain ⟨k,hk⟩ := he
    simp only [List.length_cons,hp.length_eq] at hk
    omega

/-- A binary prefix whose size is a multiple of a dyadic denominator has
discrepancy periodic with the corresponding dyadic period. -/
theorem q1b_binary_Kp_dyadic_period (j : ℕ) {xs : List ℝ}
    (hx : GreedyFrom B2 [] xs) (hn : 2^j ∣ xs.length) (a : ℝ) :
    Kp xs (a+1/(2:ℝ)^j)=Kp xs a := by
  induction j generalizing xs a with
  | zero =>
    simp only [pow_zero,div_one,Kp_eq_saw]
    have hh (y : ℝ) : saw (a+1-y)=saw (a-y) := by
      rw [show a+1-y=a-y+((1:ℤ):ℝ) by norm_num; ring,saw_add_int]
    simp only [hh]
  | succ j ih =>
    obtain ⟨k,hk⟩ := hn
    rw [pow_succ',mul_assoc] at hk
    obtain ⟨ys,hy,hl⟩ := arc_binary_even_lift hx ⟨2^j*k,by omega⟩
    have hd : 2^j ∣ ys.length := ⟨k,by have H := hl.length_eq; omega⟩
    rw [hl.Kp_eq,hl.Kp_eq,show 2*(a+1/(2:ℝ)^(j+1))=2*a+1/(2:ℝ)^j by
      rw [pow_succ']; field_simp]
    exact ih hy hd _

private lemma count_cons_mono (xs : List ℝ) (x a l : ℝ) :
    arcCount xs a l≤arcCount (x::xs) a l := by
  simp only [arcCount,List.countP_cons]
  split <;> omega

private lemma count_mono_of_greedyFrom {ys zs : List ℝ} (h : GreedyFrom B2 ys zs) (a l : ℝ) :
    arcCount ys a l≤arcCount zs a l := by
  induction h with
  | base => exact le_rfl
  | @step xs x hxs _ ih => exact ih.trans (count_cons_mono xs x a l)

private lemma arc_binary_prefix_length {xs : List ℝ} (h : GreedyFrom B2 [] xs)
    {n : ℕ} (hn : n≤xs.length) :
    ∃ ys, GreedyFrom B2 [] ys ∧ ys.length=n ∧ ∀ a l, arcCount ys a l≤arcCount xs a l := by
  induction h with
  | base =>
    have hh : n=0 := by simpa using hn
    exact ⟨[],.base,by simp [hh],fun _ _ => le_rfl⟩
  | @step xs x hxs hx ih =>
    by_cases he : n≤xs.length
    · obtain ⟨ys,hy,hylen,hh⟩ := ih he
      exact ⟨ys,hy,hylen,fun a l => (hh a l).trans (count_cons_mono xs x a l)⟩
    · exact ⟨x::xs,hxs.step hx,by simp only [List.length_cons] at *; omega,fun _ _ => le_rfl⟩

private lemma greedy_extend_binary {ys zs : List ℝ} (hy : GreedyFrom B2 [] ys)
    (hz : GreedyFrom B2 ys zs) : GreedyFrom B2 [] zs := by
  induction hz with
  | base => exact hy
  | step _ hx ih => exact ih.step hx

/-- Every arc of dyadic length (2^{-j}) has count mismatch at most one on
a binary greedy path, independently of the arc's start and of all ties. -/
theorem q1b_binary_arc_imbalance {xs : List ℝ} (hxs : GreedyFrom B2 [] xs)
    {j : ℕ} (hj : 0<j) (a : ℝ) :
    |(arcCount xs a (1/(2:ℝ)^j):ℝ)-(xs.length:ℝ)/(2:ℝ)^j|≤1 := by
  let N : ℕ := 2^j
  let q := xs.length / N
  have hN : 0<N := by positivity
  have hNgt : (1:ℝ)<2^j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [pow_succ']
    have h : (1:ℝ)≤2^k := one_le_pow₀ (by norm_num)
    linarith only [h]
  have hlow : q*N≤xs.length := Nat.div_mul_le_self _ _
  have hupp : xs.length≤(q+1)*N := by
    have hh : xs.length%N<N := Nat.mod_lt _ hN
    have he : xs.length%N+q*N=xs.length := by simpa only [q,mul_comm] using Nat.mod_add_div xs.length N
    rw [add_mul,one_mul]
    omega
  obtain ⟨ys,hy,hylen,hycnt⟩ := arc_binary_prefix_length hxs hlow
  obtain ⟨zs,hz,hzlen⟩ := exists_greedyFrom B2_kernel B2_continuous xs ((q+1)*N-xs.length)
  have hzlen' : zs.length=(q+1)*N := by omega
  have hcount (ws : List ℝ) (hw : GreedyFrom B2 [] ws) (k : ℕ) (hk : ws.length=k*N) :
      (arcCount ws a (1/(2:ℝ)^j):ℝ)=(k:ℝ) := by
    have hdiv : 2^j∣ws.length := ⟨k,by rw [hk,mul_comm]⟩
    have hper := q1b_binary_Kp_dyadic_period j hw hdiv a
    have hK := Kp_arc ws a (1/(2:ℝ)^j) (by positivity) (by
      exact (div_lt_one (by positivity)).2 hNgt)
    rw [hper,sub_self,hk,Nat.cast_mul] at hK
    have hcast : (N:ℝ)=2^j := by simp [N]
    rw [hcast,mul_assoc,mul_one_div,div_self (by positivity : (2:ℝ)^j≠0),mul_one] at hK
    linarith only [hK]
  have hL := hcount ys hy q hylen
  have hU := hcount zs (greedy_extend_binary hxs hz) (q+1) hzlen'
  have hCL : (arcCount ys a (1/(2:ℝ)^j):ℝ)≤(arcCount xs a (1/(2:ℝ)^j):ℝ) := by
    exact_mod_cast hycnt a (1/(2:ℝ)^j)
  have hCU : (arcCount xs a (1/(2:ℝ)^j):ℝ)≤(arcCount zs a (1/(2:ℝ)^j):ℝ) := by
    exact_mod_cast count_mono_of_greedyFrom hz a (1/(2:ℝ)^j)
  have hmL : (q:ℝ)≤(xs.length:ℝ)/(2:ℝ)^j := by
    apply (le_div_iff₀ (by positivity)).2
    have hh : (q:ℝ)*(N:ℝ)≤xs.length := by exact_mod_cast hlow
    simpa [N] using hh
  have hmU : (xs.length:ℝ)/(2:ℝ)^j≤(q:ℝ)+1 := by
    apply (div_le_iff₀ (by positivity)).2
    have hh : (xs.length:ℝ)≤((q:ℝ)+1)*(N:ℝ) := by exact_mod_cast hupp
    simpa [N] using hh
  rw [Nat.cast_add,Nat.cast_one] at hU
  exact abs_le.mpr ⟨by linarith only [hL,hCL,hmU],by linarith only [hU,hCU,hmL]⟩

private lemma Kp_arc_residues (xs : List ℝ) (t : ℝ) :
    Kp (xs.map Int.fract) t=Kp xs t := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [Kp,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,show t-Int.fract a=(t-a)+(⌊a⌋:ℝ) by linarith only [Int.fract_add_floor a],
      Int.fract_add_intCast]

/-- The binary arc estimate passes to binary-aligned seeds and all of their
greedy continuations. -/
theorem q1b_aligned_arc_imbalance {init xs : List ℝ} (ha : Q1bBinaryAligned init)
    (hx : GreedyFrom B2 init xs) {j : ℕ} (hj : 0<j) (a : ℝ) :
    |(arcCount xs a (1/(2:ℝ)^j):ℝ)-(xs.length:ℝ)/(2:ℝ)^j|≤1 := by
  obtain ⟨ys,hy,hp⟩ := ha.greedyFrom hx
  have hk (t : ℝ) : Kp xs t=Kp ys t := by
    rw [←Kp_arc_residues xs,←Kp_arc_residues ys]
    exact (hp.map _).sum_eq
  let l := 1/(2:ℝ)^j
  have hl : l<1 := by
    apply (div_lt_one (by positivity)).2
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [pow_succ']
    have h : (1:ℝ)≤2^k := one_le_pow₀ (by norm_num)
    linarith only [h]
  have hh := q1b_binary_arc_imbalance hy hj a
  have he (ws : List ℝ) : (ws.length:ℝ)/(2:ℝ)^j=(ws.length:ℝ)*l :=
    (mul_one_div _ _).symm
  rw [he ys,←Kp_arc ys a l (by positivity) hl] at hh
  rw [he xs,←Kp_arc xs a l (by positivity) hl,hk,hk]
  exact hh

/-- Joining dyadic cells bounds the mismatch on every fixed dyadic length
for a binary-aligned seed. -/
theorem q1b_aligned_dyadic_arc_imbalance {init xs : List ℝ} (ha : Q1bBinaryAligned init)
    (hx : GreedyFrom B2 init xs) {j : ℕ} (hj : 0<j) (a : ℝ) {p : ℕ} (hp : p<2^j) :
    |(arcCount xs a ((p:ℝ)/(2:ℝ)^j):ℝ)-(xs.length:ℝ)*((p:ℝ)/(2:ℝ)^j)|≤(p:ℝ) := by
  let l := 1/(2:ℝ)^j
  have hl : 0<l := by positivity
  have hl₁ : l<1 := by
    apply (div_lt_one (by positivity)).2
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [pow_succ']
    have h : (1:ℝ)≤2^k := one_le_pow₀ (by norm_num)
    linarith only [h]
  have hstep (x : ℝ) : |Kp xs (x+l)-Kp xs x|≤1 := by
    rw [Kp_arc xs x l hl.le hl₁,mul_one_div]
    exact q1b_aligned_arc_imbalance ha hx hj x
  have hsum (k : ℕ) : |Kp xs (a+(k:ℝ)*l)-Kp xs a|≤(k:ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
      calc
        _ ≤ |Kp xs (a+(k:ℝ)*l+l)-Kp xs (a+(k:ℝ)*l)|+
          |Kp xs (a+(k:ℝ)*l)-Kp xs a| := abs_sub_le _ _ _
        _ ≤ 1+(k:ℝ) := add_le_add (hstep _) ih
        _ = _ := add_comm _ _
  have hp' : (p:ℝ)<(2:ℝ)^j := by exact_mod_cast hp
  have hr : (p:ℝ)/(2:ℝ)^j<1 := (div_lt_one (by positivity)).2 hp'
  have h := hsum p
  dsimp only [l] at h
  rw [mul_one_div,Kp_arc xs a _ (by positivity) hr] at h
  exact h

private lemma zero_mem_lift {xs : List ℝ} (hx : 0∈xs) : 0∈q1bLiftList xs := by
  apply List.mem_flatMap.mpr
  exact ⟨0,hx,by simp⟩

private lemma lift_greedyFrom_zero {xs : List ℝ} (h : GreedyFrom B2 [0] xs) :
    GreedyFrom B2 [0] (q1bLiftList xs) := by
  induction h with
  | base =>
    have hs : IsStep B2 ([0]:List ℝ) (1/2) := by
      have h0 : IsStep B2 [] (0:ℝ) := by simp [IsStep,pot_nil]
      simpa using (q1b_lift_step (Q1bLift.nil) h0).2
    simpa [q1bLiftList] using GreedyFrom.base.step hs
  | @step xs a _ ha ih =>
    obtain ⟨hb,hc⟩ := q1b_lift_step (q1bLiftList_rel xs) ha
    exact (ih.step hb).step hc

/-- A bound on the value of the discrepancy at a seed site cannot hold
uniformly over the allowed binary prefixes, even with the fixed seed `[0]`. -/
theorem q1b_binary_old_site_slope_unbounded (k : ℕ) :
    ∃ xs, GreedyFrom B2 [0] xs ∧ 0∈xs ∧ Kp xs 0≤1/2-(k:ℝ)/4 := by
  induction k with
  | zero => exact ⟨[0],.base,by simp,by norm_num [Kp]⟩
  | succ k ih =>
    obtain ⟨xs,hx,hxz,hK⟩ := ih
    let ys := q1bLiftList (q1bLiftList xs)
    have hy : GreedyFrom B2 [0] ys := lift_greedyFrom_zero (lift_greedyFrom_zero hx)
    have hyz : 0∈ys := zero_mem_lift (zero_mem_lift hxz)
    obtain ⟨x,hh⟩ := exists_step B2_kernel B2_continuous xs
    let a := Int.fract x
    have hmin : IsStep B2 xs a := by
      have he : pot B2 xs x=pot B2 xs a := by
        rw [←(Int.fract_add_floor x),pot_int_shift B2_kernel]
      intro t
      rw [←he]
      exact hh t
    have ha : IsStep B2 ys (a/4) := by
      have h₁ := ((q1bLiftList_rel xs).step_iff (a/2)).2 (by
        simpa only [show 2*(a/2)=a by ring] using hmin)
      exact ((q1bLiftList_rel (q1bLiftList xs)).step_iff (a/4)).2 (by
        simpa only [show 2*(a/4)=a/2 by ring] using h₁)
    have h₀ : 0<a/4 := by
      have hnon := Int.fract_nonneg x
      by_contra h
      have he : a/4=0 := by dsimp [a] at *; linarith
      have hn : 0<(ys.length:ℝ) := by exact_mod_cast List.length_pos_of_mem hyz
      have hs := (b2_separation ha hyz).1
      rw [he,sub_zero,Int.fract_zero] at hs
      exact (not_le_of_gt (by positivity : 0<1/(2*(ys.length:ℝ)))) hs
    have h₁ : a/4<1/4 := by dsimp [a]; linarith only [Int.fract_lt_one x]
    have hf : saw (0-a/4)=a/4-1/2 := by
      have hEq : Int.fract (0-a/4)=Int.fract (0-a/4+1) := (Int.fract_add_one _).symm
      rw [saw,hEq,Int.fract_eq_self.mpr ⟨by linarith only [h₁],by linarith only [h₀]⟩]
      ring
    have hKy : Kp ys 0=Kp xs 0 := by
      dsimp only [ys]
      rw [(q1bLiftList_rel _).Kp_eq,(q1bLiftList_rel _).Kp_eq,mul_zero,mul_zero]
    refine ⟨a/4::ys,hy.step ha,List.mem_cons_of_mem _ hyz,?_⟩
    change saw (0-a/4)+Kp ys 0≤_
    rw [hf,hKy,Nat.cast_succ]
    linarith only [h₁,hK]

#print axioms q1b_binary_Kp_dyadic_period
#print axioms q1b_binary_arc_imbalance
#print axioms q1b_aligned_arc_imbalance
#print axioms q1b_aligned_dyadic_arc_imbalance
#print axioms q1b_binary_old_site_slope_unbounded

end GreedyDiscrepancy.Circle
