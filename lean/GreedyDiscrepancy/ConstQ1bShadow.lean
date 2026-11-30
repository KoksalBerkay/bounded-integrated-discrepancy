import GreedyDiscrepancy.EnergyDecayGrid
import Mathlib.Data.Nat.Log

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

private noncomputable def floorChange (a x z : ℝ) : ℤ := ⌊x-z⌋ - ⌊a-z⌋

private noncomputable def floorRemainder (a x z : ℝ) : ℝ :=
  (floorChange a x z : ℝ)^2 + (floorChange a x z : ℝ) -
    2*Int.fract (a-z)*(floorChange a x z : ℝ)

private lemma vertex_difference_formula (ys : List ℝ) (a x : ℝ) :
    pot B2 ys x - pot B2 ys a =
      -2*(x-a)*Kp ys a + (ys.length : ℝ)*(x-a)^2 -
      2*(x-a)*(((ys.map (floorChange a x)).sum : ℤ) : ℝ) +
      (ys.map (floorRemainder a x)).sum := by
  induction ys with
  | nil => simp [pot_nil, Kp]
  | cons y ys ih =>
    have hf : Int.fract (x-y) = Int.fract (a-y) + (x-a) - (floorChange a x y : ℝ) := by
      unfold floorChange
      rw [Int.cast_sub]
      simp only [Int.fract]
      ring
    have hb : B2 (x-y) - B2 (a-y) =
        -2*(x-a)*(1/2-Int.fract (a-y))+(x-a)^2 -
        2*(x-a)*(floorChange a x y : ℝ)+floorRemainder a x y := by
      unfold B2 floorRemainder
      rw [hf]
      ring
    simp only [pot_cons, Kp, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, Int.cast_add] at ih ⊢
    linear_combination ih + hb

private lemma grid_remainder_integral (ys : List ℝ) (a x : ℝ) (H : ℕ)
    (hgrid : ∀ y ∈ ys, ∃ l : ℤ, (H : ℝ)*(a-y) = l) :
    ∃ l : ℤ, (H : ℝ)*(ys.map (floorRemainder a x)).sum = l := by
  induction ys with
  | nil => exact ⟨0, by simp⟩
  | cons y ys ih =>
    obtain ⟨l,hl⟩ := hgrid y (by simp)
    obtain ⟨s,hs⟩ := ih fun z hz => hgrid z (List.mem_cons_of_mem _ hz)
    let r : ℤ := l - (H : ℤ)*⌊a-y⌋
    have hr : (H : ℝ)*Int.fract (a-y) = (r : ℝ) := by
      dsimp [r]
      push_cast
      unfold Int.fract
      linarith only [hl, mul_sub (H : ℝ) (a-y) (⌊a-y⌋ : ℝ)]
    let q : ℤ := floorChange a x y
    refine ⟨(H : ℤ)*(q^2+q)-2*r*q+s, ?_⟩
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
    rw [mul_add, hs]
    unfold floorRemainder
    change (H : ℝ)*((q : ℝ)^2 + (q : ℝ)-2*Int.fract (a-y)*(q : ℝ)) + (s : ℝ) = _
    linear_combination (-2*(q:ℝ))*hr

/-- On a reference whose points lie on an H-grid at a maximizing vertex, its
potential value at any point on the rank grid differs by a multiple of 1/(nH). -/
theorem binary_vertex_value_quantized (ys : List ℝ) (a x : ℝ) (H : ℕ)
    (ha : IsStep B2 ys a)
    (hgrid : ∀ y ∈ ys, ∃ l : ℤ, (H : ℝ)*(a-y) = l)
    (hrank : ∃ j : ℤ, (ys.length : ℝ)*(x-a)=j) :
    ∃ l : ℤ, (ys.length : ℝ)*H*(pot B2 ys x-pot B2 ys a)=l := by
  obtain ⟨j,hj⟩ := hrank
  obtain ⟨s,hs⟩ := grid_remainder_integral ys a x H hgrid
  let q : ℤ := (ys.map (floorChange a x)).sum
  refine ⟨(H : ℤ)*j^2-2*(H : ℤ)*j*q+(ys.length : ℤ)*s, ?_⟩
  rw [vertex_difference_formula, Kp_eq_zero_of_isStep ha]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
    Int.cast_ofNat]
  change (ys.length : ℝ)*H*(-2*(x-a)*0+(ys.length : ℝ)*(x-a)^2-
      2*(x-a)*(q : ℝ)+(ys.map (floorRemainder a x)).sum) = _
  linear_combination (H : ℝ)*((ys.length : ℝ)*(x-a)+(j:ℝ)-2*(q:ℝ))*hj +
    (ys.length : ℝ)*hs

private lemma greedyFrom_extend {f : ℝ → ℝ} {A B C : List ℝ}
    (hAB : GreedyFrom f A B) (hBC : GreedyFrom f B C) :
    GreedyFrom f A C ∧ ∀ t ∈ B, t ∈ C := by
  induction hBC with
  | base => exact ⟨hAB, fun _ h => h⟩
  | step _ hh ih => exact ⟨ih.1.step hh, fun t ht => List.mem_cons_of_mem _ (ih.2 t ht)⟩

private lemma binary_future_grid {ys : List ℝ} {a : ℝ} (ha : IsStep B2 ys a)
    (hy : GreedyFrom B2 [] ys) :
    ∃ H : ℕ, 0 < H ∧ H ≤ 2*(ys.length+1) ∧
      ∀ y ∈ ys, ∃ l : ℤ, (H : ℝ)*(a-y)=l := by
  let J := Nat.clog 2 (ys.length+1)
  let H := 2^J
  have hH : ys.length+1 ≤ H := Nat.le_pow_clog (by decide : 1 < 2) _
  have hH0 : 0 < H := by dsimp [H]; positivity
  have hHup : H ≤ 2*(ys.length+1) := by
    by_cases hn : 1 < ys.length+1
    · have hJ : 0 < J := Nat.clog_pos (by decide : 1 < 2) hn
      have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
      change 2^(J-1) < ys.length+1 at h
      dsimp only [H]
      conv_lhs => rw [show J=J-1+1 by omega,pow_succ]
      omega
    · have hn' : ys.length+1=1 := by omega
      dsimp [H,J]
      rw [hn', Nat.clog_one_right]
      norm_num
  obtain ⟨zs,hstep,hlen⟩ := exists_greedyFrom B2_kernel B2_continuous (a::ys) (H-(ys.length+1))
  simp only [List.length_cons] at hlen
  have hlen' : zs.length=2^J := by change zs.length=H; omega
  obtain ⟨hz, hmem⟩ := greedyFrom_extend (hy.step ha) hstep
  obtain ⟨_, c, hc⟩ := b2_fullDyadicGrid_of_greedyFrom_nil hz hlen'
  have ha' : Int.fract ((2:ℝ)^J*(a-c))=0 :=
    (hc a).mp ⟨a,hmem a (by simp),by simp⟩
  refine ⟨H,hH0,hHup,fun y hym => ?_⟩
  have hy' : Int.fract ((2:ℝ)^J*(y-c))=0 :=
    (hc y).mp ⟨y,hmem y (List.mem_cons_of_mem _ hym),by simp⟩
  obtain ⟨u,hu⟩ := Int.fract_eq_zero_iff.mp ha'
  obtain ⟨v,hv⟩ := Int.fract_eq_zero_iff.mp hy'
  refine ⟨u-v,?_⟩
  have hcH : (H : ℝ) = (2 : ℝ)^J := by dsimp only [H]; norm_cast
  rw [hcH]
  push_cast
  linarith only [hu,hv]

/-- An arbitrary list on the same vertex grid as a binary reference makes a valid
reference step whenever the oscillation of the potential perturbation is small. -/
theorem binary_shadow_step {xs ys : List ℝ} (hlen : xs.length = ys.length)
    (hn : 0 < ys.length)
    (hsum : ∃ j : ℤ, xs.sum - ys.sum = j)
    (hy : GreedyFrom B2 [] ys) {x : ℝ} (hx : IsStep B2 xs x)
    (hpert : ∀ u v, (pot B2 xs u-pot B2 ys u)-(pot B2 xs v-pot B2 ys v)
      < 1/(2*(ys.length : ℝ)*((ys.length : ℝ)+1))) :
    IsStep B2 ys x := by
  obtain ⟨a,ha⟩ := exists_step B2_kernel B2_continuous ys
  obtain ⟨H,hH0,hHup,hgrid⟩ := binary_future_grid ha hy
  obtain ⟨j,hj⟩ := b2_isStep_modular hx
  obtain ⟨k,hk⟩ := b2_isStep_modular ha
  obtain ⟨l,hl⟩ := hsum
  have hrank : ∃ r : ℤ, (ys.length : ℝ)*(x-a)=r := by
    refine ⟨j-k+l,?_⟩
    rw [hlen] at hj
    push_cast
    linarith only [hj,hk,hl,mul_sub (ys.length : ℝ) x a]
  obtain ⟨r,hr⟩ := binary_vertex_value_quantized ys a x H ha hgrid hrank
  have hn' : (0:ℝ)<ys.length := by exact_mod_cast hn
  have hH0' : (0:ℝ)<H := by exact_mod_cast hH0
  have hHup' : (H:ℝ)≤2*((ys.length:ℝ)+1) := by exact_mod_cast hHup
  have hlow : 0 ≤ pot B2 ys x-pot B2 ys a := by linarith only [ha x]
  have hup : pot B2 ys x-pot B2 ys a < 1/((ys.length:ℝ)*H) := by
    have hp := hpert a x
    have hh : 1/(2*(ys.length:ℝ)*((ys.length:ℝ)+1)) ≤ 1/((ys.length:ℝ)*H) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith only [mul_le_mul_of_nonneg_left hHup' hn'.le]
    linarith only [hp,hx a,hh]
  have hrl : (0:ℝ)≤r := by rw [← hr]; positivity
  have hru : (r:ℝ)<1 := by
    rw [← hr, mul_comm ((ys.length:ℝ)*H)]
    exact (lt_div_iff₀ (by positivity)).mp hup
  have hrl' : (0:ℤ)≤r := by exact_mod_cast hrl
  have hru' : r<1 := by exact_mod_cast hru
  have hzero : r=0 := by omega
  rw [hzero,Int.cast_zero] at hr
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left
    (ne_of_gt (by positivity : 0 < (ys.length:ℝ)*H)))
  intro u
  rw [heq]
  exact ha u

/-- Equal insertions preserve the perturbation and the grid alignment.
The terminal rank provides one tolerance that works for the whole block. -/
theorem binary_shadow_block
    (xs ys : ℕ → List ℝ) (a : ℕ → ℝ)
    (hxs : ∀ i, xs (i+1) = a i :: xs i)
    (hys : ∀ i, ys (i+1) = a i :: ys i)
    (ha : ∀ i, IsStep B2 (xs i) (a i))
    (hlen : (xs 0).length = (ys 0).length) (hn : 0 < (ys 0).length)
    (hsum : ∃ j : ℤ, (xs 0).sum - (ys 0).sum = j)
    (hy : GreedyFrom B2 [] (ys 0)) (L : ℕ) (δ : ℝ)
    (hpert : ∀ u v, (pot B2 (xs 0) u - pot B2 (ys 0) u) -
      (pot B2 (xs 0) v - pot B2 (ys 0) v) ≤ δ)
    (hδ : δ < 1 / (2 * ((ys 0).length + (L : ℝ)) * ((ys 0).length + (L : ℝ) + 1))) :
    ∀ i ≤ L, GreedyFrom B2 [] (ys i) := by
  have hlx (i : ℕ) : (xs i).length = (xs 0).length + i := by
    induction i with
    | zero => simp
    | succ i ih => rw [hxs, List.length_cons, ih]; omega
  have hly (i : ℕ) : (ys i).length = (ys 0).length + i := by
    induction i with
    | zero => simp
    | succ i ih => rw [hys, List.length_cons, ih]; omega
  have hs (i : ℕ) : (xs i).sum - (ys i).sum = (xs 0).sum - (ys 0).sum := by
    induction i with
    | zero => rfl
    | succ i ih => rw [hxs, hys, List.sum_cons, List.sum_cons, add_sub_add_left_eq_sub, ih]
  have hp (i : ℕ) (t : ℝ) : pot B2 (xs i) t - pot B2 (ys i) t =
      pot B2 (xs 0) t - pot B2 (ys 0) t := by
    induction i with
    | zero => rfl
    | succ i ih => rw [hxs, hys, pot_cons, pot_cons, add_sub_add_left_eq_sub, ih]
  intro i hi
  induction i with
  | zero => exact hy
  | succ i ih =>
    rw [hys]
    apply (ih (by omega)).step
    apply binary_shadow_step (by rw [hlx, hly, hlen]) (by rw [hly]; omega)
      (by rw [hs]; exact hsum) (ih (by omega)) (ha i)
    intro u v
    rw [hp i u, hp i v]
    apply (hpert u v).trans_lt (hδ.trans_le ?_)
    have hpos : 0 < ((ys i).length : ℝ) := by
      exact_mod_cast (show 0 < (ys i).length by rw [hly]; omega)
    apply one_div_le_one_div_of_le (by positivity)
    have hle : ((ys i).length : ℝ) ≤ (ys 0).length + (L : ℝ) := by
      exact_mod_cast (show (ys i).length ≤ (ys 0).length + L by rw [hly]; omega)
    exact mul_le_mul_of_nonneg' (mul_le_mul_of_nonneg_left hle (by norm_num))
      (by linarith only [hle]) (by positivity) (by positivity)

#print axioms binary_shadow_step
#print axioms binary_shadow_block

end GreedyDiscrepancy.Circle
