import GreedyDiscrepancy.ConstQ1bForwardRegime
import GreedyDiscrepancy.EnergyDecayGrid
import Mathlib.Data.List.Forall2

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Finset

/-- When a real interval crosses a floor discontinuity, the lower
or upper endpoint is within the interval length of an integer. -/
lemma q1b_floor_change_near_integer (u v : ℝ) (h : ⌊u⌋ ≠ ⌊v⌋) :
    ∃ j : ℤ, |u-(j:ℝ)| ≤ |u-v| := by
  rcases lt_or_gt_of_ne h with hl | hr
  · refine ⟨⌊v⌋, ?_⟩
    have h₁ := Int.floor_lt.mp hl
    have h₂ := Int.floor_le v
    rw [abs_of_nonpos (by linarith : u-(⌊v⌋:ℝ)≤0),abs_of_nonpos (by linarith : u-v≤0)]
    linarith only [h₂]
  · refine ⟨⌊u⌋, ?_⟩
    have h₁ := Int.floor_lt.mp hr
    have h₂ := Int.floor_le u
    rw [abs_of_nonneg (by linarith : 0≤u-(⌊u⌋:ℝ)),abs_of_nonneg (by linarith : 0≤u-v)]
    linarith only [h₁]

lemma q1b_abs_floor_change_le_one (u v : ℝ) (h : |u-v| < 1) :
    |(⌊u⌋:ℝ)-(⌊v⌋:ℝ)| ≤ 1 := by
  rw [abs_le] at ⊢
  have hab := abs_lt.mp h
  have ha : ⌊u⌋ ≤ ⌊v⌋+1 := by
    by_contra! h'
    have hh : (⌊v⌋:ℝ)+2 ≤ (⌊u⌋:ℝ) := by exact_mod_cast (show ⌊v⌋+2 ≤ ⌊u⌋ by omega)
    linarith only [hh,Int.floor_le u,Int.lt_floor_add_one v,hab.2]
  have hb : ⌊v⌋ ≤ ⌊u⌋+1 := by
    by_contra! h'
    have hh : (⌊u⌋:ℝ)+2 ≤ (⌊v⌋:ℝ) := by exact_mod_cast (show ⌊u⌋+2 ≤ ⌊v⌋ by omega)
    linarith only [hh,Int.floor_le v,Int.lt_floor_add_one u,hab.1]
  have ha' : (⌊u⌋:ℝ)≤(⌊v⌋:ℝ)+1 := by exact_mod_cast ha
  have hb' : (⌊v⌋:ℝ)≤(⌊u⌋:ℝ)+1 := by exact_mod_cast hb
  exact ⟨by linarith only [hb'],by linarith only [ha']⟩

/-- On a separated circular grid, at most one saw jumps when the sites
move a distance smaller than half their separation. The other changes are
the displacement constants. -/
theorem q1b_Kp_separated_perturbation {N : ℕ} (z d : Fin N → ℝ)
    {δ σ : ℝ} (hs : 2*δ<σ) (hunit : δ<1)
    (hd : ∀ i, |d i|≤δ)
    (hsep : ∀ i j, i≠j → ∀ k : ℤ, σ≤|z i-z j-(k:ℝ)|)
    (t : ℝ) :
    |Kp (List.ofFn (fun i => z i+d i)) t-Kp (List.ofFn z) t| ≤ N*δ+1 := by
  classical
  let J := fun i => (⌊t-z i-d i⌋:ℝ)-(⌊t-z i⌋:ℝ)
  have hjbound (i : Fin N) : |J i|≤1 := by
    dsimp [J]
    apply q1b_abs_floor_change_le_one
    rw [show t-z i-d i-(t-z i) = -d i by ring,abs_neg]
    exact (hd i).trans_lt hunit
  have hnear (i : Fin N) (hi : J i ≠ 0) : ∃ k : ℤ, |t-z i-(k:ℝ)|≤δ := by
    have hf : ⌊t-z i⌋ ≠ ⌊t-z i-d i⌋ := by
      intro he; apply hi
      simp only [J,he,sub_self]
    obtain ⟨k,hk⟩ := q1b_floor_change_near_integer _ _ hf
    rw [show t-z i-(t-z i-d i)=d i by ring] at hk
    exact ⟨k,hk.trans (hd i)⟩
  have hone : ∀ i j, J i ≠ 0 → J j ≠ 0 → i=j := by
    intro i j hi hj
    by_contra hij
    obtain ⟨p,hp⟩ := hnear i hi
    obtain ⟨q,hq⟩ := hnear j hj
    have he : z i-z j-((q-p:ℤ):ℝ) =
        (t-z j-(q:ℝ))-(t-z i-(p:ℝ)) := by push_cast; ring
    have hbound := hsep i j hij (q-p)
    rw [he] at hbound
    have hu := (abs_sub _ _).trans (add_le_add hq hp)
    linarith only [hbound,hu,hs]
  have hsumJ : |∑ i, J i| ≤ 1 := by
    by_cases h : ∃ i, J i ≠ 0
    · obtain ⟨i,hi⟩ := h
      rw [Finset.sum_eq_single i (by
        intro j _ hji
        by_contra hj
        exact hji (hone j i hj hi)) (fun hi' => (hi' (mem_univ i)).elim)]
      exact hjbound i
    · have hzero (i : Fin N) : J i = 0 := by
        by_contra hi; exact h ⟨i,hi⟩
      simp [hzero]
  have hd_sum : |∑ i, d i| ≤ (N:ℝ)*δ := by
    calc
      _ ≤ ∑ i, |d i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, δ := sum_le_sum fun i _ => hd i
      _ = _ := by simp
  have hdif :
      Kp (List.ofFn (fun i => z i+d i)) t-Kp (List.ofFn z) t = (∑ i, d i)+∑ i, J i := by
    simp only [Kp,List.map_ofFn,List.sum_ofFn]
    rw [← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have he : t-(z i+d i)=t-z i-d i := by ring
    change (1/2-Int.fract (t-(z i+d i)))-(1/2-Int.fract (t-z i)) = d i+J i
    rw [he]
    change saw (t-z i-d i)-saw (t-z i) = _
    rw [q1b_forward_saw_displacement]
    dsimp [J]
    ring
  rw [hdif]
  exact (abs_add_le _ _).trans (add_le_add hd_sum hsumJ)

/-- The same displacement can be compared before any cusp is crossed.
This is the scalar estimate for the derivative at each ordered reference site. -/
theorem q1b_saw_stable_off_grid_cusp (u d : ℝ) {σ : ℝ} (hd : |d|<σ)
    (hsep : ∀ k : ℤ, σ≤|u-(k:ℝ)|) :
    saw (u-d)-saw u=d := by
  have he : ⌊u⌋=⌊u-d⌋ := by
    by_contra hf
    obtain ⟨k,hk⟩ := q1b_floor_change_near_integer u (u-d) hf
    rw [show u-(u-d)=d by ring] at hk
    exact (not_lt_of_ge ((hsep k).trans hk)) hd
  rw [q1b_forward_saw_displacement,he]
  ring

/-- A quarter-cell displacement preserves the order and cover of a lifted
grid. In particular the longest adjacent gap increases by at most one half
of the original width. -/
theorem q1b_near_grid_node_geometry (v w : ℝ) (hw : 0 < w) (d : ℤ → ℝ)
    (hd : ∀ i, |d i| ≤ w/4) :
    let r := fun k : ℤ => v+(k:ℝ)*w+d k
    StrictMono r ∧ (∀ x : ℝ, ∃ i : ℤ, r i ≤ x ∧ x ≤ r (i+1)) ∧
      (∀ i : ℤ, r (i+1)-r i ≤ 3*w/2) := by
  let r := fun k : ℤ => v+(k:ℝ)*w+d k
  change StrictMono r ∧ (∀ x : ℝ, ∃ i : ℤ, r i ≤ x ∧ x ≤ r (i+1)) ∧
    (∀ i : ℤ, r (i+1)-r i ≤ 3*w/2)
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    have h : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show i+1≤j by omega)
    have hmul := mul_le_mul_of_nonneg_right h hw.le
    dsimp [r]
    linarith only [hmul, (abs_le.mp (hd i)).2, (abs_le.mp (hd j)).1, hw]
  · intro x
    let k := ⌊(x-v)/w⌋
    have h₁ : (k:ℝ)*w ≤ x-v := (le_div_iff₀ hw).1 (Int.floor_le ((x-v)/w))
    have h₂ : x-v < ((k:ℝ)+1)*w := (div_lt_iff₀ hw).1 (Int.lt_floor_add_one _)
    have hl : r (k-1) ≤ x := by
      dsimp only [r]
      push_cast
      linarith only [h₁,(abs_le.mp (hd (k-1))).2,hw]
    have hr : x ≤ r (k+2) := by
      dsimp only [r]
      push_cast
      linarith only [h₂,(abs_le.mp (hd (k+2))).1,hw]
    by_cases h : x ≤ r k
    · exact ⟨k-1,hl,by simpa only [sub_add_cancel] using h⟩
    · by_cases h' : x ≤ r (k+1)
      · exact ⟨k,le_of_not_ge h,h'⟩
      · exact ⟨k+1,le_of_not_ge h',by rw [show k+1+1=k+2 by omega]; exact hr⟩
  · intro i
    dsimp only [r]
    push_cast
    linarith only [(abs_le.mp (hd i)).1,(abs_le.mp (hd (i+1))).2]

/-- Binary references have no repeated residues, regardless of their lifts. -/
lemma q1b_binary_nodup_residues {Z : List ℝ} (h : GreedyFrom B2 [] Z) :
    (Z.map Int.fract).Nodup := by
  induction h with
  | base => simp
  | @step ys y hy hs ih =>
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih⟩
    intro hm
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hm
    have hp : 0 < (ys.length:ℝ) := by exact_mod_cast List.length_pos_of_mem hz
    have hn : 0 < Int.fract (y-z) := (by positivity : 0 < (1:ℝ)/(2*ys.length)).trans_le
      (b2_separation hs hz).1
    have hj : Int.fract (y-z)=0 := by
      apply Int.fract_eq_zero_iff.mpr
      refine ⟨⌊y⌋-⌊z⌋,?_⟩
      push_cast
      linarith only [Int.fract_add_floor y,Int.fract_add_floor z,he]
    linarith only [hn,hj]

/-- Residues on one dyadic grid are separated by at least one cell. This
version applies to a partial reference grid as well. -/
theorem q1b_grid_residue_separation {Z : List ℝ} (hnodup : (Z.map Int.fract).Nodup)
    {H v : ℝ} (hH : 0 < H) (hgrid : ∀ z ∈ Z, Int.fract (H*(z-v))=0)
    (hInt : ∃ n : ℤ, H=(n:ℝ)) :
    ∀ i j : Fin Z.length, i≠j → ∀ k : ℤ, 1/H ≤ |Z.get i-Z.get j-(k:ℝ)| := by
  intro i j hij k
  obtain ⟨n,hn⟩ := hInt
  obtain ⟨p,hp⟩ := Int.fract_eq_zero_iff.mp (hgrid _ (List.get_mem Z i))
  obtain ⟨q,hq⟩ := Int.fract_eq_zero_iff.mp (hgrid _ (List.get_mem Z j))
  let w : ℤ := p-q-n*k
  have he : (w:ℝ)=H*(Z.get i-Z.get j-(k:ℝ)) := by
    dsimp only [w]
    push_cast
    nlinarith only [hp,hq,congrArg (fun u : ℝ => u*(k:ℝ)) hn]
  by_contra! hlt
  have hw : |(w:ℝ)|<1 := by
    rw [he,abs_mul,abs_of_pos hH]
    have hh := (lt_div_iff₀ hH).1 hlt
    linarith only [hh]
  have hzero : w=0 := by
    obtain ⟨hl,hr⟩ := abs_lt.mp hw
    have he₁ : (-1:ℤ)<w := by exact_mod_cast hl
    have he₂ : w<1 := by exact_mod_cast hr
    omega
  have hdiff : Z.get i-Z.get j=(k:ℝ) := by
    rw [hzero,Int.cast_zero] at he
    have hz := (mul_eq_zero.mp he.symm).resolve_left hH.ne'
    linarith only [hz]
  have hsame : Int.fract (Z.get i)=Int.fract (Z.get j) := by
    rw [show Z.get i=Z.get j+(k:ℝ) by linarith only [hdiff],Int.fract_add_intCast]
  have hi : i.val < (Z.map Int.fract).length := by simp
  have hj : j.val < (Z.map Int.fract).length := by simp
  have heq : (Z.map Int.fract).get ⟨i,hi⟩ = (Z.map Int.fract).get ⟨j,hj⟩ := by
    simpa using hsame
  exact hij (Fin.ext (congrArg (fun k : Fin (Z.map Int.fract).length => k.val) (hnodup.injective_get heq)))

/-- Compare the discrepancy of matched lists directly, allowing independent
integer shifts of their entries. -/
theorem q1b_Kp_of_matched_lists {A Z : List ℝ} {δ σ : ℝ}
    (hmatch : List.Forall₂ (fun a z : ℝ => ∃ k : ℤ, |a-z-(k:ℝ)|≤δ) A Z)
    (hs : 2*δ<σ) (hunit : δ<1)
    (hsep : ∀ i j : Fin Z.length, i≠j → ∀ k : ℤ, σ≤|Z.get i-Z.get j-(k:ℝ)|)
    (t : ℝ) :
    |Kp A t-Kp Z t| ≤ Z.length*δ+1 := by
  classical
  let z := Z.get
  have hl (i : Fin Z.length) : i.val < A.length := by rw [hmatch.length_eq]; exact i.isLt
  let a := fun i : Fin Z.length => A.get ⟨i, hl i⟩
  have he (i : Fin Z.length) : ∃ k : ℤ, |a i-z i-(k:ℝ)|≤δ :=
    hmatch.get (hl i) i.isLt
  let k := fun i => (he i).choose
  let d := fun i => a i-z i-(k i:ℝ)
  have hd (i : Fin Z.length) : |d i|≤δ := (he i).choose_spec
  have hA : List.ofFn a = A := by
    apply List.ext_getElem
    · simp [hmatch.length_eq]
    · intro i h₁ h₂
      simp [a]
  have hZ : List.ofFn z = Z := List.ofFn_getElem
  have hK : Kp A t = Kp (List.ofFn (fun i => z i+d i)) t := by
    rw [← hA]
    simp only [Kp_eq_saw,List.map_ofFn,List.sum_ofFn]
    apply sum_congr rfl
    intro i _
    have hh : t-(z i+d i) = t-a i+(k i:ℝ) := by dsimp [d]; ring
    change saw (t-a i)=saw (t-(z i+d i))
    rw [hh,saw_add_int]
  have h := q1b_Kp_separated_perturbation z d hs hunit hd hsep t
  rw [hZ] at h
  rwa [hK]

private lemma q1b_greedy_append_extension {A B : List ℝ} (h : GreedyFrom B2 A B) :
    ∃ U, B=U++A ∧ (∀ S : List ℝ, GreedyFrom B2 S A → GreedyFrom B2 S B) := by
  induction h with
  | base => exact ⟨[],rfl,fun _ hx => hx⟩
  | @step ys y _ hs ih =>
    obtain ⟨U,hU,hcont⟩ := ih
    exact ⟨y::U,by simp [hU],fun S hx => (hcont S hx).step hs⟩

/-- Any standalone binary fragment of length at most 2^j is supported by
one full grid at that resolution. Completion may use any subsequent ties. -/
theorem q1b_binary_fragment_grid {Z : List ℝ} (h : GreedyFrom B2 [] Z)
    {j : ℕ} (hl : Z.length ≤ 2^j) :
    ∃ v : ℝ, ∀ z ∈ Z, Int.fract ((2:ℝ)^j*(z-v))=0 := by
  obtain ⟨L,hL,hsize⟩ := exists_greedyFrom B2_kernel B2_continuous Z (2^j-Z.length)
  obtain ⟨U,hu,hcont⟩ := q1b_greedy_append_extension hL
  have hlen : L.length=2^j := by omega
  obtain ⟨_,v,hv⟩ := b2_fullDyadicGrid_of_greedyFrom_nil (hcont [] h) hlen
  refine ⟨v,fun z hz => (hv z).1 ⟨z,?_,by simp⟩⟩
  rw [hu]
  exact List.mem_append.mpr (Or.inr hz)

/-- Uniform pointwise slope control for both blocks in a near-binary suffix. -/
theorem q1b_Kp_approx_binary_fragment {A Z : List ℝ} {j : ℕ} {δ : ℝ}
    (hZ : GreedyFrom B2 [] Z) (hsize : Z.length ≤ 2^j)
    (hδ : 0 ≤ δ) (HC : δ<1/4)
    (hm : List.Forall₂ (fun y z : ℝ => ∃ k : ℤ, |y-z-(k:ℝ)|≤δ/(2:ℝ)^j) A Z)
    (t : ℝ) :
    |Kp A t-Kp Z t| ≤ 1+δ := by
  let H : ℝ := 2^j
  have hH : 0 < H := by dsimp [H]; positivity
  have hH₁ : 1 ≤ H := by dsimp [H]; exact one_le_pow₀ (by norm_num)
  have hd₁ : δ/H < 1 := (div_lt_one hH).2 (by linarith only [HC,hH₁])
  have hd₂ : 2*(δ/H) < 1/H := by
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right (by linarith only [HC]) hH
  obtain ⟨v,hv⟩ := q1b_binary_fragment_grid hZ hsize
  have hsep := q1b_grid_residue_separation (q1b_binary_nodup_residues hZ) hH hv
    (show ∃ n : ℤ, H=(n:ℝ) from ⟨2^j,by dsimp [H]; push_cast; rfl⟩)
  have hbound := q1b_Kp_of_matched_lists hm hd₂ hd₁ hsep t
  have hnum : (Z.length:ℝ) ≤ H := by dsimp [H]; exact_mod_cast hsize
  have hcoef := mul_le_mul_of_nonneg_right hnum (div_nonneg hδ hH.le)
  have he : H*(δ/H)=δ := by field_simp
  linarith only [hbound,hcoef,he]

/-- At a matched reference contact, none of the earlier sites crosses a cusp.
The pointwise error then loses the extra unit needed at an arbitrary point. -/
theorem q1b_Kp_matched_contact {B R : List ℝ} {u w δ σ : ℝ}
    (hm : List.Forall₂ (fun a z : ℝ => ∃ k : ℤ, |a-z-(k:ℝ)|≤δ) B R)
    (hu : ∃ k : ℤ, |u-w-(k:ℝ)|≤δ) (hsep : ∀ z ∈ R, ∀ k : ℤ, σ≤|w-z-(k:ℝ)|)
    (hs : 2*δ<σ) :
    |Kp B u-Kp R w| ≤ ((B.length:ℝ)*2)*δ := by
  obtain ⟨k,hk⟩ := hu
  induction hm with
  | nil => simp [Kp]
  | @cons a z B R haz hBR ih =>
    obtain ⟨p,hp⟩ := haz
    let d := (a-z-(p:ℝ))-(u-w-(k:ℝ))
    have hd : |d|≤2*δ := (abs_sub _ _).trans (by linarith only [hp,hk])
    have hza : u-a=(w-z)-d+((k-p:ℤ):ℝ) := by
      dsimp [d]; push_cast; ring
    have h1 := q1b_saw_stable_off_grid_cusp (w-z) d (hd.trans_lt hs)
      (hsep z (List.mem_cons_self ..))
    rw [← show saw (u-a)=saw (w-z-d) by rw [hza,saw_add_int]] at h1
    have hB : |Kp B u-Kp R w| ≤ ((B.length:ℝ)*2)*δ :=
      ih (fun y hy => hsep y (List.mem_cons_of_mem _ hy))
    have e (x : ℝ) (z : ℝ) (L : List ℝ) : Kp (z::L) x=saw (x-z)+Kp L x := by
      simp only [Kp_eq_saw,List.map_cons,List.sum_cons]
    rw [e,e,show saw (u-a)+Kp B u-(saw (w-z)+Kp R w) =
      (saw (u-a)-saw (w-z))+(Kp B u-Kp R w) by ring,h1]
    have hf := (abs_add_le d (Kp B u-Kp R w)).trans (add_le_add hd hB)
    simp only [List.length_cons,Nat.cast_succ]
    linarith only [hf]

/-- A list close to a complete binary block lifts to an ordered node chain.
The range of the chain consists exactly of the integer lifts of the sites. -/
theorem q1b_matched_full_grid_node_chain {A Z : List ℝ} {j : ℕ} {δ : ℝ}
    (hZ : GreedyFrom B2 [] Z) (hlen : Z.length=2^j) (hδ : δ<1/4)
    (hm : List.Forall₂ (fun a z : ℝ => ∃ k : ℤ, |a-z-(k:ℝ)|≤δ/(2:ℝ)^j) A Z) :
    ∃ node : ℤ → ℝ, StrictMono node ∧
      (∀ x : ℝ, ∃ i : ℤ, node i≤x ∧ x≤node (i+1)) ∧
      (∀ i : ℤ, node (i+1)-node i ≤ (3/2)/(2:ℝ)^j) ∧
      (∀ x : ℝ, (∃ i, node i=x) ↔ ∃ a ∈ A, ∃ k : ℤ, x=a+(k:ℝ)) := by
  classical
  let H : ℝ := 2^j
  have hH : 0 < H := by dsimp [H]; positivity
  obtain ⟨_,v,hv⟩ := b2_fullDyadicGrid_of_greedyFrom_nil hZ hlen
  let z := Z.get
  have hl (i : Fin Z.length) : i.val < A.length := by rw [hm.length_eq]; exact i.isLt
  let a := fun i : Fin Z.length => A.get ⟨i,hl i⟩
  have he (i : Fin Z.length) : ∃ k : ℤ, |a i-z i-(k:ℝ)|≤δ/H :=
    hm.get (hl i) i.isLt
  let k := fun i => (he i).choose
  let d := fun i => a i-z i-(k i:ℝ)
  have hsmall (i : Fin Z.length) : |d i|≤δ/H := (he i).choose_spec
  let b := fun i : ℤ => v+(i:ℝ)/H
  have hb (i : ℤ) : ∃ p : Fin Z.length, ∃ k : ℤ, b i=z p+(k:ℝ) := by
    have h := (hv (b i)).2 (Int.fract_eq_zero_iff.mpr ⟨i,by
      change (i:ℝ)=H*(b i-v)
      dsimp only [b]
      rw [add_sub_cancel_left,mul_div_cancel₀ _ hH.ne']⟩)
    obtain ⟨y,hy,hy'⟩ := h
    obtain ⟨l,hl',heq⟩ := List.mem_iff_getElem.mp hy
    obtain ⟨k',hk'⟩ := Int.fract_eq_zero_iff.mp hy'
    refine ⟨⟨l,hl'⟩,k',?_⟩
    change b i=Z[l]+(k':ℝ)
    rw [heq]
    linarith only [hk']
  let p := fun i => (hb i).choose
  let u := fun i => (hb i).choose_spec.choose
  have hp (i : ℤ) : b i=z (p i)+(u i:ℝ) := (hb i).choose_spec.choose_spec
  let r := fun i : ℤ => b i+d (p i)
  have hd (i : ℤ) : |d (p i)|≤(1/H)/4 := (hsmall (p i)).trans
    (by rw [div_div]; linarith only [div_le_div_of_nonneg_right hδ.le hH.le,
      show (1:ℝ)/(H*4)=(1/4)/H by field_simp])
  have hgeom := q1b_near_grid_node_geometry v (1/H) (by positivity) (fun i => d (p i)) hd
  have hr : (fun i : ℤ => v+(i:ℝ)*(1/H)+d (p i))=r := by
    funext i; dsimp only [r,b]; ring
  have hgeom' : StrictMono r ∧ (∀ x : ℝ, ∃ i : ℤ, r i≤x ∧ x≤r (i+1)) ∧
      (∀ i : ℤ, r (i+1)-r i ≤ 3*(1/H)/2) := by
    rw [← hr]
    exact hgeom
  refine ⟨r,hgeom'.1,hgeom'.2.1,?_,?_⟩
  · intro i
    change r (i+1)-r i ≤ (3/2)/H
    exact (hgeom'.2.2 i).trans_eq (by ring)
  · intro x
    constructor
    · rintro ⟨i,rfl⟩
      refine ⟨a (p i),List.get_mem _ _,u i-k (p i),?_⟩
      dsimp only [r,d]
      rw [hp i]
      push_cast
      ring
    · rintro ⟨y,hy,l,rfl⟩
      obtain ⟨i,hi,ha⟩ := List.mem_iff_getElem.mp hy
      let t : Fin Z.length := ⟨i, by rw [← hm.length_eq]; exact hi⟩
      have hay : a t=y := ha
      have hf : Int.fract (H*(z t-v))=0 :=
        (hv (z t)).1 ⟨z t,List.get_mem _ _,by simp⟩
      obtain ⟨m,hM⟩ := Int.fract_eq_zero_iff.mp hf
      let s := m+(l+k t)*(2:ℤ)^j
      have hB : b s=z t+((l+k t:ℤ):ℝ) := by
        dsimp only [b,s]
        push_cast
        change v+((m:ℝ)+((l:ℝ)+(k t:ℝ))*H)/H=z t+((l:ℝ)+(k t:ℝ))
        field_simp [hH.ne']
        linear_combination hM
      have hres : Int.fract (z (p s))=Int.fract (z t) := by
        have hh : z (p s)=z t+((l+k t-u s:ℤ):ℝ) := by
          have he := hp s
          rw [hB] at he
          push_cast at he ⊢
          linarith only [he]
        rw [hh,Int.fract_add_intCast]
      have ht : p s=t := by
        have hm₀ : (p s).val < (Z.map Int.fract).length := by simp
        have hm₁ : t.val < (Z.map Int.fract).length := by simp
        have hh : (Z.map Int.fract).get ⟨(p s).val,hm₀⟩ =
            (Z.map Int.fract).get ⟨t.val,hm₁⟩ := by simpa [z] using hres
        have h := (q1b_binary_nodup_residues hZ).injective_get hh
        exact Fin.ext (congrArg (fun i : Fin (Z.map Int.fract).length => i.val) h)
      refine ⟨s,?_⟩
      dsimp only [r]
      rw [ht,hB]
      dsimp only [d]
      rw [hay]
      push_cast
      ring

private lemma q1b_greedy_uncons {A L : List ℝ} {x : ℝ}
    (h : GreedyFrom B2 A (x::L)) (hn : A.length < (x::L).length) :
    GreedyFrom B2 A L ∧ IsStep B2 L x := by
  cases h with
  | base => omega
  | step h hx => exact ⟨h,hx⟩

/-- Every site of a matched chronological block has a nearly stationary
incremental row; the older seed prefix is excluded from this row. -/
theorem q1b_matched_block_step_data {A G Z : List ℝ} {j : ℕ} {δ : ℝ}
    (hG : GreedyFrom B2 A (G++A)) (hZ : GreedyFrom B2 [] Z)
    (hz : Z.length ≤ 2^j) (hδ : δ < 1/4)
    (hm : List.Forall₂ (fun a z : ℝ => ∃ k : ℤ, |a-z-(k:ℝ)|≤δ/(2:ℝ)^j) G Z) :
    ∀ y ∈ G, ∃ B : List ℝ, (∀ p ∈ B, p∈G) ∧ B.length ≤ 2^j ∧
      IsStep B2 (B++A) y ∧ |Kp B y|≤1/2 := by
  induction hm with
  | nil => simp
  | @cons y z G Z hyz hm ih =>
    have hpren : A.length < (y::(G++A)).length := by simp
    have ⟨hpreG,hy⟩ := q1b_greedy_uncons hG hpren
    have ⟨hpreZ,hzstep⟩ := q1b_greedy_uncons hZ (by simp)
    have hzl : Z.length ≤ 2^j := by simp only [List.length_cons] at hz; omega
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · refine ⟨G,fun p hp => List.mem_cons_of_mem _ hp,?_,hy,?_⟩
      · simpa only [hm.length_eq] using hzl
      let H : ℝ := 2^j
      have hH : 0 < H := by dsimp [H]; positivity
      have hpow : ∃ n : ℤ, H=(n:ℝ) := ⟨2^j,by dsimp [H]; push_cast; rfl⟩
      obtain ⟨v,hv⟩ := q1b_binary_fragment_grid hZ hz
      have hsepAll := q1b_grid_residue_separation (q1b_binary_nodup_residues hZ) hH hv hpow
      have hsep (w : ℝ) (hw : w ∈ Z) (k : ℤ) : 1/H ≤ |z-w-(k:ℝ)| := by
        obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hw
        have hs : i+1 < (z::Z).length := by simp; omega
        have hf := hsepAll ⟨0,by simp⟩ ⟨i+1,hs⟩
          (by intro hh; have h' := congrArg Fin.val hh; simp at h') k
        simpa [he] using hf
      have hsmall : 2*(δ/H) < 1/H := by
        rw [← mul_div_assoc]
        exact div_lt_div_of_pos_right (by linarith only [hδ]) hH
      have hK := q1b_Kp_matched_contact hm hyz hsep hsmall
      rw [Kp_eq_zero_of_isStep hzstep,sub_zero] at hK
      have hh := hK.trans (mul_le_mul_of_nonneg_left
        (show δ/H ≤ (1/4)/H from div_le_div_of_nonneg_right hδ.le hH.le) (by positivity))
      have hN : (G.length:ℝ) ≤ H := by
        have h : G.length ≤ 2^j := by simpa only [hm.length_eq] using hzl
        dsimp [H]
        exact_mod_cast h
      have hf := mul_le_mul_of_nonneg_right hN (show 0 ≤ 2*((1/4)/H) by positivity)
      have he : H*(2*((1/4)/H))=1/2 := by field_simp; norm_num
      nlinarith only [hh,hf,he]
    · obtain ⟨B,hsub,hlen,hb,hK⟩ := ih hpreG hpreZ hzl x hx
      exact ⟨B,fun p hp => List.mem_cons_of_mem _ (hsub p hp),hlen,hb,hK⟩

end GreedyDiscrepancy.Circle

#print axioms GreedyDiscrepancy.Circle.q1b_floor_change_near_integer
#print axioms GreedyDiscrepancy.Circle.q1b_abs_floor_change_le_one
#print axioms GreedyDiscrepancy.Circle.q1b_Kp_separated_perturbation
#print axioms GreedyDiscrepancy.Circle.q1b_saw_stable_off_grid_cusp
#print axioms GreedyDiscrepancy.Circle.q1b_near_grid_node_geometry
#print axioms GreedyDiscrepancy.Circle.q1b_binary_nodup_residues
#print axioms GreedyDiscrepancy.Circle.q1b_grid_residue_separation
#print axioms GreedyDiscrepancy.Circle.q1b_Kp_of_matched_lists
#print axioms GreedyDiscrepancy.Circle.q1b_binary_fragment_grid
#print axioms GreedyDiscrepancy.Circle.q1b_Kp_approx_binary_fragment
#print axioms GreedyDiscrepancy.Circle.q1b_Kp_matched_contact
#print axioms GreedyDiscrepancy.Circle.q1b_matched_full_grid_node_chain
#print axioms GreedyDiscrepancy.Circle.q1b_matched_block_step_data
