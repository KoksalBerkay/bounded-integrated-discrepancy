import GreedyDiscrepancy.ConstQ1bLift
import GreedyDiscrepancy.EnergyDecayGrid
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Subperm

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

private lemma binary_even_lift {xs : List ℝ} (hx : GreedyFrom B2 [] xs) :
    (∃ ys, GreedyFrom B2 [] ys ∧ Q1bLift xs ys) ∨
    (∃ a zs ys, xs = a :: zs ∧ GreedyFrom B2 [] ys ∧ Q1bLift zs ys ∧ IsStep B2 zs a) := by
  induction hx with
  | base => exact Or.inl ⟨[], .base, .nil⟩
  | @step xs a _ ha ih =>
    rcases ih with ⟨ys,hy,hp⟩ | ⟨b,zs,ys,rfl,hy,hp,hb⟩
    · exact Or.inr ⟨a,xs,ys,rfl,hy,hp,ha⟩
    · exact Or.inl ⟨_,hy.step ((hp.step_iff _).1 hb),hp.next_pair hb ha⟩

private lemma binary_even_quotient {xs : List ℝ} (hx : GreedyFrom B2 [] xs) (he : Even xs.length) :
    ∃ ys, GreedyFrom B2 [] ys ∧ Q1bLift xs ys := by
  rcases binary_even_lift hx with h | ⟨a,zs,ys,rfl,_,hp,_⟩
  · exact h
  · obtain ⟨k,hk⟩ := he
    simp only [List.length_cons, hp.length_eq] at hk
    omega

private lemma odd_dyadic_difference (n J : ℕ) (hn : Odd n) {d : ℝ}
    (hD : ∃ z : ℤ, (2:ℝ)^J*d = z) (hN : ∃ z : ℤ, (n:ℝ)*d = z) : ∃ z : ℤ, d = z := by
  obtain ⟨a,ha⟩ := hN
  obtain ⟨b,hb⟩ := hD
  have hc : IsCoprime (n : ℤ) ((2 : ℤ) ^ J) :=
    (Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_right.mpr hn)).pow_right
  obtain ⟨u,v,huv⟩ := hc
  have hcast := congrArg (fun i : ℤ => (i : ℝ)) huv
  push_cast at hcast
  refine ⟨u*a+v*b,?_⟩
  push_cast
  calc
    d = ((u:ℝ)*n+(v:ℝ)*2^J)*d := by rw [hcast, one_mul]
    _ = _ := by rw [add_mul, mul_assoc, mul_assoc, ha, hb]

/-- Within a dyadic lattice the rank condition is sufficient for a binary
prefix, once one minimizer on that lattice is known. -/
theorem q1b_binary_dyadic_rank_sufficient (J : ℕ) {xs : List ℝ} (hx : GreedyFrom B2 [] xs)
    {a x : ℝ} (ha : IsStep B2 xs a)
    (hD : ∃ z : ℤ, (2:ℝ)^J*(x-a) = z)
    (hN : ∃ z : ℤ, (xs.length:ℝ)*(x-a) = z) : IsStep B2 xs x := by
  let shift : ∀ {zs : List ℝ} {u v : ℝ},
      IsStep B2 zs u → (∃ z : ℤ, v-u=z) → IsStep B2 zs v := by
    rintro zs u v hu ⟨z,hz⟩ t
    rw [show v=u+(z:ℝ) by linarith only [hz], pot_int_shift B2_kernel]
    exact hu t
  induction J generalizing xs a x with
  | zero => exact shift ha (by simpa using hD)
  | succ J ih =>
    by_cases he : Even xs.length
    · obtain ⟨ys,hy,hp⟩ := binary_even_quotient hx he
      apply (hp.step_iff x).2
      apply ih hy ((hp.step_iff a).1 ha)
      · obtain ⟨z,hz⟩ := hD
        refine ⟨z,?_⟩
        rw [pow_succ] at hz
        linarith only [hz, show (2:ℝ)^J*(2*x-2*a) = (2:ℝ)^J*2*(x-a) by ring]
      · obtain ⟨z,hz⟩ := hN
        refine ⟨z,?_⟩
        rw [hp.length_eq] at hz
        push_cast at hz
        linarith only [hz, show (ys.length:ℝ)*(2*x-2*a) = 2*(ys.length:ℝ)*(x-a) by ring]
    · exact shift ha (odd_dyadic_difference xs.length (J+1) (Nat.not_even_iff_odd.mp he) hD hN)

private lemma greedy_extension {f : ℝ → ℝ} {A B C : List ℝ}
    (hAB : GreedyFrom f A B) (hBC : GreedyFrom f B C) :
    GreedyFrom f A C ∧ ∃ us, C = us ++ B := by
  induction hBC with
  | base => exact ⟨hAB, [], rfl⟩
  | @step xs a _ ha ih =>
    obtain ⟨h,us,rfl⟩ := ih
    exact ⟨h.step ha,a::us,rfl⟩

private lemma full_grid_diff {J : ℕ} {xs : List ℝ} (hg : FullDyadicGrid J xs)
    {a x : ℝ} (ha : a ∈ xs) (hx : x ∈ xs) : ∃ z : ℤ, (2:ℝ)^J*(x-a)=z := by
  obtain ⟨_,c,hc⟩ := hg
  obtain ⟨u,hu⟩ := Int.fract_eq_zero_iff.mp ((hc x).mp ⟨x,hx,by simp⟩)
  obtain ⟨v,hv⟩ := Int.fract_eq_zero_iff.mp ((hc a).mp ⟨a,ha,by simp⟩)
  refine ⟨u-v,?_⟩
  push_cast
  linarith only [hu,hv,show (2:ℝ)^J*(x-a)=(2:ℝ)^J*(x-c)-(2:ℝ)^J*(a-c) by ring]

/-- The stationarity congruence identifies the next insertion of a binary path
among dyadic points relative to its preceding insertion. -/
theorem q1b_binary_step_of_dyadic_consecutive {J : ℕ} {p x : ℝ} {ys : List ℝ}
    (hpre : GreedyFrom B2 [] ys) (hp : IsStep B2 ys p)
    (hsize : (p :: ys).length < 2^J)
    (hx : ∃ z : ℤ, (2:ℝ)^J*(x-p)=z)
    (hnext : Int.fract ((((p :: ys).length:ℕ):ℝ)*(x-p)) = 1/2) :
    IsStep B2 (p :: ys) x := by
  obtain ⟨a,ha⟩ := exists_step B2_kernel B2_continuous (p::ys)
  obtain ⟨zs,hstep,hlen⟩ := exists_greedyFrom B2_kernel B2_continuous (a::p::ys)
    (2^J-(a::p::ys).length)
  have hzlen : zs.length = 2^J := by simp only [List.length_cons] at hlen hsize; omega
  obtain ⟨hz,us,rfl⟩ := greedy_extension ((hpre.step hp).step ha) hstep
  have hg := b2_fullDyadicGrid_of_greedyFrom_nil hz hzlen
  obtain ⟨u,hu⟩ := full_grid_diff hg (a := p) (x := a) (by simp) (by simp)
  obtain ⟨v,hv⟩ := hx
  have hD : ∃ z : ℤ, (2:ℝ)^J*(x-a)=z := by
    refine ⟨v-u,?_⟩
    push_cast
    linarith only [hu,hv,show (2:ℝ)^J*(x-a)=(2:ℝ)^J*(x-p)-(2:ℝ)^J*(a-p) by ring]
  have hmod : Int.fract ((((p :: ys).length:ℕ):ℝ)*(a-p))=1/2 := by
    simpa only [List.length_cons,Nat.cast_add,Nat.cast_one] using b2_consecutive_stationarity hp ha
  obtain ⟨w,hw⟩ := Int.fract_eq_fract.mp (hnext.trans hmod.symm)
  have hN : ∃ z : ℤ, ((((p :: ys).length:ℕ):ℝ)*(x-a))=z := by
    refine ⟨w, ?_⟩
    linarith only [hw,show ((((p :: ys).length:ℕ):ℝ)*(x-a)) =
      ((((p :: ys).length:ℕ):ℝ)*(x-p)) - ((((p :: ys).length:ℕ):ℝ)*(a-p)) by ring]
  exact q1b_binary_dyadic_rank_sufficient J (hpre.step hp) ha hD hN

private lemma empty_step (x : ℝ) : IsStep B2 [] x := by simp [IsStep, pot_nil]

private theorem reverse_from_dyadic {init xs : List ℝ} (hg : GreedyFrom B2 init xs) (J : ℕ)
    (ys : List ℝ) (hy : GreedyFrom B2 [] ys) (hlen : xs.length+ys.length=2^J)
    (hmesh : ∀ a ∈ xs ++ ys, ∀ b ∈ xs ++ ys, ∃ z : ℤ, (2:ℝ)^J*(a-b)=z)
    (hhead : ∀ p zs, ys=p::zs → IsStep B2 xs p) :
    ∃ us, xs=us++init ∧ GreedyFrom B2 [] (us.reverse ++ ys) := by
  induction hg generalizing ys with
  | base => exact ⟨[],rfl,hy⟩
  | @step xs a hx ha ih =>
    have hnew : IsStep B2 ys a := by
      cases ys with
      | nil => exact empty_step a
      | cons p zs =>
        have hw := b2_consecutive_stationarity ha (hhead p zs rfl)
        have hlong : (2:ℝ)^J = (xs.length:ℝ)+1+(((p::zs).length:ℕ):ℝ) := by
          exact_mod_cast hlen.symm
        obtain ⟨z,hz⟩ := hmesh a (by simp) p (by simp)
        have heq : (((p::zs).length:ℕ):ℝ)*(a-p) = ((xs.length:ℝ)+1)*(p-a)+(z:ℝ) := by
          rw [← hz, hlong]
          ring
        have hpast : GreedyFrom B2 [] zs ∧ IsStep B2 zs p := by cases hy with
          | step h₁ h₂ => exact ⟨h₁,h₂⟩
        apply q1b_binary_step_of_dyadic_consecutive hpast.1 hpast.2
          (by simp only [List.length_cons] at hlen ⊢; omega)
          ⟨z,hz⟩
        rw [heq, Int.fract_add_intCast, hw]
    have hlen' : xs.length+(a::ys).length = 2^J := by simp only [List.length_cons] at hlen ⊢; omega
    have hm' : ∀ u ∈ xs ++ (a::ys), ∀ v ∈ xs ++ (a::ys), ∃ z : ℤ, (2:ℝ)^J*(u-v)=z := by
      intro u hu v hv
      apply hmesh u ?_ v ?_
      · simpa only [List.mem_append,List.mem_cons,or_assoc,or_left_comm] using hu
      · simpa only [List.mem_append,List.mem_cons,or_assoc,or_left_comm] using hv
    have hhead' : ∀ p zs, a::ys=p::zs → IsStep B2 xs p := by
      intro p zs hh
      cases hh
      exact ha
    obtain ⟨us,hu,hrev⟩ := ih (a::ys) (hy.step hnew) hlen' hm' hhead'
    exact ⟨a::us, by rw [hu]; rfl, by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hrev⟩

/-- Reverse the post-seed suffix of a greedy path ending at a full dyadic grid.
Its reverse chronological orbit is genuinely greedy from the empty list. -/
theorem q1b_reverse_suffix_to_dyadic {J : ℕ} {init xs : List ℝ} (hx : GreedyFrom B2 init xs)
    (hgrid : FullDyadicGrid J xs) :
    ∃ us, xs=us++init ∧ GreedyFrom B2 [] us.reverse := by
  have h := reverse_from_dyadic hx J [] .base (by simpa using hgrid.1)
    (by simpa using fun a (ha : a∈xs) b (hb : b∈xs) => full_grid_diff hgrid hb ha)
    (by simp)
  simpa using h

private lemma mem_fract_map (xs : List ℝ) (t : ℝ) :
    Int.fract t ∈ xs.map Int.fract ↔ ∃ a ∈ xs, Int.fract (t-a)=0 := by
  simp only [List.mem_map, Int.fract_eq_zero_iff]
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp h.symm
    exact ⟨a,ha,z,hz.symm⟩
  · rintro ⟨a,ha,z,hz⟩
    exact ⟨a,ha,(Int.fract_eq_fract.mpr ⟨z,hz.symm⟩).symm⟩

private lemma full_grid_perm_of_common_point {J : ℕ} {xs ys : List ℝ} {c : ℝ}
    (hx : FullDyadicGrid J xs) (hy : FullDyadicGrid J ys) (hxc : c ∈ xs) (hyc : c ∈ ys) :
    (xs.map Int.fract).Perm (ys.map Int.fract) := by
  let H : ℕ := 2^J
  let u (i : Fin H) : ℝ := c + (i.val:ℝ)/(H:ℝ)
  let grid : List ℝ := List.ofFn (fun i : Fin H => Int.fract (u i))
  have hH : 0 < (H:ℝ) := by dsimp [H]; positivity
  have hinj : Function.Injective (fun i : Fin H => Int.fract (u i)) := by
    intro i j hij
    obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp hij
    have hi : (i.val:ℝ)<H := by exact_mod_cast i.isLt
    have hj : (j.val:ℝ)<H := by exact_mod_cast j.isLt
    have hil : (0:ℝ) ≤ (i.val:ℝ) := by positivity
    have hjl : (0:ℝ) ≤ (j.val:ℝ) := by positivity
    have hz' : ((i.val:ℝ)-(j.val:ℝ))/(H:ℝ)=(z:ℝ) := by
      simpa only [u, sub_div, add_sub_add_left_eq_sub] using hz
    have hl : (-1:ℝ)<z := by rw [← hz', lt_div_iff₀ hH]; linarith
    have hu : (z:ℝ)<1 := by rw [← hz', div_lt_iff₀ hH]; linarith
    have hzl : (-1:ℤ)<z := by exact_mod_cast hl
    have hzu : z<1 := by exact_mod_cast hu
    have hz0 : z=0 := by omega
    rw [hz0, Int.cast_zero] at hz'
    have hval := sub_eq_zero.mp ((div_eq_zero_iff.mp hz').resolve_right hH.ne')
    apply Fin.ext
    exact_mod_cast hval
  have hperm {zs : List ℝ} (h : FullDyadicGrid J zs) (hc : c ∈ zs) :
      grid.Perm (zs.map Int.fract) := by
    have hlen := h.1
    obtain ⟨_,a,ha⟩ := h
    obtain ⟨j,hj⟩ := Int.fract_eq_zero_iff.mp ((ha c).mp ⟨c,hc,by simp⟩)
    have hs : grid ⊆ zs.map Int.fract := by
      intro t ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      apply (mem_fract_map zs _).2 ((ha (u i)).2 (Int.fract_eq_zero_iff.mpr ?_))
      refine ⟨j+(i.val:ℤ),?_⟩
      push_cast
      have hpow : (2:ℝ)^J = (H:ℝ) := by dsimp [H]; norm_cast
      rw [show u i-a = c-a + (i.val:ℝ)/(H:ℝ) by dsimp [u]; ring, mul_add, hj, hpow]
      field_simp
    have hnd : grid.Nodup := List.nodup_ofFn_ofInjective hinj
    obtain ⟨vs,hp,hsub⟩ := hnd.subperm hs
    have hlong : (zs.map Int.fract).length ≤ vs.length := by
      rw [hp.length_eq, List.length_map, hlen, List.length_ofFn]
    have hh := hsub.eq_of_length_le hlong
    rw [← hh]
    exact hp.symm
  exact (hperm hx hxc).symm.trans (hperm hy hyc)

private lemma complete_binary {ys : List ℝ} (h : GreedyFrom B2 [] ys) (J : ℕ)
    (hlen : ys.length ≤ 2^J) :
    ∃ vs, GreedyFrom B2 [] (vs++ys) ∧ FullDyadicGrid J (vs++ys) := by
  obtain ⟨zs,hz,hl⟩ := exists_greedyFrom B2_kernel B2_continuous ys (2^J-ys.length)
  obtain ⟨hg,vs,rfl⟩ := greedy_extension h hz
  exact ⟨vs,hg,b2_fullDyadicGrid_of_greedyFrom_nil hg (by omega)⟩

private lemma greedy_suffix {xs : List ℝ} (h : GreedyFrom B2 [] xs) :
    ∀ us vs, xs=us++vs → GreedyFrom B2 [] vs := by
  induction h with
  | base =>
    intro us vs hh
    have hv : vs=[] := (List.append_eq_nil_iff.mp hh.symm).2
    rw [hv]
    exact .base
  | @step xs a hx ha ih =>
    intro us vs hh
    cases us with
    | nil => rw [← List.nil_append vs, ← hh]; exact hx.step ha
    | cons b us => exact ih us vs (List.cons.inj hh).2

/-- The residues of the seed may be reordered into a one-start greedy prefix. -/
def Q1bBinaryAligned (init : List ℝ) : Prop :=
  ∃ ys, GreedyFrom B2 [] ys ∧ (init.map Int.fract).Perm (ys.map Int.fract)

/-- Reaching a full dyadic grid certifies that the seed was binary-aligned. -/
theorem q1b_binary_aligned_of_dyadic {J : ℕ} {init xs : List ℝ} (hx : GreedyFrom B2 init xs)
    (hgrid : FullDyadicGrid J xs) : Q1bBinaryAligned init := by
  obtain ⟨us,rfl,hrev⟩ := q1b_reverse_suffix_to_dyadic hx hgrid
  cases us with
  | nil =>
    simp only [List.nil_append] at hgrid
    have hlen : 0 < init.length := by rw [hgrid.1]; positivity
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil init (by intro h; rw [h] at hlen; simp at hlen)
    obtain ⟨vs,hv,hgv⟩ := complete_binary (GreedyFrom.base.step (empty_step c)) J (by
      rw [List.length_singleton]
      exact Nat.succ_le_of_lt (Nat.pow_pos (by decide)))
    exact ⟨_,hv,full_grid_perm_of_common_point hgrid hgv hc (by simp)⟩
  | cons a us =>
    have hlen := hgrid.1
    obtain ⟨vs,hv,hgv⟩ := complete_binary hrev J (by
      simp only [List.length_reverse,List.length_append] at hlen ⊢
      omega)
    have hperm := full_grid_perm_of_common_point hgrid hgv (c := a) (by simp) (by simp)
    obtain ⟨zs,hzs,hzg⟩ := q1b_reverse_suffix_to_dyadic hv hgv
    simp only [List.append_nil] at hzs
    rw [← hzs, List.reverse_append, List.reverse_reverse] at hzg
    refine ⟨vs.reverse,greedy_suffix hzg _ _ rfl,?_⟩
    have hmap : (vs.map Int.fract).Perm (vs.reverse.map Int.fract) :=
      (List.reverse_perm vs).symm.map Int.fract
    simp only [List.map_append] at hperm
    have htail := (List.reverse_perm (a::us)).map Int.fract
    have hperm' := hperm.trans (List.perm_append_comm.trans (htail.append_right _))
    exact ((List.perm_append_left_iff _).1 hperm').trans hmap

private lemma B2_normalized_site (t a : ℝ) : B2 (t-Int.fract a)=B2 (t-a) := by
  rw [show t-Int.fract a = (t-a)+(⌊a⌋:ℝ) by linarith only [Int.fract_add_floor a],
    B2_kernel.int_shift]

private lemma pot_fract_sites (xs : List ℝ) (t : ℝ) :
    pot B2 (xs.map Int.fract) t = pot B2 xs t := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,pot_cons,B2_normalized_site,ih]

private lemma pot_of_residue_perm {xs ys : List ℝ} (h : (xs.map Int.fract).Perm (ys.map Int.fract))
    (t : ℝ) : pot B2 xs t = pot B2 ys t := by
  rw [← pot_fract_sites xs, ← pot_fract_sites ys]
  exact (h.map _).sum_eq

private lemma Kp_fract_sites (xs : List ℝ) (t : ℝ) :
    Kp (xs.map Int.fract) t = Kp xs t := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [Kp,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih, show t-Int.fract a = (t-a)+(⌊a⌋:ℝ) by linarith only [Int.fract_add_floor a],
      Int.fract_add_intCast]

private lemma energy_of_residue_perm {xs ys : List ℝ}
    (h : (xs.map Int.fract).Perm (ys.map Int.fract)) : energy xs = energy ys := by
  have hk (t : ℝ) : Kp xs t = Kp ys t := by
    rw [← Kp_fract_sites xs, ← Kp_fract_sites ys]
    exact (h.map _).sum_eq
  rw [b2_energy_eq, b2_energy_eq]
  simp only [hk]

lemma Q1bBinaryAligned.step {xs : List ℝ} (h : Q1bBinaryAligned xs) {a : ℝ}
    (ha : IsStep B2 xs a) : Q1bBinaryAligned (a::xs) := by
  obtain ⟨ys,hy,hp⟩ := h
  have hb : IsStep B2 ys a := by
    intro t
    rw [← pot_of_residue_perm hp, ← pot_of_residue_perm hp]
    exact ha t
  exact ⟨a::ys,hy.step hb,hp.cons _⟩

lemma Q1bBinaryAligned.greedyFrom {init xs : List ℝ} (h : Q1bBinaryAligned init)
    (hx : GreedyFrom B2 init xs) : Q1bBinaryAligned xs := by
  induction hx with
  | base => exact h
  | step _ ha ih => exact ih.step ha

/-- A binary-aligned seed has exactly the one-seed energy at every subsequent
prefix length, regardless of the choice of minimizers. -/
theorem q1b_binary_aligned_energy {init xs : List ℝ} (ha : Q1bBinaryAligned init)
    (hx : GreedyFrom B2 init xs) : energy xs = e xs.length := by
  obtain ⟨ys,hy,hp⟩ := ha.greedyFrom hx
  have hlen := hp.length_eq
  simp only [List.length_map] at hlen
  rw [energy_of_residue_perm hp, hlen, oneSeed_energy hy]

/-- Exact dyadic completion at any admissible size characterizes binary
alignment. The forward direction applies to every tie-breaking rule. -/
theorem q1b_binary_aligned_iff_reaches_dyadic (init : List ℝ) (J : ℕ) (hlen : init.length ≤ 2^J) :
    Q1bBinaryAligned init ↔ ∃ xs, GreedyFrom B2 init xs ∧ FullDyadicGrid J xs := by
  refine ⟨fun ha => ?_, fun ⟨xs,hx,hg⟩ => q1b_binary_aligned_of_dyadic hx hg⟩
  obtain ⟨xs,hx,hl⟩ := exists_greedyFrom B2_kernel B2_continuous init (2^J-init.length)
  obtain ⟨ys,hy,hp⟩ := ha.greedyFrom hx
  have hlen' : xs.length=2^J := by omega
  have hpLen := hp.length_eq
  simp only [List.length_map] at hpLen
  obtain ⟨_,c,hc⟩ := b2_fullDyadicGrid_of_greedyFrom_nil hy (hpLen.symm.trans hlen')
  refine ⟨xs,hx,hlen',c,fun t => ?_⟩
  rw [← mem_fract_map, hp.mem_iff, mem_fract_map, hc]

/-- Binary alignment forces every seed pair onto a common dyadic mesh. -/
theorem q1b_aligned_pair_dyadic {init : List ℝ} (h : Q1bBinaryAligned init)
    {a b : ℝ} (ha : a∈init) (hb : b∈init) :
    ∃ z : ℤ, (2:ℝ)^init.length*(a-b)=z := by
  obtain ⟨xs,hx,hg⟩ := (q1b_binary_aligned_iff_reaches_dyadic init init.length
    (Nat.lt_two_pow_self).le).mp h
  obtain ⟨_,us,rfl⟩ := greedy_extension (.base : GreedyFrom B2 init init) hx
  exact full_grid_diff hg (List.mem_append.mpr (Or.inr hb)) (List.mem_append.mpr (Or.inr ha))

/-- The seed at separation one third and its antipodal lift both belong to
the nonaligned class. -/
theorem q1b_thirds_and_lift_nonaligned : ¬ Q1bBinaryAligned [1/3,0] ∧
    ¬ Q1bBinaryAligned (q1bLiftList [1/3,0]) := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := q1b_aligned_pair_dyadic h (a := 1/3) (b := 0) (by simp) (by simp)
    norm_num at hz
    have hl : (1:ℤ)<z := by exact_mod_cast (show (1:ℝ)<(z:ℝ) by linarith)
    have hu : z<(2:ℤ) := by exact_mod_cast (show (z:ℝ)<(2:ℝ) by linarith)
    omega
  · intro h
    change Q1bBinaryAligned [1/3/2+1/2,1/3/2,0/2+1/2,0/2] at h
    obtain ⟨z,hz⟩ := q1b_aligned_pair_dyadic h (a := 1/3/2) (b := 0/2) (by simp) (by simp)
    norm_num at hz
    have hl : (2:ℤ)<z := by exact_mod_cast (show (2:ℝ)<(z:ℝ) by linarith)
    have hu : z<(3:ℤ) := by exact_mod_cast (show (z:ℝ)<(3:ℝ) by linarith)
    omega

private lemma lift_binary {xs : List ℝ} (hx : GreedyFrom B2 [] xs) :
    GreedyFrom B2 [] (q1bLiftList xs) := by
  induction hx with
  | base => exact .base
  | @step xs a _ ha ih =>
    obtain ⟨hb,hc⟩ := q1b_lift_step (q1bLiftList_rel xs) ha
    exact (ih.step hb).step hc

private noncomputable def standardGrid : ℕ → List ℝ
  | 0 => [0]
  | J+1 => q1bLiftList (standardGrid J)

private lemma standardGrid_binary (J : ℕ) : GreedyFrom B2 [] (standardGrid J) := by
  induction J with
  | zero => exact GreedyFrom.base.step (empty_step 0)
  | succ J ih => exact lift_binary ih

private lemma standardGrid_zero (J : ℕ) : (0:ℝ) ∈ standardGrid J := by
  induction J with
  | zero => simp [standardGrid]
  | succ J ih =>
    change (0:ℝ) ∈ q1bLiftList (standardGrid J)
    unfold q1bLiftList
    exact List.mem_flatMap.mpr ⟨0,ih,by simp⟩

private lemma standardGrid_length (J : ℕ) : (standardGrid J).length = 2^J := by
  induction J with
  | zero => rfl
  | succ J ih =>
    simp only [standardGrid,(q1bLiftList_rel (standardGrid J)).length_eq,ih,pow_succ']

private lemma standardGrid_pot (J : ℕ) (t : ℝ) :
    pot B2 (standardGrid J) t=B2 ((2:ℝ)^J*t)/(2:ℝ)^J := by
  induction J generalizing t with
  | zero => simp [standardGrid,pot_cons,pot_nil]
  | succ J ih =>
    rw [standardGrid,(q1bLiftList_rel (standardGrid J)).pot_eq,ih,pow_succ]
    rw [div_div, mul_assoc]

/-- The potential of any full dyadic grid through zero is a rescaled copy of the kernel. -/
theorem q1b_anchored_dyadic_potential {J : ℕ} {xs : List ℝ} (h : FullDyadicGrid J xs)
    (hz : (0:ℝ) ∈ xs) (t : ℝ) : pot B2 xs t=B2 ((2:ℝ)^J*t)/(2:ℝ)^J := by
  have hw := b2_fullDyadicGrid_of_greedyFrom_nil (standardGrid_binary J) (standardGrid_length J)
  rw [pot_of_residue_perm (full_grid_perm_of_common_point h hw hz (standardGrid_zero J)), standardGrid_pot]

#print axioms q1b_binary_dyadic_rank_sufficient
#print axioms q1b_reverse_suffix_to_dyadic
#print axioms q1b_binary_aligned_of_dyadic
#print axioms q1b_binary_aligned_energy
#print axioms q1b_binary_aligned_iff_reaches_dyadic
#print axioms q1b_anchored_dyadic_potential
#print axioms q1b_thirds_and_lift_nonaligned

end GreedyDiscrepancy.Circle
