import GreedyDiscrepancy.EnergyDecayRational

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Finset

private noncomputable def rankCenter (ys : List ℝ) : ℝ := ys.sum - (ys.length : ℝ) / 2

private noncomputable def rankVertex (ys : List ℝ) (j : ℕ) : ℝ :=
  (rankCenter ys + j) / ys.length

private noncomputable def rankHeight (ys : List ℝ) (j : ℕ) : ℝ :=
  (rankCenter ys + j) ^ 2 / (2 * (ys.length : ℝ)) - (ys.take j).sum

private noncomputable def rankBranch (ys : List ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (rankCenter ys + j) * t - (ys.length : ℝ) * t ^ 2 / 2 - (ys.take j).sum

private lemma rankBranch_eq (ys : List ℝ) (h : 0 < ys.length) (j : ℕ) (t : ℝ) :
    rankBranch ys j t = rankHeight ys j - (ys.length : ℝ) / 2 * (t - rankVertex ys j) ^ 2 := by
  have h' : (0 : ℝ) < ys.length := by exact_mod_cast h
  unfold rankBranch rankHeight rankVertex
  field_simp
  ring

private lemma phi_sub_phi_zero {y t : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    phi y t - phi y 0 = (y - 1 / 2) * t - t ^ 2 / 2 + max (t - y) 0 := by
  unfold phi
  rw [zero_sub, B2_neg, B2_eq_on hy.1 hy.2]
  rcases le_total y t with h | h
  · rw [B2_eq_on (by linarith) (by linarith [ht.2, hy.1]), max_eq_left (by linarith)]
    ring
  · rw [← B2_add_one (t - y), B2_eq_on (by linarith [ht.1, hy.2]) (by linarith),
      max_eq_right (by linarith)]
    ring

private lemma Qp_eq_positive_parts {ys : List ℝ} (hy : ∀ y ∈ ys, y ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Qp ys t - Qp ys 0 = rankCenter ys * t - (ys.length : ℝ) * t ^ 2 / 2 +
      (ys.map fun y => max (t - y) 0).sum := by
  induction ys with
  | nil => simp [Qp_nil, rankCenter]
  | cons a ys ih =>
    have ha := phi_sub_phi_zero (hy a (by simp)) ht
    have he := ih fun y hy' => hy y (by simp [hy'])
    rw [Qp_cons]
    simp only [rankCenter, List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons] at he ⊢
    linarith only [ha, he]

private lemma take_linear_le_parts (ys : List ℝ) (t : ℝ) {j : ℕ} (hj : j ≤ ys.length) :
    (j : ℝ) * t - (ys.take j).sum ≤ (ys.map fun y => max (t - y) 0).sum := by
  induction ys generalizing j with
  | nil =>
    have hj' : j = 0 := by simpa using hj
    simp [hj']
  | cons a ys ih =>
    cases j with
    | zero => simpa using List.sum_nonneg (by
        intro r hr
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr
        exact le_max_right (t - y) 0 : ∀ r ∈ (a :: ys).map (fun y => max (t - y) 0), 0 ≤ r)
    | succ j =>
      have hk : j ≤ ys.length := by simpa using hj
      have hh := ih hk
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.cast_succ]
      linarith only [hh, le_max_left (t - a) 0]

private lemma exists_take_linear_eq_parts {ys : List ℝ} (hs : ys.Pairwise (· ≤ ·)) (t : ℝ) :
    ∃ j ≤ ys.length, (j : ℝ) * t - (ys.take j).sum = (ys.map fun y => max (t - y) 0).sum := by
  induction ys with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons a ys ih =>
    obtain ⟨ha, hs'⟩ := List.pairwise_cons.mp hs
    by_cases h : a ≤ t
    · obtain ⟨j, hj, he⟩ := ih hs'
      refine ⟨j + 1, by simpa using hj, ?_⟩
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one,
        max_eq_left (sub_nonneg.mpr h)]
      linarith only [he]
    · have hzero : ((a :: ys).map fun y => max (t - y) 0).sum = 0 := by
        have he : ((a :: ys).map fun y => max (t - y) 0) = (a :: ys).map (fun _ => (0 : ℝ)) := by
          apply List.map_congr_left
          intro y hy
          have hay : a ≤ y := by
            rcases List.mem_cons.mp hy with rfl | hy'
            · rfl
            · exact ha y hy'
          have hty := (le_of_not_ge h).trans hay
          exact max_eq_right (sub_nonpos.mpr hty)
        rw [he]
        simp
      exact ⟨0, Nat.zero_le _, by rw [hzero]; simp⟩

private lemma Qp_ge_rankBranch {ys : List ℝ} (hy : ∀ y ∈ ys, y ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {j : ℕ} (hj : j ≤ ys.length) :
    Qp ys 0 + rankBranch ys j t ≤ Qp ys t := by
  have he := Qp_eq_positive_parts hy ht
  have hb := take_linear_le_parts ys t hj
  unfold rankBranch
  linarith only [he, hb]

private lemma exists_Qp_eq_rankBranch {ys : List ℝ} (hy : ∀ y ∈ ys, y ∈ Set.Icc (0 : ℝ) 1)
    (hs : ys.Pairwise (· ≤ ·)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j ≤ ys.length, Qp ys t = Qp ys 0 + rankBranch ys j t := by
  obtain ⟨j, hj, he⟩ := exists_take_linear_eq_parts hs t
  refine ⟨j, hj, ?_⟩
  unfold rankBranch
  linarith only [Qp_eq_positive_parts hy ht, he]

private lemma rankHeight_inc (ys : List ℝ) {j : ℕ} (hj : j < ys.length) :
    rankHeight ys (j + 1) - rankHeight ys j =
      (rankCenter ys + j + 1 / 2) / ys.length - ys[j] := by
  have hp : (0 : ℝ) < ys.length := by exact_mod_cast (Nat.zero_lt_of_lt hj)
  unfold rankHeight
  rw [List.take_succ_eq_append_getElem hj, List.sum_append, List.sum_singleton, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private lemma rankHeight_length (ys : List ℝ) (hn : 0 < ys.length) :
    rankHeight ys ys.length = rankHeight ys 0 := by
  have hp : (0 : ℝ) < ys.length := by exact_mod_cast hn
  unfold rankHeight rankCenter
  simp only [List.take_length, List.take_zero, List.sum_nil, Nat.cast_zero, add_zero, sub_zero]
  field_simp
  ring

private lemma rankVertex_length (ys : List ℝ) (hn : 0 < ys.length) :
    rankVertex ys ys.length = rankVertex ys 0 + 1 := by
  have hp : (0 : ℝ) < ys.length := by exact_mod_cast hn
  simp only [rankVertex, Nat.cast_zero, add_zero, add_div, div_self hp.ne']

private lemma best_rank_vertex_nonneg {ys : List ℝ} (hy : ∀ y ∈ ys, y ∈ Set.Icc (0 : ℝ) 1)
    {j : ℕ} (hj : 0 < j) (hjn : j ≤ ys.length)
    (hbest : ∀ k ≤ ys.length, rankHeight ys k ≤ rankHeight ys j) : 0 ≤ rankVertex ys j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hk : k < ys.length := by omega
  have hq := rankHeight_inc ys hk
  have hz := (hy (ys[k]) (List.getElem_mem hk)).1
  have hv : rankVertex ys (k + 1) = (rankCenter ys + k + 1 / 2) / ys.length + (1 / 2 : ℝ) / ys.length := by
    unfold rankVertex
    rw [← add_div, Nat.cast_add, Nat.cast_one]
    ring
  rw [hv]
  linarith only [hbest k hk.le, hq, hz, show 0 ≤ (1 / 2 : ℝ) / ys.length by positivity]

private lemma best_rank_vertex_le_one {ys : List ℝ} (hy : ∀ y ∈ ys, y ∈ Set.Icc (0 : ℝ) 1)
    {j : ℕ} (hjn : j < ys.length) (hbest : ∀ k ≤ ys.length, rankHeight ys k ≤ rankHeight ys j) :
    rankVertex ys j ≤ 1 := by
  have hq := rankHeight_inc ys hjn
  have hz := (hy (ys[j]) (List.getElem_mem hjn)).2
  have hv : rankVertex ys j = (rankCenter ys + j + 1 / 2) / ys.length - (1 / 2 : ℝ) / ys.length := by
    unfold rankVertex
    rw [← sub_div, add_sub_cancel_right]
  rw [hv]
  linarith only [hbest (j + 1) hjn, hq, hz, show 0 ≤ (1 / 2 : ℝ) / ys.length by positivity]

private lemma Qp_add_one (ys : List ℝ) (t : ℝ) : Qp ys (t + 1) = Qp ys t := by
  simpa using Qp_int_shift ys t 1

private lemma best_rank_Qp_eq {ys : List ℝ} (hy : ∀ y ∈ ys, y ∈ Set.Icc (0 : ℝ) 1)
    (hs : ys.Pairwise (· ≤ ·)) (hn : 0 < ys.length) {j : ℕ} (hj : j ≤ ys.length)
    (hbest : ∀ k ≤ ys.length, rankHeight ys k ≤ rankHeight ys j) :
    Qp ys (rankVertex ys j) = Qp ys 0 + rankHeight ys j := by
  have hlocal (k : ℕ) (hk : k ≤ ys.length) (hv : rankVertex ys k ∈ Set.Icc (0 : ℝ) 1)
      (hmax : ∀ r ≤ ys.length, rankHeight ys r ≤ rankHeight ys k) :
      Qp ys (rankVertex ys k) = Qp ys 0 + rankHeight ys k := by
    have hlo := Qp_ge_rankBranch hy hv hk
    rw [rankBranch_eq ys hn, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hlo
    obtain ⟨r, hr, he⟩ := exists_Qp_eq_rankBranch hy hs hv
    rw [rankBranch_eq ys hn] at he
    have hn' : (0 : ℝ) ≤ ys.length := by positivity
    linarith only [hlo, he, hmax r hr, mul_nonneg (div_nonneg hn' (by norm_num : (0 : ℝ) ≤ 2))
      (sq_nonneg (rankVertex ys k - rankVertex ys r))]
  by_cases h0 : 0 ≤ rankVertex ys j
  · by_cases h1 : rankVertex ys j ≤ 1
    · exact hlocal j hj ⟨h0, h1⟩ hbest
    · have he : j = ys.length := by
        by_contra hne
        exact h1 (best_rank_vertex_le_one hy (lt_of_le_of_ne hj hne) hbest)
      subst j
      rw [rankVertex_length ys hn, Qp_add_one, rankHeight_length ys hn]
      have hb : ∀ r ≤ ys.length, rankHeight ys r ≤ rankHeight ys 0 := by
        simpa only [rankHeight_length ys hn] using hbest
      apply hlocal 0 (Nat.zero_le _) ⟨?_, best_rank_vertex_le_one hy hn hb⟩ hb
      rw [rankVertex_length ys hn] at h1
      linarith
  · have he : j = 0 := by
      by_contra hne
      exact h0 (best_rank_vertex_nonneg hy (Nat.pos_of_ne_zero hne) hj hbest)
    subst j
    rw [← rankHeight_length ys hn, ← Qp_add_one ys (rankVertex ys 0), ← rankVertex_length ys hn]
    have hb : ∀ r ≤ ys.length, rankHeight ys r ≤ rankHeight ys ys.length := by
      simpa only [rankHeight_length ys hn] using hbest
    apply hlocal ys.length le_rfl ⟨best_rank_vertex_nonneg hy hn le_rfl hb, ?_⟩ hb
    rw [rankVertex_length ys hn]
    linarith only [le_of_not_ge h0]

private lemma Qp_fract (ys : List ℝ) (t : ℝ) : Qp ys (Int.fract t) = Qp ys t := by
  have he := Qp_int_shift ys (Int.fract t) ⌊t⌋
  rw [Int.fract_add_floor] at he
  exact he.symm

private lemma rank_criterion {ys : List ℝ} (hy : ∀ y ∈ ys, y ∈ Set.Icc (0 : ℝ) 1)
    (hs : ys.Pairwise (· ≤ ·)) (hn : 0 < ys.length) (t : ℝ) :
    IsStep B2 ys t ↔ ∃ j ∈ range (ys.length + 1), Int.fract (t - rankVertex ys j) = 0 ∧
      ∀ k ∈ range (ys.length + 1), rankHeight ys k ≤ rankHeight ys j := by
  have ht : Int.fract t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hn' : (0 : ℝ) < ys.length := by exact_mod_cast hn
  constructor
  · intro hx
    obtain ⟨b, hb, hmax⟩ := exists_max_image (range (ys.length + 1)) (rankHeight ys)
      (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    have hb' : b ≤ ys.length := by have := mem_range.mp hb; omega
    have hmax' (k : ℕ) (hk : k ≤ ys.length) := hmax k (mem_range.mpr (by omega))
    have hc := best_rank_Qp_eq hy hs hn hb' hmax'
    obtain ⟨j, hj, he⟩ := exists_Qp_eq_rankBranch hy hs ht
    rw [rankBranch_eq ys hn, Qp_fract] at he
    have hq : Qp ys (rankVertex ys b) ≤ Qp ys t := by
      have h := hx (rankVertex ys b)
      unfold Qp
      linarith only [h]
    have hsq : (Int.fract t - rankVertex ys j) ^ 2 = 0 := by
      have hm : (ys.length : ℝ) / 2 * (Int.fract t - rankVertex ys j) ^ 2 ≤ 0 := by
        linarith only [hc, he, hq, hmax' j hj]
      exact le_antisymm (nonpos_of_mul_nonpos_right hm (by positivity)) (sq_nonneg _)
    have hv : Int.fract t = rankVertex ys j := by
      exact sub_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using hsq))
    have hf := Int.fract_add_floor t
    rw [hv] at hf
    refine ⟨j, mem_range.mpr (by omega), ?_, ?_⟩
    · rw [show t - rankVertex ys j = (⌊t⌋ : ℝ) by linarith only [hf], Int.fract_intCast]
    · intro k hk
      have hkj := hmax k hk
      rw [hsq, mul_zero, sub_zero] at he
      linarith only [he, hc, hq, hkj]
  · rintro ⟨j, hj, hmod, hmax⟩
    have hle : j ≤ ys.length := by have := mem_range.mp hj; omega
    have hc := best_rank_Qp_eq hy hs hn hle (fun k hk => hmax k (mem_range.mpr (by omega)))
    obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp hmod
    have ht' : Qp ys t = Qp ys 0 + rankHeight ys j := by
      rw [show t = rankVertex ys j + (z : ℝ) by linarith only [hz], Qp_int_shift, hc]
    intro u
    obtain ⟨k, hk, he⟩ := exists_Qp_eq_rankBranch hy hs
      (show Int.fract u ∈ Set.Icc (0 : ℝ) 1 from ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
    rw [rankBranch_eq ys hn, Qp_fract] at he
    have hbound := hmax k (mem_range.mpr (by omega))
    have hnon := mul_nonneg (show (0 : ℝ) ≤ (ys.length : ℝ) / 2 by positivity)
      (sq_nonneg (Int.fract u - rankVertex ys k))
    unfold Qp at ht' he
    linarith only [ht', he, hbound, hnon]

/-- Centered cumulative error between the ordered sites and their stationary rank grid. -/
noncomputable def q1bRankCutError (ys : List ℝ) (j : ℕ) : ℝ :=
  (ys.length : ℝ) * (ys.take j).sum - (j:ℝ)^2/2 -
    (ys.sum - (ys.length:ℝ)/2)*(j:ℝ)

private lemma rank_rooted_branch (ys : List ℝ) (hc : ys.sum=(ys.length:ℝ)/2)
    (hn : 0<ys.length) (j : ℕ) (u : ℝ) :
    rankBranch ys j u =
      -q1bRankCutError ys j/(ys.length:ℝ) -
        (ys.length:ℝ)/2*(u-(j:ℝ)/(ys.length:ℝ))^2 := by
  have hnr : 0 < (ys.length:ℝ) := by exact_mod_cast hn
  unfold rankBranch rankCenter q1bRankCutError
  rw [hc, sub_self, zero_mul, zero_add]
  field_simp
  ring

/-- A minimizing cut containing no old site centers its ordered ranks:
after translating the insertion to zero the sum of the lifted sites is half their count. -/
theorem q1b_rank_rooted_sum_eq {ys : List ℝ}
    (hy : ∀ y∈ys, y∈Set.Ioo (0:ℝ) 1) (h : IsStep B2 ys 0) :
    ys.sum=(ys.length:ℝ)/2 := by
  have hK := Kp_eq_zero_of_isStep h
  have he : Kp ys 0 = ys.sum-(ys.length:ℝ)/2 := by
    clear h hK
    induction ys with
    | nil => simp [Kp]
    | cons y ys ih =>
        have hsub : ∀ z∈ys, z∈Set.Ioo (0:ℝ) 1 := fun z hz => hy z (by simp [hz])
        have hz := hy y (List.mem_cons_self ..)
        have hf : Int.fract y = y := Int.fract_eq_self.mpr ⟨hz.1.le,hz.2⟩
        have hn : Int.fract y ≠ 0 := by rw [hf]; exact hz.1.ne'
        change (1/2-Int.fract (0-y))+Kp ys 0=(y+ys.sum)-((y::ys).length:ℝ)/2
        rw [zero_sub, Int.fract_neg hn, hf, ih hsub]
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring
  linarith only [hK,he]

/-- At a centered root, the periodic potential is the maximum of the rank
prefix heights after their translated parabolic penalties. The first and
last ranks account for the wrap. -/
theorem q1b_rank_rooted_envelope (ys : List ℝ) (hc : ys.sum=(ys.length:ℝ)/2)
    (hn : 0<ys.length) (hy : ∀ y∈ys, y∈Set.Icc (0:ℝ) 1)
    (hs : ys.Pairwise (·≤·)) {u : ℝ} (hu : u∈Set.Icc (0:ℝ) 1) :
    let score := fun j : ℕ => -q1bRankCutError ys j/(ys.length:ℝ) -
        (ys.length:ℝ)/2*(u-(j:ℝ)/(ys.length:ℝ))^2;
    (∀ j≤ys.length, score j ≤ Qp ys u-Qp ys 0) ∧
      ∃ j≤ys.length, score j=Qp ys u-Qp ys 0 := by
  dsimp only
  constructor
  · intro j hj
    rw [← rank_rooted_branch ys hc hn j u]
    linarith only [Qp_ge_rankBranch hy hu hj]
  · obtain ⟨j,hj,h⟩ := exists_Qp_eq_rankBranch hy hs hu
    rw [rank_rooted_branch ys hc hn] at h
    exact ⟨j,hj,by linarith only [h]⟩

/-- Global greediness at a centered root is equivalent to nonnegativity of every
rank prefix error. Testing all of them is stronger than testing the two gap ends. -/
theorem q1b_rank_rooted_prefix_iff (ys : List ℝ)
    (hc : ys.sum=(ys.length:ℝ)/2) (hn : 0<ys.length)
    (hy : ∀ y∈ys, y∈Set.Icc (0:ℝ) 1) (hs : ys.Pairwise (·≤·)) :
    IsStep B2 ys 0 ↔ ∀ j≤ys.length, 0≤q1bRankCutError ys j := by
  have hnr : 0<(ys.length:ℝ) := by exact_mod_cast hn
  constructor
  · intro h j hj
    let u : ℝ := (j:ℝ)/(ys.length:ℝ)
    have hu : u∈Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by positivity) hnr.le, (div_le_one hnr).2 (by exact_mod_cast hj)⟩
    have h0 := (q1b_rank_rooted_envelope ys hc hn hy hs hu).1 j hj
    change -q1bRankCutError ys j/(ys.length:ℝ)-(ys.length:ℝ)/2*(u-u)^2 ≤ _ at h0
    simp only [sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, sub_zero] at h0
    have h1 : Qp ys u-Qp ys 0 ≤ 0 := by unfold Qp; linarith only [h u]
    have h2 := (div_le_iff₀ hnr).1 (h0.trans h1)
    linarith only [h2]
  · intro h u
    obtain ⟨j,hj,he⟩ :=
      (q1b_rank_rooted_envelope ys hc hn hy hs
        ⟨Int.fract_nonneg u,(Int.fract_lt_one u).le⟩).2
    dsimp only at he
    rw [Qp_fract] at he
    have hl := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (h j hj)) hnr.le
    have hq := mul_nonneg (by positivity : 0≤(ys.length:ℝ)/2)
      (sq_nonneg (Int.fract u-(j:ℝ)/(ys.length:ℝ)))
    unfold Qp at he
    linarith only [he,hl,hq]

/-- Inserting at the centered root updates its rank cut bridge by a deterministic
parabola before the next re-rooting. -/
theorem q1b_rank_rooted_insert_error (ys : List ℝ) (hc : ys.sum=(ys.length:ℝ)/2)
    (hn : 0<ys.length) (j : ℕ) :
    q1bRankCutError (0::ys) (j+1) =
      (1+1/(ys.length:ℝ))*q1bRankCutError ys j -
        (j:ℝ)*((ys.length:ℝ)-(j:ℝ))/(2*(ys.length:ℝ)) := by
  have hnr : 0<(ys.length:ℝ) := by exact_mod_cast hn
  unfold q1bRankCutError
  simp only [List.length_cons, List.take_succ_cons, List.sum_cons, Nat.cast_add, Nat.cast_one, zero_add, hc]
  field_simp
  ring

/-- At a point where the rank bridge is Lipschitz, a parabolic competitor increases
its value by at most the square of the Lipschitz constant over twice the curvature. -/
theorem q1b_rank_parabolic_lipschitz_upper {F Fnode u v L n : ℝ} (hn : 0<n)
    (hl : Fnode-F≤L*|u-v|) :
    Fnode-n/2*(u-v)^2 ≤ F+L^2/(2*n) := by
  have ht : 0 < 2*n := by positivity
  have hbound : L*|u-v|-n/2*(u-v)^2 ≤ L^2/(2*n) := by
    apply (le_div_iff₀ ht).2
    rw [← sq_abs (u-v)]
    nlinarith only [sq_nonneg (n*|u-v|-L)]
  linarith only [hl,hbound]

/-- The integer cumulative score (2 n D(C_j-C_0)) of a rank, in closed form. -/
def rationalRankScore (D : ℤ) (as : List ℤ) (j : ℕ) : ℤ :=
  D * (j : ℤ) ^ 2 + (2 * as.sum - D * as.length) * j - 2 * as.length * (as.take j).sum

/-- The cumulative score increments are the integer weights of the rank recurrence. -/
theorem rationalRankScore_succ (D : ℤ) (as : List ℤ) {j : ℕ} (hj : j < as.length) :
    rationalRankScore D as (j + 1) - rationalRankScore D as j =
      2 * D * ((j : ℤ) + 1) + 2 * as.sum - D * ((as.length : ℤ) + 1) - 2 * as.length * as[j] := by
  unfold rationalRankScore
  rw [List.take_succ_eq_append_getElem hj, List.sum_append, List.sum_singleton, Nat.cast_add, Nat.cast_one]
  ring

private lemma rational_rankVertex_eq {D : ℤ} (hD : 0 < D) {as : List ℤ} (hn : 0 < as.length) (j : ℕ) :
    rankVertex (rationalSites D as) j = (rationalStepNum D as j : ℝ) / rationalStepDen D as := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hnR : (0 : ℝ) < as.length := by exact_mod_cast hn
  unfold rankVertex rankCenter rationalStepNum rationalStepDen
  rw [rationalSites_sum]
  simp only [rationalSites, List.length_map, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  field_simp
  ring

private lemma rational_rankHeight_eq {D : ℤ} (hD : 0 < D) {as : List ℤ} (hn : 0 < as.length) (j : ℕ) :
    (rationalRankScore D as j : ℝ) =
      (rationalStepDen D as : ℝ) * (rankHeight (rationalSites D as) j - rankHeight (rationalSites D as) 0) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hnR : (0 : ℝ) < as.length := by exact_mod_cast hn
  have ht : (rationalSites D as).take j = rationalSites D (as.take j) := by
    simp only [rationalSites, List.map_take]
  unfold rationalRankScore rationalStepDen rankHeight rankCenter
  rw [ht, rationalSites_sum, rationalSites_sum]
  simp only [rationalSites, List.length_map, List.take_zero, List.sum_nil, Nat.cast_zero, add_zero, sub_zero,
    Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_pow]
  field_simp
  ring

/-- The exact cumulative-rank recurrence for every rational prefix on ([0,1)),
including two-point seeds. The end ranks (0) and (n) represent the same point. -/
theorem b2_rational_rank_step_iff {D : ℤ} (hD : 0 < D) {as : List ℤ} (hn : 0 < as.length)
    (horder : as.Pairwise (· ≤ ·)) (hnorm : ∀ a ∈ as, 0 ≤ a ∧ a < D) (t : ℝ) :
    IsStep B2 (rationalSites D as) t ↔
      ∃ j ∈ range (as.length + 1),
        Int.fract (t - ((rationalStepNum D as j % rationalStepDen D as : ℤ) : ℝ) /
          rationalStepDen D as) = 0 ∧
        ∀ k ∈ range (as.length + 1), rationalRankScore D as k ≤ rationalRankScore D as j := by
  let ys := rationalSites D as
  let W := rationalStepDen D as
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hn' : (0 : ℝ) < as.length := by exact_mod_cast hn
  have hw : (0 : ℝ) < W := by simp only [W, rationalStepDen, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]; positivity
  have hlen : ys.length = as.length := List.length_map _
  have hys : ∀ y ∈ ys, y ∈ Set.Icc (0 : ℝ) 1 := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    have hl : (0 : ℝ) ≤ a := by exact_mod_cast (hnorm a ha).1
    have hu : (a : ℝ) ≤ D := by exact_mod_cast (hnorm a ha).2.le
    exact ⟨div_nonneg hl hD'.le, (div_le_one hD').mpr hu⟩
  have hsorted : ys.Pairwise (· ≤ ·) := List.pairwise_map.mpr
    (horder.imp (fun h => div_le_div_of_nonneg_right (by exact_mod_cast h) hD'.le))
  have hr (j : ℕ) : Int.fract (t - rankVertex ys j) =
      Int.fract (t - ((rationalStepNum D as j % W : ℤ) : ℝ) / W) := by
    rw [rational_rankVertex_eq hD hn]
    apply Int.fract_eq_fract.mpr
    let V := rationalStepNum D as j
    refine ⟨-(V / W), ?_⟩
    have he := congrArg (fun z : ℤ => (z : ℝ)) (Int.emod_add_ediv_mul V W)
    push_cast at he ⊢
    change _ - (t - ((V % W : ℤ) : ℝ) / W) = _
    change t - (V : ℝ) / W - (t - ((V % W : ℤ) : ℝ) / W) = -((V / W : ℤ) : ℝ)
    calc
      _ = ((V % W : ℤ) : ℝ) / W - (V : ℝ) / W := by ring
      _ = _ := by
        rw [← sub_div]
        apply (div_eq_iff hw.ne').mpr
        linarith only [he]
  have hscore (j k : ℕ) : rankHeight ys k ≤ rankHeight ys j ↔
      rationalRankScore D as k ≤ rationalRankScore D as j := by
    rw [← Int.cast_le (R := ℝ), rational_rankHeight_eq hD hn, rational_rankHeight_eq hD hn]
    rw [mul_le_mul_iff_right₀ hw, sub_le_sub_iff_right]
  rw [rank_criterion hys hsorted (by simpa only [hlen] using hn), hlen]
  simp_rw [hr, hscore]
  rfl

end GreedyDiscrepancy.Circle
