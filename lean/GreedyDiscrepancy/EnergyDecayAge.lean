import GreedyDiscrepancy.EnergySharpCover

set_option warningAsError true

namespace GreedyDiscrepancy.Circle

open Finset Cover

/-- The last cell slope minus the first cell slope in a gap of `M` cells. -/
noncomputable def gapRecovery (Q : ℝ → ℝ) (a h : ℝ) (M : ℕ) : ℝ :=
  sl Q (a + ((M : ℝ) - 1) * h) (a + M * h) - sl Q a (a + h)

noncomputable def gapProfile (M : ℕ) : ℝ :=
  if M = 1 then 0 else 1 + Real.log ((M : ℝ) / 2)

lemma gapProfile_nonneg {M : ℕ} (hM : 0 < M) : 0 ≤ gapProfile M := by
  by_cases he : M = 1
  · simp [gapProfile, he]
  · have h : (2 : ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
    simpa [gapProfile, he] using add_nonneg zero_le_one (Real.log_nonneg (by linarith : 1 ≤ (M : ℝ) / 2))

lemma gapProfile_le_log (M : ℕ) : gapProfile M ≤ 1 + Real.log ((M : ℝ) / 2) := by
  by_cases he : M = 1
  · subst M
    simp only [gapProfile, if_true, Nat.cast_one]
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  · simp [gapProfile, he]

lemma gapProfile_le_length {M : ℕ} (hM : 0 < M) : gapProfile M ≤ (M : ℝ) - 1 := by
  by_cases he : M = 1
  · simp [gapProfile, he]
  · have h : (2 : ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
    simp only [gapProfile, if_neg he]
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < M / 2)]

lemma gapRecovery_le {Q : ℝ → ℝ} {B a h : ℝ} {M : ℕ}
    (hQ : LogChordBound Q h B) (hh : 0 < h) (hB : 0 ≤ B)
    (hM : 0 < M) (hL : (M : ℝ) * h ≤ 1) :
    gapRecovery Q a h M ≤ B * gapProfile M := by
  by_cases he : M = 1
  · simp [gapRecovery, gapProfile, he]
  simpa only [gapRecovery, gapProfile, if_neg he] using chain_log hQ hh hB M hM a hL

/-- An insertion into the interior of a lifted circle arc. -/
def InGap (a b x : ℝ) : Prop := ∃ k : ℤ, a < x + k ∧ x + k < b

open Classical in
/-- Number of steps since the most recent insertion in the open gap, capped at the
length of the window. The list starts with the newest point. -/
noncomputable def gapAge (a b : ℝ) : ℕ → List ℝ → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | w + 1, x :: xs => if InGap a b x then 0 else gapAge a b w xs + 1

lemma gapAge_le (a b : ℝ) (w : ℕ) (xs : List ℝ) : gapAge a b w xs ≤ w := by
  classical
  induction w generalizing xs with
  | zero => simp [gapAge]
  | succ w ih =>
    cases xs with
    | nil => simp [gapAge]
    | cons x xs =>
      simp only [gapAge]
      split
      · omega
      · have := ih xs; omega

lemma inGap_getElem_gapAge {a b : ℝ} {w : ℕ} {xs : List ℝ}
    (hw : w ≤ xs.length) (ha : gapAge a b w xs < w) :
    InGap a b (xs[gapAge a b w xs]'(ha.trans_le hw)) := by
  classical
  induction w generalizing xs with
  | zero => omega
  | succ w ih =>
    cases xs with
    | nil => simp at hw
    | cons x xs =>
      by_cases hx : InGap a b x
      · simp [gapAge, hx]
      · have hw' : w ≤ xs.length := by simpa using hw
        have ha' : gapAge a b w xs < w := by simpa [gapAge, hx] using ha
        simpa [gapAge, hx] using ih hw' ha'

lemma gapRecovery_cons_of_not_inGap {xs : List ℝ} {a h x : ℝ} {M : ℕ}
    (hh : 0 < h) (hM : 0 < M) (hx : ¬ InGap a (a + M * h) x) :
    gapRecovery (Qp (x :: xs)) a h M =
      gapRecovery (Qp xs) a h M - ((M : ℝ) - 1) * h := by
  have hMc : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMh : h ≤ (M : ℝ) * h := by nlinarith
  obtain ⟨j, hj₁, hj₂⟩ := (lift_or_cell a (a + M * h) x (by linarith)).resolve_left hx
  have hp (u : ℝ) (hu₁ : a ≤ u) (hu₂ : u ≤ a + M * h) :
      phi x u = -((u - x - j) ^ 2 - (u - x - j) + 1 / 6) / 2 := by
    have he : (u - x - j) + j = u - x := by ring
    rw [phi, ← he, B2_kernel.int_shift, B2_eq_on (by linarith) (by linarith)]
    ring
  unfold gapRecovery sl
  rw [Qp_cons]
  simp only
  rw [hp a le_rfl (by linarith), hp (a + h) (by linarith) (by linarith),
    hp (a + (↑M - 1) * h) (by nlinarith) (by nlinarith),
    hp (a + ↑M * h) (by linarith) le_rfl]
  rw [show a + ↑M * h - (a + (↑M - 1) * h) = h by ring,
    show a + h - a = h by ring]
  field_simp [hh.ne']
  ring

private lemma gapRecovery_le_window {init ys : List ℝ} (hy : GreedyFrom B2 init ys)
    {w M : ℕ} {a h : ℝ} (hyw : init.length + w < ys.length)
    (hM : 0 < M) (hh : 0 < h) (hL : (M : ℝ) * h ≤ 1) :
    gapRecovery (Qp ys) a h M ≤
      (2 + (init.length : ℝ) ^ 2 / (4 * ((ys.length : ℝ) - init.length - w) * h)) *
        gapProfile M := by
  have hlen : (init.length : ℝ) + w < ys.length := by exact_mod_cast hyw
  have hdw : (0 : ℝ) < ys.length - init.length - w := by linarith
  have hden : (0 : ℝ) < 4 * ((ys.length : ℝ) - init.length - w) * h := by positivity
  have hQ : LogChordBound (Qp ys) h
      (2 + (init.length : ℝ) ^ 2 / (4 * ((ys.length : ℝ) - init.length - w) * h)) := by
    intro u v z huv hvz huz
    have hw0 := Nat.cast_nonneg (α := ℝ) w
    have hd : (init.length : ℝ) < ys.length := by linarith
    refine (Qp_chordGap_log_ge hy hd hh huv hvz huz).trans ?_
    have he := (min_le_right (init.length : ℝ) _).trans
      (div_le_div_of_nonneg_left (sq_nonneg (init.length : ℝ)) hden
        (show 4 * ((ys.length : ℝ) - init.length - w) * h ≤
          4 * ((ys.length : ℝ) - init.length) * h from mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hh.le))
    exact mul_le_mul_of_nonneg_right (by linarith) (logChordProfile_nonneg (by linarith) (by linarith))
  exact gapRecovery_le hQ hh (by positivity) hM hL

/-- The logarithmic chord bound retains the exact curvature of all insertions since the
last point in the gap, including insertions at its endpoints. -/
theorem gapRecovery_le_age {init xs : List ℝ} (hxs : GreedyFrom B2 init xs)
    {w M : ℕ} {a h : ℝ} (hw : init.length + w < xs.length)
    (hM : 0 < M) (hh : 0 < h) (hL : (M : ℝ) * h ≤ 1) :
    gapRecovery (Qp xs) a h M ≤
      (2 + (init.length : ℝ) ^ 2 / (4 * ((xs.length : ℝ) - init.length - w) * h)) *
        gapProfile M - (gapAge a (a + M * h) w xs : ℝ) * ((M : ℝ) - 1) * h := by
  classical
  induction w generalizing xs with
  | zero => simpa [gapAge] using gapRecovery_le_window hxs hw hM hh hL
  | succ w ih =>
    cases hxs with
    | base => omega
    | @step ys x hy hx =>
      by_cases hi : InGap a (a + M * h) x
      · simpa [gapAge, hi] using gapRecovery_le_window (hy.step hx) hw hM hh hL
      · have hw' : init.length + w < ys.length := by simp only [List.length_cons] at hw; omega
        have he := ih hy hw'
        rw [gapRecovery_cons_of_not_inGap hh hM hi]
        simp only [gapAge, if_neg hi, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [show (ys.length : ℝ) + 1 - init.length - ((w : ℝ) + 1) =
          (ys.length : ℝ) - init.length - w by ring]
        linarith only [he]

private noncomputable def cyclicLeft (Q : ℝ → ℝ) (N : ℕ) (x : ℕ) : ℝ :=
  sl Q (((x : ℝ) - 1) / N) ((x : ℝ) / N)

private lemma tx_eq_cyclicLeft (Q : ℝ → ℝ) (N x : ℕ) :
    tx Q N x = cyclicLeft Q N (x + 1) - cyclicLeft Q N x := by
  simp [tx, cyclicLeft]

private lemma cyclicLeft_add_period {Q : ℝ → ℝ} {N : ℕ}
    (hper : ∀ u, Q (u + 1) = Q u) (hN : 0 < N) (x : ℕ) :
    cyclicLeft Q N (x + N) = cyclicLeft Q N x := by
  have hN₀ : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hshift (a : ℝ) : (a + N) / N = a / N + 1 := by rw [add_div, div_self hN₀]
  simp only [cyclicLeft, Nat.cast_add]
  rw [show (x : ℝ) + N - 1 = ((x : ℝ) - 1) + N by ring, hshift, hshift]
  unfold sl
  rw [hper, hper, add_sub_add_right_eq_sub]


private lemma not_shared_inGap {a b c d x : ℝ} (hbc : b ≤ c) (hspan : d ≤ a + 1)
    (hab : InGap a b x) (hcd : InGap c d x) : False := by
  obtain ⟨k, hak, hkb⟩ := hab
  obtain ⟨j, hcj, hjd⟩ := hcd
  have hkj : k < j := by exact_mod_cast (show (k : ℝ) < j by linarith)
  have hkj' : (k : ℝ) + 1 ≤ j := by exact_mod_cast (show k + 1 ≤ j by omega)
  linarith

/-- The negative jump sum over any selected set of mesh points is bounded by the
cyclic gap costs. The ages below the window cap are pairwise distinct. -/
theorem sum_neg_tx_le_gapAges {init xs : List ℝ} (hxs : GreedyFrom B2 init xs)
    {N : ℕ} (hN : 2 ≤ N) (hw : init.length + N < xs.length)
    (α : ℝ) (S : Finset ℕ) (hS : S ⊆ range N) (hk : 0 < S.card) :
    ∃ M A : ℕ → ℕ,
      (∀ i ∈ range S.card, 0 < M i ∧ A i ≤ N) ∧
      (∑ i ∈ range S.card, M i) = N ∧
      (∀ i ∈ range S.card, ∀ j ∈ range S.card, A i = A j → A i < N → i = j) ∧
      (∑ i ∈ S, -tx (fun t => Qp xs (α + t)) N i) ≤
        ∑ i ∈ range S.card,
          ((2 + (init.length : ℝ) ^ 2 /
            (4 * ((xs.length : ℝ) - init.length - N) * (1 / N))) * gapProfile (M i) -
              (A i : ℝ) * ((M i : ℝ) - 1) / N) := by
  let Q (t : ℝ) := Qp xs (α + t)
  have hper (u : ℝ) : Q (u + 1) = Q u := by simp only [Q, ← add_assoc, Qp_per]
  let k := S.card
  let e := S.orderEmbOfFin (rfl : S.card = k)
  let a := e ⟨0, hk⟩
  let s (i : ℕ) := if hi : i < k then e ⟨i, hi⟩ else a + N
  have hs₀ : s 0 = a := dif_pos hk
  have hsk : s k = a + N := dif_neg (Nat.lt_irrefl k)
  have hmem (i : Fin k) : e i ∈ S := Finset.orderEmbOfFin_mem _ _ _
  have hgrid (i : Fin k) : e i < N := Finset.mem_range.mp (hS (hmem i))
  have hstep (i : ℕ) (hi : i < k) : s i < s (i + 1) ∧ s (i + 1) ≤ s i + N := by
    dsimp only [s]
    by_cases hj : i + 1 < k
    · rw [dif_pos hi, dif_pos hj]
      exact ⟨e.strictMono (show (⟨i, hi⟩ : Fin k) < ⟨i + 1, hj⟩ from Nat.lt_succ_self i),
        by have := hgrid ⟨i + 1, hj⟩; omega⟩
    · rw [dif_pos hi, dif_neg hj]
      have ha : a ≤ e ⟨i, hi⟩ := e.monotone (Nat.zero_le i)
      have hiN := hgrid ⟨i, hi⟩
      omega
  let M (i : ℕ) := s (i + 1) - s i
  have hgap (i : ℕ) (hi : i < k) : 0 < M i ∧ M i ≤ N ∧ s i + M i = s (i + 1) := by
    have := hstep i hi
    dsimp [M]
    omega
  have hsum : ∑ i ∈ Finset.range k, M i = N := by
    have hcast : ∑ i ∈ Finset.range k, (M i : ℤ) = N := calc
      _ = ∑ i ∈ Finset.range k, ((s (i + 1) : ℤ) - s i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Int.ofNat_sub (Nat.le_of_lt (hstep i (Finset.mem_range.mp hi)).1)
      _ = N := by rw [Finset.sum_range_sub (fun i => (s i : ℤ)), hs₀, hsk, Nat.cast_add]; ring
    exact_mod_cast hcast
  have hindex (f : ℕ → ℝ) : ∑ i ∈ Finset.range k, f (s i) = ∑ x ∈ S, f x := by
    refine Finset.sum_bij (fun i hi => e ⟨i, Finset.mem_range.mp hi⟩) (fun i hi => hmem _) ?_ ?_ ?_
    · intro i hi j hj hij
      exact congrArg Fin.val (e.injective hij)
    · intro x hx
      let j := (S.orderIsoOfFin (rfl : S.card = k)).symm ⟨x, hx⟩
      exact ⟨j, Finset.mem_range.mpr j.isLt,
        congrArg Subtype.val ((S.orderIsoOfFin (rfl : S.card = k)).apply_symm_apply ⟨x, hx⟩)⟩
    · intro i hi
      dsimp only [s]
      rw [dif_pos (Finset.mem_range.mp hi)]
  have hcycle : ∑ i ∈ Finset.range k, (cyclicLeft Q N (s (i + 1)) - cyclicLeft Q N (s i + 1)) =
      ∑ x ∈ S, -tx Q N x := by
    have hshift : ∑ i ∈ Finset.range k, (cyclicLeft Q N (s (i + 1)) - cyclicLeft Q N (s i)) = 0 := by
      rw [Finset.sum_range_sub (fun i => cyclicLeft Q N (s i)), hs₀, hsk,
        cyclicLeft_add_period hper (by omega), sub_self]
    have hdiff := hindex (fun x => -tx Q N x)
    simp only [tx_eq_cyclicLeft, neg_sub, Finset.sum_sub_distrib] at hdiff ⊢
    rw [Finset.sum_sub_distrib] at hshift
    linarith
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)

  let p (i : ℕ) := α + (s i : ℝ) / N
  let A (i : ℕ) := gapAge (p i) (p (i + 1)) N xs
  have hpeq (i : ℕ) (hi : i < k) : p (i + 1) = p i + (M i : ℝ) * (1 / N) := by
    have he : (s i : ℝ) + M i = s (i + 1) := by exact_mod_cast (hgap i hi).2.2
    simp only [p, mul_one_div, add_assoc, ← add_div, he]
  have hpmono : MonotoneOn p (Set.Iic k) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Iic
    intro i _hi _hlt hj
    have hsucc : i + 1 ≤ k := hj
    have hi' : i < k := by omega
    have hs' : (s i : ℝ) ≤ s (i + 1) := by exact_mod_cast (hstep i hi').1.le
    exact add_le_add_right (div_le_div_of_nonneg_right hs' hN₀.le) α
  have hspan : p k = p 0 + 1 := by
    simp only [p, hs₀, hsk, Nat.cast_add, add_div, div_self hN₀.ne', add_assoc]
  have ha_inj (i j : ℕ) (hi : i < k) (hj : j < k) (hij : A i = A j) (ha : A i < N)
      (hlt : i < j) : False := by
    have hw' : N ≤ xs.length := by omega
    have hleft := inGap_getElem_gapAge hw' ha
    have hright := inGap_getElem_gapAge hw' (hij ▸ ha : A j < N)
    have helem : (xs[A i]'(ha.trans_le hw')) = (xs[A j]'((hij ▸ ha).trans_le hw')) := by
      apply (List.getElem_eq_iff (ha.trans_le hw')).mpr
      exact (congrArg (fun k => xs[k]?) hij).trans ((List.getElem_eq_iff ((hij ▸ ha).trans_le hw')).mp rfl)
    have hbc : p (i + 1) ≤ p j :=
      hpmono (show i + 1 ≤ k by omega) (show j ≤ k by omega) (by omega)
    have hcd : p (j + 1) ≤ p i + 1 := calc
      _ ≤ p k := hpmono (show j + 1 ≤ k by omega) (show k ≤ k by rfl) (by omega)
      _ ≤ p i + 1 := by
        rw [hspan]
        exact add_le_add_left (hpmono (by simp) (show i ≤ k by omega) (Nat.zero_le i)) _
    exact not_shared_inGap hbc hcd hleft (helem.symm ▸ hright)
  have hchain (i : ℕ) (hi : i ∈ range k) :
      cyclicLeft Q N (s (i + 1)) - cyclicLeft Q N (s i + 1) ≤
        (2 + (init.length : ℝ) ^ 2 /
          (4 * ((xs.length : ℝ) - init.length - N) * (1 / N))) * gapProfile (M i) -
            (A i : ℝ) * ((M i : ℝ) - 1) / N := by
    obtain ⟨hm, hmN, heq⟩ := hgap i (mem_range.mp hi)
    have hmN' : (M i : ℝ) ≤ N := by exact_mod_cast hmN
    have heq' : (s i : ℝ) + M i = s (i + 1) := by exact_mod_cast heq
    have hlen : (M i : ℝ) * (1 / N) ≤ 1 := by
      rw [mul_one_div, div_le_one hN₀]
      exact hmN'
    have hc := gapRecovery_le_age hxs hw hm (a := p i) (by positivity : 0 < 1 / (N : ℝ)) hlen
    have hr : gapRecovery (Qp xs) (p i) (1 / N) (M i) =
        cyclicLeft Q N (s (i + 1)) - cyclicLeft Q N (s i + 1) := by
      unfold gapRecovery cyclicLeft sl
      simp only [p, Q, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
        mul_one_div, add_assoc, ← add_div, heq']
      rw [show (s i : ℝ) + (M i - 1) = (s (i + 1) : ℝ) - 1 by linarith]
      simp only [add_sub_add_left_eq_sub]
    simpa only [hr, A, hpeq i (mem_range.mp hi), mul_one_div] using hc
  refine ⟨M, A, fun i hi => ⟨(hgap i (mem_range.mp hi)).1, gapAge_le ..⟩, hsum, ?_, ?_⟩
  · intro i hi j hj he ha
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact False.elim (ha_inj i j (mem_range.mp hi) (mem_range.mp hj) he ha hij)
    · rfl
    · exact False.elim (ha_inj j i (mem_range.mp hj) (mem_range.mp hi) he.symm (he ▸ ha) hji)
  · rw [← hcycle]
    exact sum_le_sum hchain

private lemma exists_ranked_indices {k N : ℕ} (hk : k ≤ N) (key : ℕ → ℕ)
    (hkey : ∀ i < k, ∀ j < k, key i = key j → key i < N → i = j) :
    ∃ r : ℕ → ℕ, (∀ i < k, r i < k) ∧ (∀ i < k, i ≤ key (r i)) ∧
      (∀ i < k, ∀ j < k, i < j → key (r i) ≤ key (r j)) ∧
      (∀ {β : Type} [AddCommMonoid β] (f : ℕ → β),
        ∑ i ∈ range k, f (r i) = ∑ i ∈ range k, f i) := by
  let cmp (i j : ℕ) := decide (key i ≤ key j)
  let l := (List.range k).mergeSort cmp
  have hp : l.Perm (List.range k) := List.mergeSort_perm _ _
  have hl : l.length = k := hp.length_eq.trans List.length_range
  have hd : l.Nodup := hp.nodup_iff.mpr List.nodup_range
  have hs : l.Pairwise (fun i j => cmp i j) :=
    List.pairwise_mergeSort (le := cmp)
      (fun i j m hij hjm => decide_eq_true (le_trans (of_decide_eq_true hij) (of_decide_eq_true hjm)))
      (fun i j => by simp [cmp, le_total]) _
  let r (i : ℕ) := l.getD i 0
  have hr (i : ℕ) (hi : i < k) : r i = l[i]'(hl ▸ hi) :=
    (List.getElem_eq_getD 0).symm
  have hm (i : ℕ) (hi : i < k) : r i < k := by
    rw [hr i hi, ← List.mem_range]
    exact hp.mem_iff.mp (List.getElem_mem _)
  have hinj {i j : ℕ} (hi : i < k) (hj : j < k) (e : r i = r j) : i = j := by
    rw [hr i hi, hr j hj] at e
    exact hd.getElem_inj_iff.mp e
  have hord (i : ℕ) (hi : i < k) (j : ℕ) (hj : j < k) (hij : i < j) :
      key (r i) ≤ key (r j) := by
    rw [hr i hi, hr j hj]
    exact of_decide_eq_true (List.pairwise_iff_getElem.mp hs i j _ _ hij)
  refine ⟨r, hm, ?_, hord, ?_⟩
  · intro i hi
    by_cases hcap : key (r i) < N
    · have hcard : (range (i + 1)).card ≤ (range (key (r i) + 1)).card := by
        apply card_le_card_of_injOn (fun j => key (r j))
        · intro j hj
          have hj' : j ≤ i := by have := mem_range.mp hj; omega
          apply mem_range.mpr
          rcases lt_or_eq_of_le hj' with hji | rfl
          · exact Nat.lt_succ_of_le (hord j (hj'.trans_lt hi) i hi hji)
          · exact Nat.lt_succ_self _
        · intro j hj m hm' hjm
          have hj' : j ≤ i := by have := mem_range.mp hj; omega
          have hm'' : m < k := by have := mem_range.mp hm'; omega
          have hc : key (r j) < N := by
            rcases lt_or_eq_of_le hj' with hji | rfl
            · exact (hord j (hj'.trans_lt hi) i hi hji).trans_lt hcap
            · exact hcap
          exact hinj (hj'.trans_lt hi) hm'' (hkey _ (hm _ (hj'.trans_lt hi)) _ (hm _ hm'') hjm hc)
      simpa only [card_range, Nat.add_le_add_iff_right] using hcard
    · omega
  · intro β _ f
    refine sum_bij (fun i _ => r i) (fun i hi => mem_range.mpr (hm i (mem_range.mp hi))) ?_ ?_ ?_
    · exact fun i hi j hj => hinj (mem_range.mp hi) (mem_range.mp hj)
    · intro j hj
      have hj' : j ∈ l := hp.mem_iff.mpr (List.mem_range.mpr (mem_range.mp hj))
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hj'
      have hi' : i < k := hl ▸ hi
      exact ⟨i, mem_range.mpr hi', (hr i hi').trans he⟩
    · simp

/-- Ordered cyclic gap costs with the age of the gap at index `i` replaced by `i`.
Nontrivial gaps are listed first. -/
theorem sum_neg_tx_le_ranked_gaps {init xs : List ℝ} (hxs : GreedyFrom B2 init xs)
    {N : ℕ} (hN : 2 ≤ N) (hw : init.length + N < xs.length)
    (α : ℝ) (S : Finset ℕ) (hS : S ⊆ range N) (hk : 0 < S.card) :
    ∃ M : ℕ → ℕ,
      (∀ i ∈ range S.card, 0 < M i) ∧
      (∑ i ∈ range S.card, M i) = N ∧
      (∀ i < S.card, ∀ j < S.card, i < j → M i = 1 → M j = 1) ∧
      (∑ i ∈ S, -tx (fun t => Qp xs (α + t)) N i) ≤
        ∑ i ∈ range S.card,
          ((2 + (init.length : ℝ) ^ 2 /
            (4 * ((xs.length : ℝ) - init.length - N) * (1 / N))) * gapProfile (M i) -
              (i : ℝ) * ((M i : ℝ) - 1) / N) := by
  classical
  obtain ⟨L, A, hp, hsum, hinj, hb⟩ := sum_neg_tx_le_gapAges hxs hN hw α S hS hk
  let key (i : ℕ) := if L i = 1 then N + 1 else A i
  obtain ⟨r, hr, hra, hord, hsumr⟩ := exists_ranked_indices (N := N) (by simpa using card_le_card hS) key
    (fun i hi j hj he hc => by
      have hi' : L i ≠ 1 := by intro hi'; simp [key, hi'] at hc
      have hj' : L j ≠ 1 := by
        intro hj'
        rw [he, show key j = N + 1 by simp [key, hj']] at hc
        omega
      simp only [key, if_neg hi', if_neg hj'] at he hc
      exact hinj i (mem_range.mpr hi) j (mem_range.mpr hj) he hc)
  refine ⟨L ∘ r, fun i hi => (hp _ (mem_range.mpr (hr i (mem_range.mp hi)))).1,
    (hsumr L).trans hsum, ?_, ?_⟩
  · intro i hi j hj hij hLi
    have h := hord i hi j hj hij
    change L (r i) = 1 at hLi
    change L (r j) = 1
    by_contra hLj
    simp only [key, if_pos hLi, if_neg hLj] at h
    have := (hp _ (mem_range.mpr (hr j hj))).2
    omega
  · refine hb.trans ?_
    rw [← hsumr]
    apply sum_le_sum
    intro i hi
    change _ - (A (r i) : ℝ) * ((L (r i) : ℝ) - 1) / N ≤
      _ - (i : ℝ) * ((L (r i) : ℝ) - 1) / N
    by_cases he : L (r i) = 1
    · simp [he]
    · have ha : (i : ℝ) ≤ A (r i) := by
        exact_mod_cast (show i ≤ A (r i) by simpa only [key, if_neg he] using hra i (mem_range.mp hi))
      have hL : (1 : ℝ) ≤ L (r i) := by exact_mod_cast (hp _ (mem_range.mpr (hr i (mem_range.mp hi)))).1
      apply sub_le_sub_left
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hL)) (by positivity)

end GreedyDiscrepancy.Circle
