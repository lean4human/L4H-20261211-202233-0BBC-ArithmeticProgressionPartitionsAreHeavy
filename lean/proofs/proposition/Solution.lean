import Mathlib
import Target

open PNimArithmeticProgression

private lemma grundy_eq (p : Position) :
    grundy p = mex ((moves p).map grundy).toFinset := by
  rw [grundy, WellFounded.fix_eq]
  congr 1
  ext x
  simp only [List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl⟩

private lemma mex_not_mem (s : Finset Nat) : mex s ∉ s := by
  have hmem : mex s ∈ Finset.range (s.card + 1) \ s := Finset.min'_mem _ _
  exact (Finset.mem_sdiff.mp hmem).2

private lemma mex_le_of_not_mem {s : Finset Nat} {m : Nat} (hm : m ∉ s) : mex s ≤ m := by
  by_cases hlt : m < s.card + 1
  · exact Finset.min'_le _ m (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt, hm⟩)
  · have hmem : mex s ∈ Finset.range (s.card + 1) \ s := Finset.min'_mem _ _
    have hlt2 : mex s < s.card + 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hmem).1
    omega

private lemma le_mex_of_forall_lt {s : Finset Nat} {m : Nat} (h : ∀ v < m, v ∈ s) : m ≤ mex s := by
  by_contra hlt
  have hlt' : mex s < m := Nat.lt_of_not_ge hlt
  exact mex_not_mem s (h (mex s) hlt')

private def IsPart (p : Position) : Prop :=
  p.Pairwise (· ≥ ·) ∧ ∀ x ∈ p, 0 < x

private def DistinctGe2 (p : Position) : Prop :=
  p.Pairwise (fun a b => b < a ∨ (a = 1 ∧ b = 1)) ∧ ∀ x ∈ p, 0 < x

private lemma DistinctGe2.isPart {p : Position} (hp : DistinctGe2 p) : IsPart p := by
  refine ⟨hp.1.imp (fun {a b} h => ?_), hp.2⟩
  rcases h with h | ⟨rfl, rfl⟩ <;> omega

private def hook : Position → Nat
  | [] => 0
  | a :: l => a + l.length

private lemma hook_eq_headD {p : Position} (hp : p ≠ []) :
    hook p = p.headD 0 + p.length - 1 := by
  cases p with
  | nil => contradiction
  | cons a l =>
    simp [hook]

private lemma filter_range_lt {w n : Nat} (hn : n ≤ w) (P : Nat → Bool) :
    ((List.range w).filter P).filter (fun j => decide (j < n)) = (List.range n).filter P := by
  rw [List.filter_filter]
  have hcomm : (fun a => decide (a < n) && P a) = (fun a => P a && decide (a < n)) := by
    funext a; exact Bool.and_comm _ _
  rw [hcomm, ← List.filter_filter]
  congr 1
  have hsplit : List.range w = List.range n ++ List.range' n (w - n) := by
    have : w = n + (w - n) := by omega
    conv_lhs => rw [this]
    rw [List.range_add]
    simp [List.range'_eq_map_range]
  rw [hsplit, List.filter_append]
  have hleft : (List.range n).filter (fun a => decide (a < n)) = List.range n := by
    apply List.filter_eq_self.mpr
    intro a ha
    exact decide_eq_true (List.mem_range.mp ha)
  have hright : (List.range' n (w - n)).filter (fun a => decide (a < n)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    rw [List.mem_range'] at ha
    simp only [decide_eq_true_eq]
    omega
  rw [hleft, hright, List.append_nil]

private lemma nodup_filter_lt_diff {D : List Nat} (hD : D.Nodup) {m n : Nat} (hmn : m ≤ n) :
    (D.filter (fun j => decide (j < n))).length - (D.filter (fun j => decide (j < m))).length ≤ n - m := by
  have hsub : (D.filter (fun j => decide (j < m))).toFinset ⊆
      (D.filter (fun j => decide (j < n))).toFinset := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx ⊢
    exact ⟨hx.1, lt_of_lt_of_le hx.2 hmn⟩
  have hcard1 : (D.filter (fun j => decide (j < n))).length =
      (D.filter (fun j => decide (j < n))).toFinset.card :=
    (List.toFinset_card_of_nodup (hD.filter _)).symm
  have hcard2 : (D.filter (fun j => decide (j < m))).length =
      (D.filter (fun j => decide (j < m))).toFinset.card :=
    (List.toFinset_card_of_nodup (hD.filter _)).symm
  rw [hcard1, hcard2, ← Finset.card_sdiff_of_subset hsub]
  have hsdiff : (D.filter (fun j => decide (j < n))).toFinset \
      (D.filter (fun j => decide (j < m))).toFinset ⊆ Finset.Ico m n := by
    intro x hx
    simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      Finset.mem_Ico] at hx ⊢
    exact ⟨Nat.le_of_not_lt (fun hlt => hx.2 ⟨hx.1.1, hlt⟩), hx.1.2⟩
  calc ((D.filter (fun j => decide (j < n))).toFinset \
        (D.filter (fun j => decide (j < m))).toFinset).card
      ≤ (Finset.Ico m n).card := Finset.card_le_card hsdiff
    _ = n - m := Nat.card_Ico m n

private lemma sub_filter_mono {D : List Nat} (hD : D.Nodup) {m n : Nat} (hmn : m ≤ n) :
    m - (D.filter (fun j => decide (j < m))).length ≤
      n - (D.filter (fun j => decide (j < n))).length := by
  have hdiff := nodup_filter_lt_diff hD hmn
  have hle : (D.filter (fun j => decide (j < m))).length ≤
      (D.filter (fun j => decide (j < n))).length := by
    have h1 : (D.filter (fun j => decide (j < m))).length =
        (D.filter (fun j => decide (j < m))).toFinset.card :=
      (List.toFinset_card_of_nodup (hD.filter _)).symm
    have h2 : (D.filter (fun j => decide (j < n))).length =
        (D.filter (fun j => decide (j < n))).toFinset.card :=
      (List.toFinset_card_of_nodup (hD.filter _)).symm
    rw [h1, h2]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx ⊢
    exact ⟨hx.1, lt_of_lt_of_le hx.2 hmn⟩
  omega

private lemma deleteColumns_isPart {p D : Position} (hp : IsPart p) (hD : D.Nodup) :
    IsPart (deleteColumns p D) := by
  refine ⟨?_, ?_⟩
  · unfold deleteColumns
    apply List.Pairwise.filter
    exact hp.1.map (fun n => n - (D.filter (fun j => decide (j < n))).length)
      (fun {a b} (hab : b ≤ a) => sub_filter_mono hD hab)
  · intro x hx
    unfold deleteColumns at hx
    simp only [List.mem_filter, bne_iff_ne, ne_eq] at hx
    omega

private lemma rowMove_isPart_hook {p q : Position} (hp : IsPart p) (hq : q ∈ rowMoves p) :
    IsPart q ∧ hook q < hook p := by
  simp only [rowMoves, List.mem_filter, List.mem_sublists, decide_eq_true_eq] at hq
  rcases hq with ⟨hsub, hlen⟩
  have hqPart : IsPart q := ⟨hp.1.sublist hsub, fun x hx => hp.2 x (hsub.subset hx)⟩
  refine ⟨hqPart, ?_⟩
  cases p with
  | nil => simp at hlen
  | cons a l =>
    cases q with
    | nil =>
      have ha : 0 < a := hp.2 a List.mem_cons_self
      simp only [hook]
      omega
    | cons b m =>
      have hb_mem : b ∈ a :: l := hsub.subset List.mem_cons_self
      have hba : b ≤ a := by
        rcases List.mem_cons.mp hb_mem with rfl | hbl
        · exact le_rfl
        · exact (List.pairwise_cons.mp hp.1).1 b hbl
      simp only [hook, List.length_cons] at hlen ⊢
      omega

private lemma colMove_isPart_hook {p q : Position} (hp : IsPart p) (hq : q ∈ columnMoves p) :
    IsPart q ∧ hook q < hook p := by
  simp only [columnMoves, List.mem_map, List.mem_filter, List.mem_sublists, bne_iff_ne, ne_eq] at hq
  rcases hq with ⟨D, ⟨hDsub, hDne⟩, rfl⟩
  have hDnodup : D.Nodup := List.nodup_range.sublist hDsub
  have hqPart := deleteColumns_isPart hp hDnodup
  refine ⟨hqPart, ?_⟩
  cases p with
  | nil =>
    simp only [List.headD_nil, List.range_zero, List.sublist_nil] at hDsub
    exact absurd hDsub hDne
  | cons a l =>
    have ha : 0 < a := hp.2 a List.mem_cons_self
    have hDlt : ∀ j ∈ D, j < a := fun j hj => List.mem_range.mp (hDsub.subset hj)
    have hDfilt : (D.filter (fun j => decide (j < a))).length = D.length := by
      rw [List.filter_eq_self.mpr (fun j hj => decide_eq_true (hDlt j hj))]
    have hDpos : 0 < D.length := List.length_pos_of_ne_nil hDne
    have hlen_le : (deleteColumns (a :: l) D).length ≤ (a :: l).length := by
      unfold deleteColumns
      calc ((a :: l).map _ |>.filter _).length
          ≤ ((a :: l).map _).length := List.length_filter_le _ _
        _ = (a :: l).length := List.length_map _
    cases hqeq : deleteColumns (a :: l) D with
    | nil =>
      simp only [hook]
      omega
    | cons b m =>
      have hb_mem : b ∈ (a :: l).map (fun n => n - (D.filter (fun j => decide (j < n))).length) := by
        have : b ∈ deleteColumns (a :: l) D := by rw [hqeq]; exact List.mem_cons_self
        unfold deleteColumns at this
        exact (List.mem_filter.mp this).1
      rcases List.mem_map.mp hb_mem with ⟨n, hn, rfl⟩
      have hna : n ≤ a := by
        rcases List.mem_cons.mp hn with rfl | hnl
        · exact le_rfl
        · exact (List.pairwise_cons.mp hp.1).1 n hnl
      have hble : n - (D.filter (fun j => decide (j < n))).length ≤
          a - (D.filter (fun j => decide (j < a))).length := sub_filter_mono hDnodup hna
      rw [hDfilt] at hble
      rw [hqeq] at hlen_le
      simp only [hook, List.length_cons] at hlen_le ⊢
      omega

private lemma grundy_le_hook : ∀ n : Nat, ∀ p : Position, p.sum = n → IsPart p → grundy p ≤ hook p := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hsum hp
    rw [grundy_eq]
    apply mex_le_of_not_mem
    intro hmem
    simp only [List.mem_toFinset, List.mem_map] at hmem
    rcases hmem with ⟨q, hq, hgq⟩
    have hq_sum : q.sum < p.sum := by
      simp only [moves, List.mem_filter, decide_eq_true_eq] at hq
      exact hq.2
    have hq_rc : q ∈ rowMoves p ∨ q ∈ columnMoves p := by
      simp only [moves, List.mem_filter, List.mem_append] at hq
      exact hq.1
    have ⟨hqPart, hqHook⟩ : IsPart q ∧ hook q < hook p := by
      rcases hq_rc with hr | hc
      · exact rowMove_isPart_hook hp hr
      · exact colMove_isPart_hook hp hc
    have hle := ih q.sum (by omega) q rfl hqPart
    omega

private lemma sum_lt_of_rowMove {p q : Position} (hp : IsPart p) (hq : q ∈ rowMoves p) :
    q.sum < p.sum := by
  simp only [rowMoves, List.mem_filter, List.mem_sublists, decide_eq_true_eq] at hq
  rcases hq with ⟨hsub, hlen⟩
  have h1 : ∀ {a b : List Nat}, a.Sublist b → (∀ x ∈ b, 0 < x) → a.length < b.length → a.sum < b.sum := by
    intro a b hab
    induction hab with
    | slnil => intro _ h; simp at h
    | cons x h ih =>
      intro hpos hlt
      have hx : 0 < x := hpos x List.mem_cons_self
      have hle : _ ≤ _ := h.sum_le_sum (fun y _ => Nat.zero_le y)
      simp only [List.sum_cons]
      omega
    | cons_cons x h ih =>
      intro hpos hlt
      simp only [List.length_cons, List.sum_cons] at hlt ⊢
      have := ih (fun y hy => hpos y (List.mem_cons_of_mem _ hy)) (by omega)
      omega
  exact h1 hsub hp.2 hlen

private lemma sum_lt_of_colMove {p q : Position} (hp : IsPart p) (hq : q ∈ columnMoves p) :
    q.sum < p.sum := by
  simp only [columnMoves, List.mem_map, List.mem_filter, List.mem_sublists, bne_iff_ne, ne_eq] at hq
  rcases hq with ⟨D, ⟨hDsub, hDne⟩, rfl⟩
  cases p with
  | nil =>
    simp only [List.headD_nil, List.range_zero, List.sublist_nil] at hDsub
    exact absurd hDsub hDne
  | cons a l =>
    have hDlt : ∀ j ∈ D, j < a := fun j hj => List.mem_range.mp (hDsub.subset hj)
    have hDfilt : (D.filter (fun j => decide (j < a))).length = D.length := by
      rw [List.filter_eq_self.mpr (fun j hj => decide_eq_true (hDlt j hj))]
    have hDpos : 0 < D.length := List.length_pos_of_ne_nil hDne
    have ha : 0 < a := hp.2 a List.mem_cons_self
    unfold deleteColumns
    have hfilt_le : ((a :: l).map (fun n => n - (D.filter (fun j => decide (j < n))).length) |>.filter (· != 0)).sum ≤
        ((a :: l).map (fun n => n - (D.filter (fun j => decide (j < n))).length)).sum :=
      List.filter_sublist.sum_le_sum (fun _ _ => Nat.zero_le _)
    have htail : ∀ (xs : List Nat),
        (xs.map (fun n => n - (D.filter (fun j => decide (j < n))).length)).sum ≤ xs.sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        have := Nat.sub_le x (D.filter (fun j => decide (j < x))).length
        omega
    have hmap_lt : ((a :: l).map (fun n => n - (D.filter (fun j => decide (j < n))).length)).sum < (a :: l).sum := by
      simp only [List.map_cons, List.sum_cons, hDfilt]
      have := htail l
      omega
    omega

private lemma mem_moves_of_rowMove {p q : Position} (hp : IsPart p) (hq : q ∈ rowMoves p) :
    q ∈ moves p := by
  simp only [moves, List.mem_filter, List.mem_append, decide_eq_true_eq]
  exact ⟨Or.inl hq, sum_lt_of_rowMove hp hq⟩

private lemma mem_moves_of_colMove {p q : Position} (hp : IsPart p) (hq : q ∈ columnMoves p) :
    q ∈ moves p := by
  simp only [moves, List.mem_filter, List.mem_append, decide_eq_true_eq]
  exact ⟨Or.inr hq, sum_lt_of_colMove hp hq⟩

private lemma mem_columnMoves_of_filter {p : Position} (P : Nat → Bool)
    (hne : ((List.range (p.headD 0)).filter P) ≠ []) :
    deleteColumns p ((List.range (p.headD 0)).filter P) ∈ columnMoves p := by
  simp only [columnMoves, List.mem_map, List.mem_filter, List.mem_sublists, bne_iff_ne, ne_eq]
  exact ⟨(List.range (p.headD 0)).filter P, ⟨List.filter_sublist, hne⟩, rfl⟩

private lemma card_filter_range (n : Nat) (P : Nat → Bool) :
    ((List.range n).filter P).length = ((Finset.range n).filter (fun j => P j = true)).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter P)]
  congr 1
  ext x
  simp

private lemma distinctGe2_replicate_one (m : Nat) : DistinctGe2 (List.replicate m 1) := by
  refine ⟨?_, fun x hx => by rw [List.mem_replicate] at hx; omega⟩
  rw [List.pairwise_replicate]
  exact Or.inr (Or.inr ⟨rfl, rfl⟩)

private lemma distinctGe2_map_of_f {p : Position} (hp : DistinctGe2 p) (f : Nat → Nat)
    (hstrict : ∀ {a b}, b < a → (f b < f a ∨ (f a = 1 ∧ f b = 1)))
    (hone : f 1 = 1) (hpos : ∀ x ∈ p, 0 < f x) :
    DistinctGe2 (p.map f) := by
  refine ⟨?_, ?_⟩
  · apply List.Pairwise.map f _ hp.1
    intro a b hab
    rcases hab with hlt | ⟨rfl, rfl⟩
    · exact hstrict hlt
    · exact Or.inr ⟨hone, hone⟩
  · intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact hpos x hx

private lemma exists_distinctGe2_follower {p : Position} (hp : DistinctGe2 p) {v : Nat}
    (hv : v < hook p) :
    ∃ q ∈ moves p, DistinctGe2 q ∧ hook q = v := by
  cases p with
  | nil => simp [hook] at hv
  | cons w tail =>
    set p := w :: tail
    set k := p.length
    have hw_pos : 0 < w := hp.2 w List.mem_cons_self
    have hp_part : IsPart p := hp.isPart
    have hle_w : ∀ x ∈ p, x ≤ w := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact le_rfl
      · exact (List.pairwise_cons.mp hp_part.1).1 x hxt
    have hhook_p : hook p = w + tail.length := rfl
    have hk_eq : k = tail.length + 1 := rfl
    -- Case 1: v = 0
    by_cases hv0 : v = 0
    · refine ⟨[], mem_moves_of_rowMove hp_part ?_, ⟨List.Pairwise.nil, by simp⟩, by simp [hook, hv0]⟩
      simp only [rowMoves, List.mem_filter, List.mem_sublists, decide_eq_true_eq]
      exact ⟨List.nil_sublist _, by simp [p]⟩
    -- Case 2: w <= v
    by_cases hvw : w ≤ v
    · set t := v - w
      have ht_lt : t < tail.length := by omega
      set q := w :: tail.drop (tail.length - t)
      have hsub : q.Sublist p := List.Sublist.cons_cons w (List.drop_sublist _ _)
      have hqlen : q.length = t + 1 := by
        simp only [q, List.length_cons, List.length_drop]
        omega
      have hqrow : q ∈ rowMoves p := by
        simp only [rowMoves, List.mem_filter, List.mem_sublists, decide_eq_true_eq]
        exact ⟨hsub, by omega⟩
      refine ⟨q, mem_moves_of_rowMove hp_part hqrow,
        ⟨hp.1.sublist hsub, fun x hx => hp.2 x (hsub.subset hx)⟩, ?_⟩
      simp only [q, hook, List.length_drop]
      omega
    -- Now 1 <= v < w (so w >= 2)
    have hv_pos : 1 ≤ v := by omega
    have hv_lt_w : v < w := by omega
    have hw_ge2 : 2 ≤ w := by omega
    -- Case 3: k < v
    by_cases hkv : k < v
    · set c := w + k - v
      have hc_ge2 : 2 ≤ c := by omega
      have hc_lt_w : c < w := by omega
      let P : Nat → Bool := fun j => decide (1 ≤ j ∧ j < c)
      let D := (List.range w).filter P
      have hDne : D ≠ [] := by
        intro hnil
        have h1 : 1 ∈ D := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [P]; omega⟩
        rw [hnil] at h1
        exact List.not_mem_nil h1
      have hcol : deleteColumns p D ∈ columnMoves p := mem_columnMoves_of_filter P hDne
      have hf : ∀ n, 1 ≤ n → n ≤ w →
          n - (D.filter (fun j => decide (j < n))).length = if c < n then n + 1 - c else 1 := by
        intro n hn1 hnw
        rw [filter_range_lt hnw P, card_filter_range]
        have hset : (Finset.range n).filter (fun j => P j = true) = Finset.Ico 1 (min n c) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, P, decide_eq_true_eq, lt_min_iff]
          omega
        rw [hset, Nat.card_Ico]
        split_ifs <;> omega
      have hqeq : deleteColumns p D = p.map (fun n => if c < n then n + 1 - c else 1) := by
        unfold deleteColumns
        have hmap : p.map (fun n => n - (D.filter (fun j => decide (j < n))).length) =
            p.map (fun n => if c < n then n + 1 - c else 1) := by
          apply List.map_congr_left
          intro n hn
          exact hf n (hp.2 n hn) (hle_w n hn)
        rw [hmap]
        apply List.filter_eq_self.mpr
        intro y hy
        rcases List.mem_map.mp hy with ⟨n, _, rfl⟩
        split_ifs <;> simp <;> omega
      refine ⟨deleteColumns p D, mem_moves_of_colMove hp_part hcol, ?_, ?_⟩
      · rw [hqeq]
        apply distinctGe2_map_of_f hp
        · intro a b hab
          split_ifs with ha hb hb
          · left; omega
          · left; omega
          · omega
          · exact Or.inr ⟨rfl, rfl⟩
        · split_ifs <;> omega
        · intro x _; split_ifs <;> omega
      · rw [hqeq]
        simp only [p, List.map_cons, hook, List.length_map, if_pos hc_lt_w]
        omega
    -- Case 4: v = k
    by_cases hvk : v = k
    · let P : Nat → Bool := fun j => decide (1 ≤ j)
      let D := (List.range w).filter P
      have hDne : D ≠ [] := by
        intro hnil
        have h1 : 1 ∈ D := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [P]⟩
        rw [hnil] at h1
        exact List.not_mem_nil h1
      have hcol : deleteColumns p D ∈ columnMoves p := mem_columnMoves_of_filter P hDne
      have hf : ∀ n, 1 ≤ n → n ≤ w → n - (D.filter (fun j => decide (j < n))).length = 1 := by
        intro n hn1 hnw
        rw [filter_range_lt hnw P, card_filter_range]
        have hset : (Finset.range n).filter (fun j => P j = true) = Finset.Ico 1 n := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, P, decide_eq_true_eq]; omega
        rw [hset, Nat.card_Ico]; omega
      have hqeq : deleteColumns p D = List.replicate k 1 := by
        unfold deleteColumns
        have hmap : p.map (fun n => n - (D.filter (fun j => decide (j < n))).length) =
            List.replicate k 1 := by
          rw [← List.map_const']
          apply List.map_congr_left
          intro n hn
          exact hf n (hp.2 n hn) (hle_w n hn)
        rw [hmap]
        apply List.filter_eq_self.mpr
        intro y hy
        rw [List.mem_replicate] at hy
        simp [hy.2]
      refine ⟨deleteColumns p D, mem_moves_of_colMove hp_part hcol, ?_, ?_⟩
      · rw [hqeq]; exact distinctGe2_replicate_one k
      · rw [hqeq]
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [hk', List.replicate_succ]
        simp only [hook, List.length_replicate]
        omega
    -- Case 5: 1 <= v < k and v < w
    have hv_lt_k : v < k := by omega
    set r := (p.filter (fun n => decide (2 ≤ n))).length
    have hr_pos : 1 ≤ r := by
      have : w ∈ p.filter (fun n => decide (2 ≤ n)) :=
        List.mem_filter.mpr ⟨List.mem_cons_self, decide_eq_true hw_ge2⟩
      exact List.length_pos_of_mem this
    -- Subcase 5a: v <= r
    by_cases hvr : v ≤ r
    · have hv_idx : v - 1 < p.length := by omega
      set col := p[v - 1]'hv_idx - 1
      have hpv_ge2 : 2 ≤ p[v - 1]'hv_idx := by
        by_contra hlt
        have hlt' : p[v - 1]'hv_idx < 2 := Nat.lt_of_not_ge hlt
        have hge2_sub : (p.filter (fun n => decide (2 ≤ n))).length ≤ v - 1 := by
          have htake : p = p.take (v - 1) ++ p.drop (v - 1) := (List.take_append_drop (v - 1) p).symm
          have hdrop_nil : (p.drop (v - 1)).filter (fun n => decide (2 ≤ n)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro x hx
            simp only [decide_eq_true_eq, not_le]
            rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
            rw [List.getElem_drop]
            have hle : p[v - 1 + i]'(by rw [List.length_drop] at hi; omega) ≤ p[v - 1]'hv_idx := by
              by_cases hi0 : i = 0
              · subst hi0; simp
              · exact List.pairwise_iff_getElem.mp hp_part.1 (v - 1) (v - 1 + i)
                  hv_idx (by rw [List.length_drop] at hi; omega) (by omega)
            omega
          conv_lhs => rw [htake]
          rw [List.filter_append, hdrop_nil, List.append_nil]
          calc ((p.take (v - 1)).filter _).length ≤ (p.take (v - 1)).length := List.length_filter_le _ _
            _ ≤ v - 1 := List.length_take_le _ _
        omega
      have hcol_lt_w : col < w := by
        have hle := hle_w (p[v - 1]'hv_idx) (List.getElem_mem hv_idx)
        omega
      let P : Nat → Bool := fun j => decide (j ≠ col)
      let D := (List.range w).filter P
      have hDne : D ≠ [] := by
        intro hnil
        by_cases h0 : col = 0
        · have h1 : 1 ∈ D := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [P, h0]⟩
          rw [hnil] at h1; exact List.not_mem_nil h1
        · have h1 : 0 ∈ D := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [P]; omega⟩
          rw [hnil] at h1; exact List.not_mem_nil h1
      have hcol_mem : deleteColumns p D ∈ columnMoves p := mem_columnMoves_of_filter P hDne
      have hf : ∀ n, 1 ≤ n → n ≤ w →
          n - (D.filter (fun j => decide (j < n))).length = if col < n then 1 else 0 := by
        intro n hn1 hnw
        rw [filter_range_lt hnw P, card_filter_range]
        by_cases hcn : col < n
        · have hset : (Finset.range n).filter (fun j => P j = true) = (Finset.range n).erase col := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, P, decide_eq_true_eq]
            tauto
          rw [hset, Finset.card_erase_of_mem (Finset.mem_range.mpr hcn), Finset.card_range, if_pos hcn]
          omega
        · have hset : (Finset.range n).filter (fun j => P j = true) = Finset.range n := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range, P, decide_eq_true_eq]
            constructor
            · exact fun h => h.1
            · exact fun hj => ⟨hj, by omega⟩
          rw [hset, Finset.card_range, if_neg hcn]; omega
      have hfilt_len : (p.filter (fun n => decide (col < n))).length = v := by
        have htake : p = p.take v ++ p.drop v := (List.take_append_drop v p).symm
        conv_lhs => rw [htake]
        rw [List.filter_append]
        have hleft : (p.take v).filter (fun n => decide (col < n)) = p.take v := by
          apply List.filter_eq_self.mpr
          intro x hx
          simp only [decide_eq_true_eq]
          rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
          rw [List.getElem_take]
          have hi_lt : i < v := by rw [List.length_take] at hi; omega
          have hge : p[v - 1]'hv_idx ≤ p[i]'(by omega) := by
            by_cases hieq : i = v - 1
            · subst hieq; exact le_rfl
            · exact List.pairwise_iff_getElem.mp hp_part.1 i (v - 1) (by omega) hv_idx (by omega)
          omega
        have hright : (p.drop v).filter (fun n => decide (col < n)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x hx
          simp only [decide_eq_true_eq, not_lt]
          rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
          rw [List.getElem_drop]
          have hrel := List.pairwise_iff_getElem.mp hp.1 (v - 1) (v + i) hv_idx
            (by rw [List.length_drop] at hi; omega) (by omega)
          rcases hrel with hlt | ⟨heq1, _⟩
          · omega
          · omega
        rw [hleft, hright, List.append_nil, List.length_take]
        omega
      have hqeq : deleteColumns p D = List.replicate v 1 := by
        unfold deleteColumns
        have hmap : p.map (fun n => n - (D.filter (fun j => decide (j < n))).length) =
            p.map (fun n => if col < n then 1 else 0) := by
          apply List.map_congr_left
          intro n hn
          exact hf n (hp.2 n hn) (hle_w n hn)
        rw [hmap]
        have hgen : ∀ (l : List Nat),
            (l.map (fun n => if col < n then 1 else 0)).filter (· != 0) =
              List.replicate (l.filter (fun n => decide (col < n))).length 1 := by
          intro l
          induction l with
          | nil => simp
          | cons x xs ih =>
            by_cases hx : col < x
            · simp [hx, ih, List.replicate_succ]
            · simp [hx, ih]
        rw [hgen p, hfilt_len]
      refine ⟨deleteColumns p D, mem_moves_of_colMove hp_part hcol_mem, ?_, ?_⟩
      · rw [hqeq]; exact distinctGe2_replicate_one v
      · rw [hqeq]
        obtain ⟨v', hv'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
        rw [hv', List.replicate_succ]
        simp only [hook, List.length_replicate]
        omega
    -- Subcase 5b: r < v
    · have hrv : r < v := by omega
      set c := w + r - v
      have hc_ge2 : 2 ≤ c := by omega
      have hc_lt_w : c < w := by omega
      let P : Nat → Bool := fun j => decide (j = 0 ∨ (2 ≤ j ∧ j < c))
      let D := (List.range w).filter P
      have hDne : D ≠ [] := by
        intro hnil
        have h0 : 0 ∈ D := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [P]⟩
        rw [hnil] at h0
        exact List.not_mem_nil h0
      have hcol : deleteColumns p D ∈ columnMoves p := mem_columnMoves_of_filter P hDne
      have hf : ∀ n, 1 ≤ n → n ≤ w →
          n - (D.filter (fun j => decide (j < n))).length =
            if n < 2 then 0 else if c < n then n + 1 - c else 1 := by
        intro n hn1 hnw
        rw [filter_range_lt hnw P, card_filter_range]
        by_cases hn2 : n < 2
        · have hn_eq : n = 1 := by omega
          subst hn_eq
          have hset : (Finset.range 1).filter (fun j => P j = true) = {0} := by
            ext j; simp [P]; omega
          rw [hset]; simp
        · have hset : (Finset.range n).filter (fun j => P j = true) =
              insert 0 (Finset.Ico 2 (min n c)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico,
              P, decide_eq_true_eq, lt_min_iff]
            omega
          have h0not : (0 : Nat) ∉ Finset.Ico 2 (min n c) := by simp
          rw [hset, Finset.card_insert_of_notMem h0not, Nat.card_Ico, if_neg hn2]
          split_ifs <;> omega
      let f : Nat → Nat := fun n => if c < n then n + 1 - c else 1
      have hqeq : deleteColumns p D = (p.filter (fun n => decide (2 ≤ n))).map f := by
        unfold deleteColumns
        have hmap : p.map (fun n => n - (D.filter (fun j => decide (j < n))).length) =
            p.map (fun n => if n < 2 then 0 else f n) := by
          apply List.map_congr_left
          intro n hn
          exact hf n (hp.2 n hn) (hle_w n hn)
        rw [hmap]
        have hgen : ∀ (l : List Nat),
            (l.map (fun n => if n < 2 then 0 else f n)).filter (· != 0) =
              (l.filter (fun n => decide (2 ≤ n))).map f := by
          intro l
          induction l with
          | nil => simp
          | cons x xs ih =>
            by_cases hx : x < 2
            · have hx' : ¬ (2 ≤ x) := by omega
              simp only [List.map_cons, if_pos hx, List.filter_cons, bne_self_eq_false,
                Bool.false_eq_true, ↓reduceIte, decide_eq_false hx', ih]
            · have hx' : 2 ≤ x := by omega
              have hfx : f x ≠ 0 := by simp only [f]; split_ifs <;> omega
              simp only [List.map_cons, if_neg hx, List.filter_cons, bne_iff_ne, ne_eq,
                ↓reduceIte, decide_eq_true hx', ih]
              simp [hfx]
        exact hgen p
      have hp_filt_dge2 : DistinctGe2 (p.filter (fun n => decide (2 ≤ n))) :=
        ⟨hp.1.filter _, fun x hx => hp.2 x (List.mem_of_mem_filter hx)⟩
      refine ⟨deleteColumns p D, mem_moves_of_colMove hp_part hcol, ?_, ?_⟩
      · rw [hqeq]
        apply distinctGe2_map_of_f hp_filt_dge2 f
        · intro a b hab
          simp only [f]
          split_ifs with ha hb hb
          · left; omega
          · left; omega
          · omega
          · exact Or.inr ⟨rfl, rfl⟩
        · simp only [f]; split_ifs <;> omega
        · intro x _; simp only [f]; split_ifs <;> omega
      · rw [hqeq]
        have hfilt_cons : p.filter (fun n => decide (2 ≤ n)) =
            w :: tail.filter (fun n => decide (2 ≤ n)) := by
          simp [p, hw_ge2]
        rw [hfilt_cons]
        have hr_eq : r = (tail.filter (fun n => decide (2 ≤ n))).length + 1 := by
          simp [r, hfilt_cons]
        simp only [List.map_cons, hook, List.length_map, f, if_pos hc_lt_w]
        omega

private lemma grundy_eq_hook_of_distinctGe2 :
    ∀ n : Nat, ∀ p : Position, p.sum = n → DistinctGe2 p → grundy p = hook p := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hsum hp
    apply le_antisymm
    · exact grundy_le_hook n p hsum hp.isPart
    · rw [grundy_eq]
      apply le_mex_of_forall_lt
      intro v hv
      rcases exists_distinctGe2_follower hp hv with ⟨q, hq, hqd, hqh⟩
      have hqsum : q.sum < p.sum := by
        simp only [moves, List.mem_filter, decide_eq_true_eq] at hq
        exact hq.2
      have hgq : grundy q = v := by
        rw [ih q.sum (by omega) q rfl hqd, hqh]
      simp only [List.mem_toFinset, List.mem_map]
      exact ⟨q, hq, hgq⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro i s k hi hs hk
  dsimp only
  set partition := (List.range k).reverse.map (fun j => i + j * s)
  have hstrict : partition.Pairwise (· > ·) := by
    apply List.Pairwise.map _ (fun {a b} (hab : a > b) => by nlinarith)
    rw [List.pairwise_reverse]
    exact List.pairwise_lt_range
  have hdge2 : DistinctGe2 partition := by
    refine ⟨hstrict.imp (fun h => Or.inl h), ?_⟩
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
    omega
  rw [grundy_eq_hook_of_distinctGe2 partition.sum partition rfl hdge2]
  have hne : partition ≠ [] := by
    simp [partition, Nat.ne_of_gt hk]
  rw [hook_eq_headD hne]
  have hlen : partition.length = k := by simp [partition]
  have hhead : partition.headD 0 = i + (k - 1) * s := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    simp [partition, List.range_succ]
  rw [hhead, hlen]
