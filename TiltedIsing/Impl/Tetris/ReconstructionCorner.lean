-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.Decorated

/-!
# Reading corner orders

Auxiliary results for the proof of Theorem 2.7 [`thm:reconstruction`]. The order isomorphism
below matches blocks by their position, not by their contents: the same block can
occur repeatedly. The arrow gap lemmas recover metric information from this order.
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- Membership in a block is exactly occurrence at its doubled face-center height
(the proof of Theorem 2.7 [`thm:reconstruction`]). -/
theorem mem_decoratedBlockAt_iff (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (v : Square) (a : DecoratedLetter) (r : ℤ) :
    a ∈ decoratedBlockAt σ hσ v r ↔
      ∃ z, z ∈ decoratedLetterLevels σ v a ∧ decoratedRank a z = r := by
  classical
  simp [decoratedBlockAt, decoratedLetterRanks, Finset.mem_image]

/-- A corner rank is present exactly when some letter occurs there. -/
theorem mem_decoratedCornerRanks_iff (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (v : Square) (r : ℤ) :
    r ∈ decoratedCornerRanks σ hσ v ↔
      ∃ a z, z ∈ decoratedLetterLevels σ v a ∧ decoratedRank a z = r := by
  classical
  simp [decoratedCornerRanks, decoratedLetterRanks, Finset.mem_image]

/-- Equal corner orders have equally many distinct occupied face-center heights. -/
theorem cornerRanks_card_eq_of_order_eq (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v : Square)
    (h : decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v) :
    (decoratedCornerRanks σ hσ v).card = (decoratedCornerRanks τ hτ v).card := by
  have := congrArg List.length h
  simpa [decoratedCornerOrder] using this

/-- The increasing correspondence between occupied face-center heights supplied by equal
corner orders (the proof of Theorem 2.7 [`thm:reconstruction`]). It does not assert a common shift:
empty intervals between dot blocks can have different lengths. -/
noncomputable def cornerRankOrderIso (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v : Square)
    (h : decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v) :
    {r // r ∈ decoratedCornerRanks σ hσ v} ≃o
      {r // r ∈ decoratedCornerRanks τ hτ v} :=
  ((decoratedCornerRanks σ hσ v).orderIsoOfFin rfl).symm.trans
    ((decoratedCornerRanks τ hτ v).orderIsoOfFin
      (cornerRanks_card_eq_of_order_eq σ τ hσ hτ v h).symm)

/-- The rank correspondence preserves the entire tied block, including letter locations
and arrow directions. Repeated identical blocks are matched by index. -/
theorem cornerRankOrderIso_block (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v : Square)
    (h : decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (r : {r // r ∈ decoratedCornerRanks σ hσ v}) :
    decoratedBlockAt τ hτ v (cornerRankOrderIso σ τ hσ hτ v h r) =
      decoratedBlockAt σ hσ v r := by
  let S := decoratedCornerRanks σ hσ v
  let T := decoratedCornerRanks τ hτ v
  let i := (S.orderIsoOfFin rfl).symm r
  have hi : i.val < (decoratedCornerOrder σ hσ v).length := by
    simpa only [decoratedCornerOrder, List.length_map, Finset.length_sort] using i.isLt
  have hj : i.val < (decoratedCornerOrder τ hτ v).length := by rw [← h]; exact hi
  have he := congrArg (fun l : List (Finset DecoratedLetter) => l[i.val]?) h
  have he' : (decoratedCornerOrder σ hσ v)[i.val] =
      (decoratedCornerOrder τ hτ v)[i.val] := by
    simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.some.injEq] using he
  have hr : (S.sort (· ≤ ·))[i.val]'(by simpa only [Finset.length_sort] using i.isLt) = r.val := by
    change (S.orderIsoOfFin rfl i).val = r.val
    exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply r)
  simp only [decoratedCornerOrder, List.getElem_map] at he'
  have hS : i.val < (S.sort (· ≤ ·)).length := by
    simpa only [Finset.length_sort] using i.isLt
  have hT : i.val < (T.sort (· ≤ ·)).length := by
    rw [Finset.length_sort, ← cornerRanks_card_eq_of_order_eq σ τ hσ hτ v h]
    exact i.isLt
  change decoratedBlockAt σ hσ v ((S.sort (· ≤ ·))[i.val]'hS) =
    decoratedBlockAt τ hτ v ((T.sort (· ≤ ·))[i.val]'hT) at he' 
  rw [hr] at he'
  change decoratedBlockAt τ hτ v
    ((T.orderIsoOfFin (cornerRanks_card_eq_of_order_eq σ τ hσ hτ v h).symm i).val) = _
  exact he'.symm

/-- The same local letters occur at corresponding ranks. -/
theorem cornerRankOrderIso_letters (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v : Square)
    (h : decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (r : {r // r ∈ decoratedCornerRanks σ hσ v}) (a : DecoratedLetter) :
    (∃ z, z ∈ decoratedLetterLevels τ v a ∧
      decoratedRank a z = (cornerRankOrderIso σ τ hσ hτ v h r).val) ↔
    (∃ z, z ∈ decoratedLetterLevels σ v a ∧ decoratedRank a z = r.val) := by
  rw [← mem_decoratedBlockAt_iff τ hτ v a _,
    ← mem_decoratedBlockAt_iff σ hσ v a _, cornerRankOrderIso_block]

/-- Absence of a dot block at a height means all four columns are constant across that
height (the proof of Theorem 2.7 [`thm:reconstruction`]). -/
theorem corner_columns_stable_of_missing_rank (σ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (v : Square) (z : ℤ)
    (hz : 2 * (z + 1) ∉ decoratedCornerRanks σ hσ v) (i : Fin 4) :
    column σ (decoratedCornerSquare v i) z =
      column σ (decoratedCornerSquare v i) (z + 1) := by
  by_contra hn
  apply hz
  exact (mem_decoratedCornerRanks_iff σ hσ v _).2
    ⟨.dot i, z, hn, rfl⟩

private theorem corner_edge_endpoints (v : Square) (i : Fin 4) :
    (∃ j, (decoratedCornerEdge v i).1 = decoratedCornerSquare v j) ∧
    (∃ j, (decoratedCornerEdge v i).2 = decoratedCornerSquare v j) := by
  fin_cases i
  · exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  · exact ⟨⟨0, rfl⟩, ⟨2, rfl⟩⟩
  · exact ⟨⟨1, rfl⟩, ⟨3, rfl⟩⟩
  · exact ⟨⟨2, rfl⟩, ⟨3, rfl⟩⟩

/-- With no intervening dot block, an arrow persists to the next unit interval.
This supplies the metric content of the arrow runs in the proof of Theorem 2.7 [`thm:reconstruction`]. -/
theorem corner_arrow_step_of_missing_rank (σ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (v : Square) (z : ℤ)
    (hz : 2 * (z + 1) ∉ decoratedCornerRanks σ hσ v)
    (i : Fin 4) (d : Bool) :
    z ∈ decoratedLetterLevels σ v (.arrow i d) ↔
      z + 1 ∈ decoratedLetterLevels σ v (.arrow i d) := by
  obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := corner_edge_endpoints v i
  have h₁ := corner_columns_stable_of_missing_rank σ hσ v z hz j
  have h₂ := corner_columns_stable_of_missing_rank σ hσ v z hz k
  rw [← hj] at h₁
  rw [← hk] at h₂
  cases d <;> simp only [decoratedLetterLevels, Bool.false_eq_true,
    ↓reduceIte, arrowLevels, Set.mem_ofPred_eq] <;> rw [h₁, h₂]

/-- If consecutive occupied ranks include an arrow at the lower rank, their doubled
height gap is at most two. A longer gap would contain the next arrow of that edge. -/
theorem corner_rank_gap_le_two_of_lower_arrow (σ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (v : Square) (r s : ℤ) (_hrs : r < s)
    (hgap : ∀ q ∈ decoratedCornerRanks σ hσ v, r < q → q < s → False)
    (i : Fin 4) (d : Bool) (ha : .arrow i d ∈ decoratedBlockAt σ hσ v r) :
    s - r ≤ 2 := by
  obtain ⟨z, hz, hr⟩ := (mem_decoratedBlockAt_iff σ hσ v (.arrow i d) r).1 ha
  change 2 * z + 1 = r at hr
  by_contra hn
  have hmissing : 2 * (z + 1) ∉ decoratedCornerRanks σ hσ v := by
    intro hm
    exact hgap _ hm (by omega) (by omega)
  have hnext := (corner_arrow_step_of_missing_rank σ hσ v z hmissing i d).1 hz
  have hm : 2 * (z + 1) + 1 ∈ decoratedCornerRanks σ hσ v :=
    (mem_decoratedCornerRanks_iff σ hσ v _).2 ⟨.arrow i d, z + 1, hnext, rfl⟩
  exact hgap _ hm (by omega) (by omega)

/-- The symmetric gap bound when the upper block contains an arrow. -/
theorem corner_rank_gap_le_two_of_upper_arrow (σ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (v : Square) (r s : ℤ) (_hrs : r < s)
    (hgap : ∀ q ∈ decoratedCornerRanks σ hσ v, r < q → q < s → False)
    (i : Fin 4) (d : Bool) (ha : .arrow i d ∈ decoratedBlockAt σ hσ v s) :
    s - r ≤ 2 := by
  obtain ⟨z, hz, hs⟩ := (mem_decoratedBlockAt_iff σ hσ v (.arrow i d) s).1 ha
  change 2 * z + 1 = s at hs
  by_contra hn
  have hmissing : 2 * ((z - 1) + 1) ∉ decoratedCornerRanks σ hσ v := by
    intro hm
    exact hgap _ hm (by omega) (by omega)
  have hprev : z - 1 ∈ decoratedLetterLevels σ v (.arrow i d) :=
    (corner_arrow_step_of_missing_rank σ hσ v (z - 1) hmissing i d).2
      (by simpa using hz)
  have hm : 2 * (z - 1) + 1 ∈ decoratedCornerRanks σ hσ v :=
    (mem_decoratedCornerRanks_iff σ hσ v _).2 ⟨.arrow i d, z - 1, hprev, rfl⟩
  exact hgap _ hm (by omega) (by omega)

/-- Parity of a corner rank distinguishes horizontal from vertical faces. -/
theorem corner_rank_odd_iff_arrow (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (v : Square) (r : {r // r ∈ decoratedCornerRanks σ hσ v}) :
    r.val % 2 = 1 ↔ ∃ i d, .arrow i d ∈ decoratedBlockAt σ hσ v r.val := by
  constructor
  · intro hodd
    obtain ⟨a, z, hz, he⟩ := (mem_decoratedCornerRanks_iff σ hσ v r.val).1 r.property
    cases a with
    | dot i => simp only [decoratedRank] at he; omega
    | arrow i d => exact ⟨i, d, (mem_decoratedBlockAt_iff σ hσ v _ _).2 ⟨z, hz, he⟩⟩
  · rintro ⟨i, d, ha⟩
    obtain ⟨z, _, he⟩ := (mem_decoratedBlockAt_iff σ hσ v _ _).1 ha
    simp only [decoratedRank] at he
    omega

/-- Matching blocks preserves parity of the doubled face-center height. -/
theorem cornerRankOrderIso_mod_two (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v : Square)
    (h : decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (r : {r // r ∈ decoratedCornerRanks σ hσ v}) :
    (cornerRankOrderIso σ τ hσ hτ v h r).val % 2 = r.val % 2 := by
  have he : ((cornerRankOrderIso σ τ hσ hτ v h r).val % 2 = 1) ↔ r.val % 2 = 1 := by
    rw [corner_rank_odd_iff_arrow, corner_rank_odd_iff_arrow,
      cornerRankOrderIso_block]
  omega

/-- Consecutiveness in the list of occupied ranks is preserved by equal orders. -/
theorem cornerRankOrderIso_no_between (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v : Square)
    (h : decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (r s : {r // r ∈ decoratedCornerRanks σ hσ v})
    (hgap : ∀ q ∈ decoratedCornerRanks σ hσ v, r.val < q → q < s.val → False) :
    ∀ q ∈ decoratedCornerRanks τ hτ v,
      (cornerRankOrderIso σ τ hσ hτ v h r).val < q →
      q < (cornerRankOrderIso σ τ hσ hτ v h s).val → False := by
  let e := cornerRankOrderIso σ τ hσ hτ v h
  intro q hq hr hs
  let p := e.symm ⟨q, hq⟩
  have hp : e p = ⟨q, hq⟩ := e.apply_symm_apply _
  have h₁ : r < p := e.lt_iff_lt.mp (by rw [hp]; exact hr)
  have h₂ : p < s := e.lt_iff_lt.mp (by rw [hp]; exact hs)
  exact hgap p.val p.property h₁ h₂

/-- Consecutive blocks containing a vertical face have exactly determined separation:
one half unit for different families, and one unit for two arrow blocks. -/
theorem cornerRankOrderIso_consecutive_displacement (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v : Square)
    (h : decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (r s : {r // r ∈ decoratedCornerRanks σ hσ v}) (hrs : r < s)
    (hgap : ∀ q ∈ decoratedCornerRanks σ hσ v, r.val < q → q < s.val → False)
    (ha : r.val % 2 = 1 ∨ s.val % 2 = 1) :
    (cornerRankOrderIso σ τ hσ hτ v h s).val -
      (cornerRankOrderIso σ τ hσ hτ v h r).val = s.val - r.val := by
  let e := cornerRankOrderIso σ τ hσ hτ v h
  have hbound : s.val - r.val ≤ 2 := by
    rcases ha with ha | ha
    · obtain ⟨i, d, hd⟩ := (corner_rank_odd_iff_arrow σ hσ v r).1 ha
      exact corner_rank_gap_le_two_of_lower_arrow σ hσ v _ _ hrs hgap i d hd
    · obtain ⟨i, d, hd⟩ := (corner_rank_odd_iff_arrow σ hσ v s).1 ha
      exact corner_rank_gap_le_two_of_upper_arrow σ hσ v _ _ hrs hgap i d hd
  have htgap := cornerRankOrderIso_no_between σ τ hσ hτ v h r s hgap
  have htlt : e r < e s := e.strictMono hrs
  have htbound : (e s).val - (e r).val ≤ 2 := by
    rcases ha with ha | ha
    · obtain ⟨i, d, hd⟩ := (corner_rank_odd_iff_arrow σ hσ v r).1 ha
      rw [← cornerRankOrderIso_block σ τ hσ hτ v h r] at hd
      exact corner_rank_gap_le_two_of_lower_arrow τ hτ v _ _ htlt htgap i d hd
    · obtain ⟨i, d, hd⟩ := (corner_rank_odd_iff_arrow σ hσ v s).1 ha
      rw [← cornerRankOrderIso_block σ τ hσ hτ v h s] at hd
      exact corner_rank_gap_le_two_of_upper_arrow τ hτ v _ _ htlt htgap i d hd
  have hp := cornerRankOrderIso_mod_two σ τ hσ hτ v h r
  have hq := cornerRankOrderIso_mod_two σ τ hσ hτ v h s
  change r.val < s.val at hrs
  change (e r).val < (e s).val at htlt
  change (e r).val % 2 = r.val % 2 at hp
  change (e s).val % 2 = s.val % 2 at hq
  change (e s).val - (e r).val = _
  omega

/-- Finite linearly ordered sets have at most one increasing bijection. In particular,
matching occurrences by order is independent of which corner sees their column or edge. -/
theorem finset_int_orderIso_unique (S T : Finset ℤ) (e f : S ≃o T) : e = f := by
  classical
  have hc : T.card = S.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e.toEquiv.symm
  let a := S.orderIsoOfFin rfl
  let b := T.orderIsoOfFin hc
  have hk : ∀ i, (a.trans (e.trans b.symm)) i = (a.trans (f.trans b.symm)) i := by
    intro i
    apply Fin.ext
    rw [Fin.coe_orderIso_apply, Fin.coe_orderIso_apply]
  ext x
  have hx := hk (a.symm x)
  simp only [OrderIso.trans_apply, OrderIso.apply_symm_apply] at hx
  exact congrArg Subtype.val (b.symm.injective hx)

/-- Reversing the comparison reverses the rank correspondence. -/
theorem cornerRankOrderIso_reverse (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v : Square)
    (h : decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v) :
    cornerRankOrderIso τ σ hτ hσ v h.symm =
      (cornerRankOrderIso σ τ hσ hτ v h).symm :=
  finset_int_orderIso_unique _ _ _ _

/-- Two occupied ranks one half unit apart remain one half unit apart. -/
theorem cornerRankOrderIso_step_one (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v : Square)
    (h : decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (r s : {r // r ∈ decoratedCornerRanks σ hσ v}) (hs : s.val = r.val + 1) :
    (cornerRankOrderIso σ τ hσ hτ v h s).val =
      (cornerRankOrderIso σ τ hσ hτ v h r).val + 1 := by
  have hd := cornerRankOrderIso_consecutive_displacement σ τ hσ hτ v h r s
    (by change r.val < s.val; omega)
    (by intro q _ hr hq; omega) (by omega)
  omega

/-- Two arrow ranks one unit apart remain one unit apart, including when a dot block
lies between them (the proof of Theorem 2.7 [`thm:reconstruction`]). -/
theorem cornerRankOrderIso_step_two (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v : Square)
    (h : decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (r s : {r // r ∈ decoratedCornerRanks σ hσ v})
    (hs : s.val = r.val + 2) (hr : r.val % 2 = 1) :
    (cornerRankOrderIso σ τ hσ hτ v h s).val =
      (cornerRankOrderIso σ τ hσ hτ v h r).val + 2 := by
  by_cases hm : r.val + 1 ∈ decoratedCornerRanks σ hσ v
  · let q : {r // r ∈ decoratedCornerRanks σ hσ v} := ⟨r.val + 1, hm⟩
    have h₁ := cornerRankOrderIso_step_one σ τ hσ hτ v h r q rfl
    have h₂ := cornerRankOrderIso_step_one σ τ hσ hτ v h q s (by dsimp [q]; omega)
    omega
  · have hd := cornerRankOrderIso_consecutive_displacement σ τ hσ hτ v h r s
      (by change r.val < s.val; omega)
      (by
        intro q hq hr hq'
        have he : q = r.val + 1 := by omega
        exact hm (he ▸ hq)) (Or.inl hr)
    omega

/-- Local shared-edge incidences of faces seen at `v` (the proof of Theorem 2.7 [`thm:reconstruction`]). A face is specified by its local letter and doubled center height.
Dots in adjacent squares meet at a tied height; vertical faces on different edges
meet at a tied height; successive vertical faces on one edge meet across an integer
height; a dot and arrow meet when the dot square borders the arrow edge and their
centers are half a unit apart. -/
def CornerFaceAdjacent (v : Square) : DecoratedLetter → ℤ → DecoratedLetter → ℤ → Prop
  | .dot i, r, .dot j, s =>
      SqAdj (decoratedCornerSquare v i) (decoratedCornerSquare v j) ∧ r = s
  | .arrow i _, r, .arrow j _, s =>
      if i = j then r = s + 2 ∨ s = r + 2 else r = s
  | .dot i, r, .arrow j _, s =>
      (decoratedCornerSquare v i = (decoratedCornerEdge v j).1 ∨
        decoratedCornerSquare v i = (decoratedCornerEdge v j).2) ∧
      (r = s + 1 ∨ s = r + 1)
  | .arrow i _, r, .dot j, s =>
      (decoratedCornerSquare v j = (decoratedCornerEdge v i).1 ∨
        decoratedCornerSquare v j = (decoratedCornerEdge v i).2) ∧
      (r = s + 1 ∨ s = r + 1)

/-- The geometric local incidence condition depends only on the difference of center
heights once the letters (and hence the horizontal locations) are fixed. -/
theorem cornerFaceAdjacent_of_displacement (v : Square) (a b : DecoratedLetter)
    (r s r' s' : ℤ) (hd : s' - r' = s - r) :
    CornerFaceAdjacent v a r b s ↔ CornerFaceAdjacent v a r' b s' := by
  have hzero : (r = s) ↔ (r' = s') := by omega
  have hone : (r = s + 1 ∨ s = r + 1) ↔ (r' = s' + 1 ∨ s' = r' + 1) := by omega
  have htwo : (r = s + 2 ∨ s = r + 2) ↔ (r' = s' + 2 ∨ s' = r' + 2) := by omega
  cases a <;> cases b <;> simp only [CornerFaceAdjacent, hzero, hone, htwo]

/-- Equal corner orders preserve the displacement of every locally adjacent pair. -/
theorem cornerRankOrderIso_adjacent_displacement (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v : Square)
    (h : decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (r s : {r // r ∈ decoratedCornerRanks σ hσ v}) (a b : DecoratedLetter)
    (ha : a ∈ decoratedBlockAt σ hσ v r.val)
    (hb : b ∈ decoratedBlockAt σ hσ v s.val)
    (hadj : CornerFaceAdjacent v a r.val b s.val) :
    (cornerRankOrderIso σ τ hσ hτ v h s).val -
      (cornerRankOrderIso σ τ hσ hτ v h r).val = s.val - r.val := by
  let e := cornerRankOrderIso σ τ hσ hτ v h
  change (e s).val - (e r).val = s.val - r.val
  have heq (hr : r.val = s.val) : (e s).val - (e r).val = s.val - r.val := by
    have hh : r = s := Subtype.ext hr
    subst s
    omega
  have hone (hr : r.val = s.val + 1 ∨ s.val = r.val + 1) :
      (e s).val - (e r).val = s.val - r.val := by
    rcases hr with hr | hr
    · have hd := cornerRankOrderIso_step_one σ τ hσ hτ v h s r hr
      change (e r).val = (e s).val + 1 at hd
      omega
    · have hd := cornerRankOrderIso_step_one σ τ hσ hτ v h r s hr
      change (e s).val = (e r).val + 1 at hd
      omega
  cases a with
  | dot i =>
      cases b with
      | dot j => exact heq hadj.2
      | arrow j d => exact hone hadj.2
  | arrow i d =>
      cases b with
      | dot j => exact hone hadj.2
      | arrow j d' =>
          change (if i = j then r.val = s.val + 2 ∨ s.val = r.val + 2
            else r.val = s.val) at hadj
          split_ifs at hadj with hij
          · have hr := (corner_rank_odd_iff_arrow σ hσ v r).2 ⟨i, d, ha⟩
            have hs := (corner_rank_odd_iff_arrow σ hσ v s).2 ⟨j, d', hb⟩
            rcases hadj with hd | hd
            · have ht := cornerRankOrderIso_step_two σ τ hσ hτ v h s r hd hs
              change (e r).val = (e s).val + 2 at ht
              omega
            · have ht := cornerRankOrderIso_step_two σ τ hσ hτ v h r s hd hr
              change (e s).val = (e r).val + 2 at ht
              omega
          · exact heq hadj

/-- Equal corner decorations preserve local incidences in both directions. -/
theorem cornerRankOrderIso_adjacent_iff (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v : Square)
    (h : decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (r s : {r // r ∈ decoratedCornerRanks σ hσ v}) (a b : DecoratedLetter)
    (ha : a ∈ decoratedBlockAt σ hσ v r.val)
    (hb : b ∈ decoratedBlockAt σ hσ v s.val) :
    CornerFaceAdjacent v a r.val b s.val ↔
      CornerFaceAdjacent v a (cornerRankOrderIso σ τ hσ hτ v h r).val
        b (cornerRankOrderIso σ τ hσ hτ v h s).val := by
  constructor
  · intro hadj
    exact (cornerFaceAdjacent_of_displacement v a b _ _ _ _
      (cornerRankOrderIso_adjacent_displacement σ τ hσ hτ v h r s a b ha hb hadj)).1 hadj
  · intro hadj
    have ha' : a ∈ decoratedBlockAt τ hτ v (cornerRankOrderIso σ τ hσ hτ v h r).val := by
      rw [cornerRankOrderIso_block]; exact ha
    have hb' : b ∈ decoratedBlockAt τ hτ v (cornerRankOrderIso σ τ hσ hτ v h s).val := by
      rw [cornerRankOrderIso_block]; exact hb
    have hd := cornerRankOrderIso_adjacent_displacement τ σ hτ hσ v h.symm
      (cornerRankOrderIso σ τ hσ hτ v h r)
      (cornerRankOrderIso σ τ hσ hτ v h s) a b ha' hb' hadj
    rw [cornerRankOrderIso_reverse σ τ hσ hτ v h] at hd
    simp only [OrderIso.symm_apply_apply] at hd
    exact (cornerFaceAdjacent_of_displacement v a b _ _ _ _ hd).1 hadj

/-- The decoration at a corner determines all its incident faces, shared-edge
incidences, and relative vertical displacements of adjacent faces
(the proof of Theorem 2.7 [`thm:reconstruction`]). Faces are represented without loss by the
letters in the blocks at occupied center heights; the increasing bijection matches
these blocks, including their ties and repeated occurrences. Displacements are doubled. -/
theorem reconstruction_corner_incidences (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v : Square)
    (h : (toDecoratedDotArrow σ hσ).cornerOrder v =
      (toDecoratedDotArrow τ hτ).cornerOrder v) :
    ∃ e : {r // r ∈ decoratedCornerRanks σ hσ v} ≃o
        {r // r ∈ decoratedCornerRanks τ hτ v},
      (∀ r, decoratedBlockAt τ hτ v (e r).val = decoratedBlockAt σ hσ v r.val) ∧
      ∀ r s a b, a ∈ decoratedBlockAt σ hσ v r.val →
        b ∈ decoratedBlockAt σ hσ v s.val →
        (CornerFaceAdjacent v a r.val b s.val ↔
          CornerFaceAdjacent v a (e r).val b (e s).val) ∧
        (CornerFaceAdjacent v a r.val b s.val →
          (e s).val - (e r).val = s.val - r.val) := by
  refine ⟨cornerRankOrderIso σ τ hσ hτ v h,
    cornerRankOrderIso_block σ τ hσ hτ v h, ?_⟩
  intro r s a b ha hb
  exact ⟨cornerRankOrderIso_adjacent_iff σ τ hσ hτ v h r s a b ha hb,
    cornerRankOrderIso_adjacent_displacement σ τ hσ hτ v h r s a b ha hb⟩

end TiltedIsing.Impl.Tetris
