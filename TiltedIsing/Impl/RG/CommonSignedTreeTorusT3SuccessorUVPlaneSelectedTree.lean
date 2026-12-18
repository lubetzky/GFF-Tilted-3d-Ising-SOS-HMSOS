-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneRootedRows
public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveCoordinates
import Mathlib.Tactic

/-! # Rooted absolute summation of the original plane correction lines -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- The absolute child words are a partition of the actual occurrences.
No translation is applied to any of the input words. -/
private noncomputable def absoluteChildWordsEquiv
    {r N : ℕ} (a : GaussianOccurrenceFamily (Fin r) N) (X : Type*) :
    (Fin N → X) ≃ ((i : Fin r) → Fin (a.words i).length → X) where
  toFun z i j := z (a.wordSlotsEquiv ⟨i,j⟩)
  invFun x j := x (a.wordSlotsEquiv.symm j).1 (a.wordSlotsEquiv.symm j).2
  left_inv z := funext fun j => congrArg z (a.wordSlotsEquiv.apply_symm_apply j)
  right_inv x := by
    funext i j
    change x (a.wordSlotsEquiv.symm (a.wordSlotsEquiv ⟨i,j⟩)).1
      (a.wordSlotsEquiv.symm (a.wordSlotsEquiv ⟨i,j⟩)).2 = x i j
    rw [Equiv.symm_apply_apply]

private theorem pinnedSlotMass_le_of_siteMass
    {A L : Type*} (slot : A → L × (ℤ × ℤ)) (mass : A → ℝ≥0∞)
    (N : ℝ≥0∞) (hN : ∀ t, (∑' y : {y // (slot y).2 = t}, mass y.val) ≤ N)
    (p : L × (ℤ × ℤ)) :
    (∑' y : {y // slot y = p}, mass y.val) ≤ N :=
  let e (y : {y // slot y = p}) : {y // (slot y).2 = p.2} :=
    ⟨y.val, congrArg Prod.snd y.property⟩
  (ENNReal.tsum_comp_le_tsum_of_injective
    (f := e) (fun _ _ he => Subtype.ext (congrArg (fun t : {y : A // (slot y).2 = p.2} => t.val) he))
    (fun y => mass y.val)).trans (hN p.2)

private theorem exists_wordSlot_of_owner {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N) {j : Fin N} {i : Fin r}
    (he : a.owner j = i) : ∃ k : Fin (a.words i).length, (a.words i).get k = j := by
  subst i
  exact ⟨a.wordSlot j, a.get_wordSlot j⟩

/-- Sum the actual selected entries of a compatible plane correction
history with arbitrary nonnegative child masses. The root uses the
literal retained occurrence. Every other child is integrated at the
original selected incoming slot, in either black/white orientation.
Each local word is allowed its own mask on absolute positions. -/
theorem uvPlaneSelectedTree_pinnedMass_le_of_childMasses
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (pin : Fin n) (site : (ℤ × ℤ))
    (mass : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg × (ℤ × ℤ)) → ℝ≥0∞)
    (line : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℝ≥0∞)
    (C : ℝ≥0∞) (N : Fin (r+1) → ℝ≥0∞)
    (hLine : ∀ v, (∑' u, line v u) ≤ C ∧ (∑' u, line u v) ≤ C)
    (hChild : ∀ i j t, (∑' y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y j).2 = t}, mass i y.val) ≤ N i) :
    let pinSlot := Fin.natAdd (q+q) pin
    let b k := Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val k))
    let w k := Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val k))
    (∑' z : {z : Fin (q+q+n) → JetLeg × (ℤ × ℤ) // (z pinSlot).2 = site},
      (∏ i, mass i (z.val ∘ (a.words i).get)) *
        ∏ k : Fin h.1.val.toList.length, line (z.val (b k)) (z.val (w k))) ≤
      C^r * ∏ i, N i := by
  intro pinSlot b w
  let root := a.owner pinSlot
  let I := {i : Fin (r+1) // i ≠ root}
  let K := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.val.1)
    (fun e => e.val.2) h.1.val
  let hc := (wickSpanningTrees_isTree h.1.property).connected
  let parentOf := renormalizedAnchorParent K hc root
  let parent (i : Fin (r+1)) := if hi : i ≠ root then parentOf ⟨i, hi⟩ else root
  let edge := jetKernelOneStepParentLineIndex h.1.val h.1.property root
  let A (i : Fin (r+1)) := Fin (a.words i).length → JetLeg × (ℤ × ℤ)
  have hSlots (i : I) :
      ∃ u : Fin (a.words (parent i.val)).length, ∃ v : Fin (a.words i.val).length,
        ((a.words i.val).get v = b (edge i) ∧ (a.words (parent i.val)).get u = w (edge i)) ∨
        ((a.words (parent i.val)).get u = b (edge i) ∧ (a.words i.val).get v = w (edge i)) := by
    have hOwn := jetKernelOneStep_parent_slot_owners a h root i
    change (a.owner (b (edge i)) = i.val ∧ a.owner (w (edge i)) = parentOf i) ∨
      (a.owner (b (edge i)) = parentOf i ∧ a.owner (w (edge i)) = i.val) at hOwn
    have hparent : parent i.val = parentOf i := dite_eq_left i.property
    rw [← hparent] at hOwn
    rcases hOwn with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · obtain ⟨v, hv⟩ := exists_wordSlot_of_owner a hb
      obtain ⟨u, hu⟩ := exists_wordSlot_of_owner a hw
      exact ⟨u,v,Or.inl ⟨hv,hu⟩⟩
    · obtain ⟨u, hu⟩ := exists_wordSlot_of_owner a hb
      obtain ⟨v, hv⟩ := exists_wordSlot_of_owner a hw
      exact ⟨u,v,Or.inr ⟨hu,hv⟩⟩
  choose u v huv using hSlots
  let L (i : I) (y : A (parent i.val)) (x : A i.val) :=
    if (a.words i.val).get (v i) = b (edge i) then line (x (v i)) (y (u i))
    else line (y (u i)) (x (v i))
  let row (i : Fin (r+1)) (y : A (parent i)) (x : A i) :=
    mass i x * if hi : i ≠ root then L ⟨i,hi⟩ y x else 1
  have hRow (i : Fin (r+1)) (hi : i ≠ root) (y : A (parent i)) :
      (∑' x, row i y x) ≤ C * N i := by
    let j : I := ⟨i,hi⟩
    change (∑' x : A i, mass i x * (if hi : i ≠ root then L ⟨i,hi⟩ y x else 1)) ≤ _
    simp only [dite_eq_left hi]
    unfold L
    split
    · simpa only [mul_comm (mass i _)] using uvPlaneIncomingRow_sum_le_of_pinnedMass
        (fun x : A i => x (v j)) (fun t => line t (y (u j))) (mass i)
        (hLine (y (u j))).2 (pinnedSlotMass_le_of_siteMass _ _ _ (hChild i (v j)))
    · simpa only [mul_comm (mass i _)] using uvPlaneIncomingRow_sum_le_of_pinnedMass
        (fun x : A i => x (v j)) (line (y (u j))) (mass i)
        (hLine (y (u j))).1 (pinnedSlotMass_le_of_siteMass _ _ _ (hChild i (v j)))
  let pivot := a.wordSlot pinSlot
  let P (x : A root) := (x pivot).2 = site
  let E := absoluteChildWordsEquiv a (JetLeg × (ℤ × ℤ))
  have hPin (z : Fin (q+q+n) → JetLeg × (ℤ × ℤ)) : (z pinSlot).2 = site ↔ P (E z root) := by
    change (z pinSlot).2 = site ↔ (z ((a.words root).get pivot)).2 = site
    rw [a.get_wordSlot]
  let E' : {z : Fin (q+q+n) → JetLeg × (ℤ × ℤ) // (z pinSlot).2 = site} ≃
      {x : (i : Fin (r+1)) → A i // P (x root)} := Equiv.subtypeEquiv E hPin
  have hRank (i : Fin (r+1)) (hi : i ≠ root) : K.dist (parent i) root < K.dist i root := by
    rw [show parent i = parentOf ⟨i,hi⟩ from dite_eq_left hi]
    exact renormalizedAnchorParent_decreases K hc root ⟨i,hi⟩
  have hBound := uvPlaneRootedRows_sum_le_of_incidence A root parent
    (fun i => K.dist i root) hRank (fun _ _ => ((0, ⟨0, by simp⟩), 0)) P (mass root) row
    (fun i => C * N i) hRow
  have hEdge (z : Fin (q+q+n) → JetLeg × (ℤ × ℤ)) (i : I) :
      L i (E z (parent i.val)) (E z i.val) = line (z (b (edge i))) (z (w (edge i))) := by
    change (if (a.words i.val).get (v i) = b (edge i) then
      line (z ((a.words i.val).get (v i))) (z ((a.words (parent i.val)).get (u i)))
      else line (z ((a.words (parent i.val)).get (u i))) (z ((a.words i.val).get (v i)))) = _
    rcases huv i with ⟨hb,hw⟩ | ⟨hb,hw⟩
    · rw [ite_eq_left hb, hb, hw]
    · rw [ite_eq_right (fun he => by
        have hne : b (edge i) ≠ w (edge i) := by
          unfold b w
          intro he
          have hv := congrArg Fin.val he
          simp at hv
          omega
        exact hne (he.symm.trans hw)), hb, hw]
  have hterms (z : {z : Fin (q+q+n) → JetLeg × (ℤ × ℤ) // (z pinSlot).2 = site}) :
      (∏ i, mass i (z.val ∘ (a.words i).get)) *
        (∏ k, line (z.val (b k)) (z.val (w k))) =
      mass root (E z.val root) *
        ∏ i ∈ Finset.univ.erase root, row i (E z.val (parent i)) (E z.val i) := by
    let child (i : Fin (r+1)) := mass i (E z.val i)
    let selected (i : I) := line (z.val (b (edge i))) (z.val (w (edge i)))
    have hprod : (∏ i ∈ Finset.univ.erase root, row i (E z.val (parent i)) (E z.val i)) =
        (∏ i ∈ Finset.univ.erase root, child i) * ∏ i : I, selected i := by
      rw [Finset.prod_subtype (p := fun i => i ≠ root) (Finset.univ.erase root) (fun _ => by simp)
        (fun i => row i (E z.val (parent i)) (E z.val i)),
        Finset.prod_subtype (p := fun i => i ≠ root) (Finset.univ.erase root) (fun _ => by simp) child,
        ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      simp only [row, dite_eq_left i.property, hEdge, child, selected]
    change (∏ i, child i) * (∏ k, line (z.val (b k)) (z.val (w k))) = _
    rw [← Equiv.prod_comp edge, ← Finset.prod_erase_mul _ child (Finset.mem_univ root), hprod]
    change ((∏ i ∈ Finset.univ.erase root, child i) * child root) * (∏ i : I, selected i) =
      child root * ((∏ i ∈ Finset.univ.erase root, child i) * ∏ i : I, selected i)
    ac_rfl
  simp_rw [hterms]
  let f (x : {x : (i : Fin (r+1)) → A i // P (x root)}) :=
    mass root (x.val root) * ∏ i ∈ Finset.univ.erase root, row i (x.val (parent i)) (x.val i)
  change (∑' z, f (E' z)) ≤ _
  rw [E'.tsum_eq]
  refine hBound.trans ?_
  have hN := hChild root pivot site
  change (_ : ℝ≥0∞) * _ ≤ _
  refine (mul_le_mul' hN le_rfl).trans_eq ?_
  have hcard : (Finset.univ.erase root).card = r := by simp
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard,
    ← Finset.prod_erase_mul _ N (Finset.mem_univ root)]
  ac_rfl

end TiltedIsing.Impl.RG.Packet3
