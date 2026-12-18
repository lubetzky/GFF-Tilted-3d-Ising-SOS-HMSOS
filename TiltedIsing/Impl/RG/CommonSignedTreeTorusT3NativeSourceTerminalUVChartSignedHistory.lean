-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageHistoryMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3DeletionRelabel
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitPlanarTransport

/-! # Original occurrence transport on the signed fast-history sum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped Classical

/-- Every fast history is transported on its three original occurrence
blocks. The matched forests agree, and the selected fast lists remain
in their original deletion order. -/
@[expose] def torusFirstStepBBFHistorySlotsTransported
    {V : Type*} [Fintype V] [LinearOrder V] {N M : ℕ}
    {a : GaussianOccurrenceFamily V N} {a' : GaussianOccurrenceFamily V M}
    {colour : Fin N → Bool} {colour' : Fin M → Bool}
    (e : Fin N ≃ Fin M)
    (move : TorusFirstStepBBFHistoryIndex a colour → TorusFirstStepBBFHistoryIndex a' colour') :
    Prop :=
    ∀ i : TorusFirstStepBBFHistoryIndex a colour,
        let r := firstTreeChoiceRole colour i.1.val
        let s := firstTreeChoiceRole colour' (move i).1.val
        ∃ B W : Fin (firstTreeRoleCount r .fastBlack) ≃ Fin (firstTreeRoleCount s .fastBlack),
        ∃ A : Fin (firstTreeRoleCount r .external) ≃ Fin (firstTreeRoleCount s .external),
          (∀ j, e (firstTreeRoleBlackSlot r i.1.property j) =
            firstTreeRoleBlackSlot s (move i).1.property (B j)) ∧
          (∀ j, e (firstTreeRoleWhiteSlot r i.1.property j) =
            firstTreeRoleWhiteSlot s (move i).1.property (W j)) ∧
          (∀ j, e (firstTreeRoleExternalSlot r i.1.property j) =
            firstTreeRoleExternalSlot s (move i).1.property (A j)) ∧
          (move i).2.1 = i.2.1 ∧
          contractionHistoryBlack (move i).2.2.val = (contractionHistoryBlack i.2.2.val).map B ∧
          contractionHistoryWhite (move i).2.2.val = (contractionHistoryWhite i.2.2.val).map W

private theorem compatibleDeletionRelabel_of_blockEquivs
    {V : Type*} [Fintype V] [LinearOrder V] {q q' : ℕ}
    (S : List (ForestPair V)) (b w : Fin q ≃ Fin q')
    (bl wl : Fin q → V) (vb vw : Fin q' → V)
    (hb : bl = vb ∘ b) (hw : wl = vw ∘ w) :
    ∃ E : ↥(compatibleContractionHistories S bl wl) ≃ ↥(compatibleContractionHistories S vb vw),
      ∀ h,
        contractionHistoryBlack (E h).val = (contractionHistoryBlack h.val).map b ∧
        contractionHistoryWhite (E h).val = (contractionHistoryWhite h.val).map w := by
  have hq : q' = q := by simpa only [Fintype.card_fin] using (Fintype.card_congr b).symm
  subst q'
  subst bl wl
  exact ⟨physicalT3CompatibleDeletionRelabel S b w vb vw,
    fun h => physicalT3DeletionRelabel_selected b w h.val⟩

private theorem signedHistoryEmbedding_of_slots
    {V : Type*} [Fintype V] [LinearOrder V] {N M : ℕ}
    (a : GaussianOccurrenceFamily V N) (a' : GaussianOccurrenceFamily V M)
    (colour : Fin N → Bool) (colour' : Fin M → Bool)
    (e : Fin N ≃ Fin M) (hc : ∀ j, colour' (e j) = colour j)
    (ho : ∀ j, a'.owner (e j) = a.owner j) :
    ∃ E : TorusFirstStepBBFHistoryIndex a colour ↪ TorusFirstStepBBFHistoryIndex a' colour',
      torusFirstStepBBFHistorySlotsTransported e E := by
  obtain ⟨choice, hChoice⟩ := physicalField_choiceEmbedding_of_slotEquiv colour colour' e hc
  choose B W A hSlots using hChoice
  let r (i : TorusFirstStepBBFChoice colour) := firstTreeChoiceRole colour i.val
  let s (i : TorusFirstStepBBFChoice colour) := firstTreeChoiceRole colour' (choice i).val
  let f i := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum (r i) i.property)
  let g i := firstTreeOccurrenceRelabel a' (firstTreeBalancedRoleEnum (s i) (choice i).property)
  have hB i : (f i).blackVertex = (g i).blackVertex ∘ B i := by
    funext j
    change a.owner (firstTreeRoleBlackSlot (r i) i.property j) =
      a'.owner (firstTreeRoleBlackSlot (s i) (choice i).property (B i j))
    rw [← (hSlots i).1 j, ho]
  have hW i : (f i).whiteVertex = (g i).whiteVertex ∘ W i := by
    funext j
    change a.owner (firstTreeRoleWhiteSlot (r i) i.property j) =
      a'.owner (firstTreeRoleWhiteSlot (s i) (choice i).property (W i j))
    rw [← (hSlots i).2.1 j, ho]
  let Tree := {S : Finset (ForestPair V) // S ∈ wickSpanningTrees}
  have transport (i : TorusFirstStepBBFChoice colour) (S : Tree) :
      ∃ E : {h // h ∈ compatibleContractionHistories S.val.toList (f i).blackVertex (f i).whiteVertex} ≃
          {h // h ∈ compatibleContractionHistories S.val.toList (g i).blackVertex (g i).whiteVertex},
        ∀ h,
          contractionHistoryBlack (E h).val = (contractionHistoryBlack h.val).map (B i) ∧
          contractionHistoryWhite (E h).val = (contractionHistoryWhite h.val).map (W i) := by
    exact compatibleDeletionRelabel_of_blockEquivs S.val.toList (B i) (W i)
      (f i).blackVertex (f i).whiteVertex (g i).blackVertex (g i).whiteVertex (hB i) (hW i)
  choose hist hh using transport
  let move (i : TorusFirstStepBBFHistoryIndex a colour) : TorusFirstStepBBFHistoryIndex a' colour' :=
    ⟨choice i.1, i.2.1, hist i.1 i.2.1 i.2.2⟩
  have hinj : Function.Injective move := by
    rintro ⟨i, S, h⟩ ⟨j, U, k⟩ he
    obtain rfl : i = j := choice.injective (congrArg Sigma.fst he)
    have he := eq_of_heq (Sigma.mk.inj he).2
    obtain rfl : S = U := congrArg Sigma.fst he
    obtain rfl : h = k := (hist i S).injective (eq_of_heq (Sigma.mk.inj he).2)
    rfl
  refine ⟨⟨move, hinj⟩, ?_⟩
  rintro ⟨i, S, h⟩
  exact ⟨B i, W i, A i, (hSlots i).1, (hSlots i).2.1, (hSlots i).2.2, rfl, hh i S h⟩

/-- The signed fast-history reindexing keeps the ordered BBF tree and
carries the two selected deletion lists and the emitted occurrences
through one bijection of the original slots. -/
theorem torusFirstStepBBFHistory_equiv_of_signedSlots
    {V : Type*} [Fintype V] [LinearOrder V] {N M : ℕ}
    (a : GaussianOccurrenceFamily V N) (a' : GaussianOccurrenceFamily V M)
    (colour : Fin N → Bool) (colour' : Fin M → Bool)
    (e : Fin N ≃ Fin M) (hc : ∀ j, colour' (e j) = colour j)
    (ho : ∀ j, a'.owner (e j) = a.owner j) :
    ∃ E : TorusFirstStepBBFHistoryIndex a colour ≃ TorusFirstStepBBFHistoryIndex a' colour',
      torusFirstStepBBFHistorySlotsTransported e E := by
  obtain ⟨f, hf⟩ := signedHistoryEmbedding_of_slots a a' colour colour' e hc ho
  have hc' j : colour (e.symm j) = colour' j := by simpa using (hc (e.symm j)).symm
  have ho' j : a.owner (e.symm j) = a'.owner j := by simpa using (ho (e.symm j)).symm
  obtain ⟨g, -⟩ := signedHistoryEmbedding_of_slots a' a colour' colour e.symm hc' ho'
  have hcard := le_antisymm (Fintype.card_le_of_injective f f.injective)
    (Fintype.card_le_of_injective g g.injective)
  let E := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨f.injective, hcard⟩)
  exact ⟨E, hf⟩

end TiltedIsing.Impl.RG.Packet3
