-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBinaryRestriction

/-! # Expanded footprints under independent insertion

The three isolated changes in the expanded footprint of §3.3.6 [`sec:interface-perturbed-projected-history`]
are preserved on each input of the binary insertion.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryHistoryExpandedFaces X) (auxiliaryHistoryExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Z" => auxiliaryUnionHistory X Y h hS
local notation "EXY" => auxiliaryUnionBaseComponentEquiv X Y h hS

/-- An inserted left component retains its entire isolated expanded footprint. -/
theorem auxiliaryUnionExpandedFootprint_left (C : AuxiliaryHistoryBaseComponent X) :
    cylInterfaceExpandedFootprint (Z).history (EXY (.inl C)) =
      cylInterfaceExpandedFootprint X.history C := by
  let keep : AuxiliaryHistoryBaseComponent X → Prop := (· = C)
  have hselect : (fun D => D = EXY (.inl C)) = auxiliaryUnionSelectionLeft X Y h hS keep := by
    funext D
    apply propext
    exact ⟨fun he => ⟨C, he.symm, rfl⟩, fun ⟨A, he, hA⟩ => he.symm.trans (congrArg (fun B => EXY (.inl B)) hA)⟩
  have hOld :
      (cylInterfaceBaseFootprintComponents (Z).history.lower (Z).history.verticalDefects
        (EXY (.inl C))).1 =
      (cylInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects C).1 :=
    auxiliaryUnionBaseComponent_oldFootprint_left X Y h hS C
  have hIntermediate :
      cylInterfaceRestrictedIntermediate (Z).history.lower (Z).history.verticalDefects
          (auxiliaryUnionSelectionLeft X Y h hS keep) =
        cylInterfaceRestrictedIntermediate X.history.lower X.history.verticalDefects keep :=
    auxiliaryUnionRestrictedIntermediate_left X Y h hS keep
  have hOutput :
      cylInterfaceRestrictedOutput (Z).history.lower (Z).history.verticalDefects
          (auxiliaryUnionSelectionLeft X Y h hS keep) =
        cylInterfaceRestrictedOutput X.history.lower X.history.verticalDefects keep :=
    auxiliaryUnionRestrictedOutput_left X Y h hS keep
  unfold cylInterfaceExpandedFootprint
  dsimp only
  rw [hOld, hselect, hIntermediate, hOutput, auxiliaryUnionRestrictedInterface_left]

/-- The quotient expanded footprint of an inserted left component is unchanged. -/
theorem auxiliaryUnionExpandedFootprint_finset_left (C : AuxiliaryHistoryBaseComponent X) :
    auxiliaryHistoryExpandedFootprint Z (EXY (.inl C)) = auxiliaryHistoryExpandedFootprint X C := by
  apply Finset.coe_injective
  simp only [auxiliaryHistoryExpandedFootprint, Set.Finite.coe_toFinset,
    auxiliaryUnionExpandedFootprint_left]

/-- An inserted right component retains its entire isolated expanded footprint. -/
theorem auxiliaryUnionExpandedFootprint_right (C : AuxiliaryHistoryBaseComponent Y) :
    cylInterfaceExpandedFootprint (Z).history (EXY (.inr C)) =
      cylInterfaceExpandedFootprint Y.history C := by
  let keep : AuxiliaryHistoryBaseComponent Y → Prop := (· = C)
  have hselect : (fun D => D = EXY (.inr C)) = auxiliaryUnionSelectionRight X Y h hS keep := by
    funext D
    apply propext
    exact ⟨fun he => ⟨C, he.symm, rfl⟩, fun ⟨A, he, hA⟩ => he.symm.trans (congrArg (fun B => EXY (.inr B)) hA)⟩
  have hOld :
      (cylInterfaceBaseFootprintComponents (Z).history.lower (Z).history.verticalDefects
        (EXY (.inr C))).1 =
      (cylInterfaceBaseFootprintComponents Y.history.lower Y.history.verticalDefects C).1 :=
    auxiliaryUnionBaseComponent_oldFootprint_right X Y h hS C
  have hIntermediate :
      cylInterfaceRestrictedIntermediate (Z).history.lower (Z).history.verticalDefects
          (auxiliaryUnionSelectionRight X Y h hS keep) =
        cylInterfaceRestrictedIntermediate Y.history.lower Y.history.verticalDefects keep :=
    auxiliaryUnionRestrictedIntermediate_right X Y h hS keep
  have hOutput :
      cylInterfaceRestrictedOutput (Z).history.lower (Z).history.verticalDefects
          (auxiliaryUnionSelectionRight X Y h hS keep) =
        cylInterfaceRestrictedOutput Y.history.lower Y.history.verticalDefects keep :=
    auxiliaryUnionRestrictedOutput_right X Y h hS keep
  unfold cylInterfaceExpandedFootprint
  dsimp only
  rw [hOld, hselect, hIntermediate, hOutput, auxiliaryUnionRestrictedInterface_right]

/-- The quotient expanded footprint of an inserted right component is unchanged. -/
theorem auxiliaryUnionExpandedFootprint_finset_right (C : AuxiliaryHistoryBaseComponent Y) :
    auxiliaryHistoryExpandedFootprint Z (EXY (.inr C)) = auxiliaryHistoryExpandedFootprint Y C := by
  apply Finset.coe_injective
  simp only [auxiliaryHistoryExpandedFootprint, Set.Finite.coe_toFinset,
    auxiliaryUnionExpandedFootprint_right]

/-- The complete expanded window of a binary insertion is exactly the union
of its original expanded windows. -/
theorem auxiliaryUnionExpandedFaces :
    auxiliaryHistoryExpandedFaces Z = auxiliaryHistoryExpandedFaces X ∪ auxiliaryHistoryExpandedFaces Y := by
  ext q
  simp only [auxiliaryHistoryExpandedFaces, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨C, rfl⟩ := (EXY).surjective B
    rcases C with C | C
    · exact Or.inl ⟨C, auxiliaryUnionExpandedFootprint_finset_left X Y h hS C ▸ hB⟩
    · exact Or.inr ⟨C, auxiliaryUnionExpandedFootprint_finset_right X Y h hS C ▸ hB⟩
  · rintro (⟨C, hC⟩ | ⟨C, hC⟩)
    · exact ⟨EXY (.inl C), (auxiliaryUnionExpandedFootprint_finset_left X Y h hS C).symm ▸ hC⟩
    · exact ⟨EXY (.inr C), (auxiliaryUnionExpandedFootprint_finset_right X Y h hS C).symm ▸ hC⟩

end
end TiltedIsing.Impl.Interface
