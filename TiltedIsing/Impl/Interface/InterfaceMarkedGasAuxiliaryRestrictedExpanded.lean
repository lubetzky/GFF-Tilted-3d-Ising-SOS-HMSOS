-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryNestedRestriction
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBinaryBlocks

/-! # Expanded footprints of restricted auxiliary histories -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (keep : AuxiliaryHistoryBaseComponent X → Prop)
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Y" => auxiliaryRestrictedHistory X keep hS
local notation "E" => auxiliaryRestrictedBaseComponentEquiv X keep hS

/-- An isolated retained base component has the same expanded footprint in the
original history and in the restricted history. -/
theorem auxiliaryRestrictedBaseComponent_expandedFootprint (C : AuxiliaryHistoryBaseComponent Y) :
    cylInterfaceExpandedFootprint (Y).history C =
      cylInterfaceExpandedFootprint X.history ((E) C).val := by
  let pick : AuxiliaryHistoryBaseComponent X → Prop := (· = ((E) C).val)
  have hY : (fun D => D = C) = auxiliaryRestrictedSelection X keep hS pick := by
    funext D
    apply propext
    exact (Subtype.val_injective.comp (E).injective).eq_iff.symm
  have hX : (auxiliaryIntersectSelection keep pick) = (fun D => D = ((E) C).val) := by
    funext D
    apply propext
    exact ⟨And.right, fun he => ⟨he.symm ▸ ((E) C).2, he⟩⟩
  have hOld :
      (cylInterfaceBaseFootprintComponents (Y).history.lower (Y).history.verticalDefects C).1 =
      (cylInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects ((E) C).val).1 :=
    auxiliaryRestrictedBaseComponent_oldFootprint X keep hS C
  have hI :
      cylInterfaceRestrictedIntermediate (Y).history.lower (Y).history.verticalDefects
          (auxiliaryRestrictedSelection X keep hS pick) =
        cylInterfaceRestrictedIntermediate X.history.lower X.history.verticalDefects (auxiliaryIntersectSelection keep pick) :=
    auxiliaryRestrictedIntermediate_nested X keep hS pick
  have hL :
      cylInterfaceRestrictedOutput (Y).history.lower (Y).history.verticalDefects
          (auxiliaryRestrictedSelection X keep hS pick) =
        cylInterfaceRestrictedOutput X.history.lower X.history.verticalDefects (auxiliaryIntersectSelection keep pick) :=
    auxiliaryRestrictedOutput_nested X keep hS pick
  unfold cylInterfaceExpandedFootprint
  dsimp only
  rw [hOld, hY, hI, hL, auxiliaryRestrictedInterface_nested, hX]

/-- The expanded footprint of a retained base component on the matching cylinder is unchanged. -/
theorem auxiliaryRestrictedExpandedFootprint (C : AuxiliaryHistoryBaseComponent Y) :
    auxiliaryHistoryExpandedFootprint Y C =
      auxiliaryHistoryExpandedFootprint X ((E) C).val := by
  apply Finset.coe_injective
  simp only [auxiliaryHistoryExpandedFootprint, Set.Finite.coe_toFinset,
    auxiliaryRestrictedBaseComponent_expandedFootprint]

/-- The expanded window of a restriction is the union of the original expanded footprints
of the selected base components. -/
theorem auxiliaryRestrictedExpandedFaces :
    auxiliaryHistoryExpandedFaces Y =
      (Finset.univ.filter keep).biUnion (auxiliaryHistoryExpandedFootprint X) := by
  ext q
  simp only [auxiliaryHistoryExpandedFaces, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_filter, auxiliaryRestrictedExpandedFootprint]
  exact ⟨fun ⟨C, hC⟩ => ⟨((E) C).val, ((E) C).2, hC⟩, fun ⟨C, hk, hC⟩ => by
    obtain ⟨D, hd⟩ := (E).surjective ⟨C, hk⟩
    exact ⟨D, (congrArg Subtype.val hd).symm ▸ hC⟩⟩

/-- The expanded overlap graph of a restricted history is induced from the original
expanded overlap graph on exactly the selected base-component indices. -/
def auxiliaryRestrictedExpandedGraphIso :
    overlapGraph (auxiliaryHistoryExpandedFootprint Y) ≃g
      (overlapGraph (auxiliaryHistoryExpandedFootprint X)).induce {C | keep C} where
  toEquiv := E
  map_rel_iff' := by
    intro a b
    change (((E) a).val ≠ ((E) b).val ∧
      ¬ Disjoint (auxiliaryHistoryExpandedFootprint X ((E) a).val)
        (auxiliaryHistoryExpandedFootprint X ((E) b).val)) ↔
      (a ≠ b ∧ ¬ Disjoint (auxiliaryHistoryExpandedFootprint Y a) (auxiliaryHistoryExpandedFootprint Y b))
    rw [← auxiliaryRestrictedExpandedFootprint X keep hS a,
      ← auxiliaryRestrictedExpandedFootprint X keep hS b]
    exact and_congr (not_congr (Subtype.val_injective.comp (E).injective).eq_iff) Iff.rfl

end
end TiltedIsing.Impl.Interface
