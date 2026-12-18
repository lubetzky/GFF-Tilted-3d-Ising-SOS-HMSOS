-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorOldIncidences
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorCoverBudget
import TiltedIsing.Impl.Interface.InterfacePerturbedCylOldFootprints

/-! # Retained long rows in the actual auxiliary-gas incidence budget -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "P₀" => auxiliaryPeriodMap (U.sectorEquiv s)
local notation "Faces" => CylOrientedFace P₀
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)

/-- The old-footprint filter in the actual gas budget keeps the entire
original-owner slot. All original owners occur in the old footprint of
the isolated block (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryOldIncidence_filter_eq_ownerSlot
    (X : AuxiliaryInterfaceHistory S₀) (W : Finset Faces)
    (hW : (W : Set Faces) = (⋃ A : AuxiliaryHistoryBaseComponent X,
      cylOrientedFace P₀ '' (cylInterfaceBaseFootprintComponents
        X.history.lower X.history.verticalDefects A).1))
    (d : AuxiliaryOldOwner X) (i : AuxiliaryOldOwnerSlot X d) :
    ((W.filter fun q => q ∈ auxiliaryOldOwnerFaces X d ∧
      auxiliaryOldOwnerSlot X d q = i : Finset Faces) : Set Faces) =
      {q ∈ auxiliaryOldOwnerFaces X d | auxiliaryOldOwnerSlot X d q = i} := by
  have hcover := auxiliaryHistory_blockOldFaces_eq_ownerUnion X Finset.univ
  simp only [Finset.mem_univ, Set.iUnion_true] at hcover
  ext q
  rw [Finset.mem_coe, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨by
    rw [← Finset.mem_coe, hW, hcover]
    exact Set.mem_iUnion.mpr ⟨d, h.1⟩, h⟩⟩

/-- A retained slice in the actual block budget with at least two faces is
a full straight row. The row has the original slice length, and projection
gives its actual contact tile codes (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryOldIncidence_longFilter_eq_row
    (X : AuxiliaryInterfaceHistory S₀) (W : Finset Faces)
    (hW : (W : Set Faces) = (⋃ A : AuxiliaryHistoryBaseComponent X,
      cylOrientedFace P₀ '' (cylInterfaceBaseFootprintComponents
        X.history.lower X.history.verticalDefects A).1))
    (d : AuxiliaryOldOwner X) (i : AuxiliaryOldOwnerSlot X d) :
    let V := W.filter fun q => q ∈ auxiliaryOldOwnerFaces X d ∧
      auxiliaryOldOwnerSlot X d q = i
    2 ≤ V.card →
      ∃ (J : StraightRow) (f : Fin J.length ↪ ↥Ref),
        J.length = V.card ∧
        (auxiliaryWindowContactFaces U s V : Set _) = Set.range (fun k => (f k).val) ∧
        ∀ k, auxiliaryContactReferenceTile U s (f k) =
          projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂ (J.tile k.val) := by
  intro V hV
  have hslot := auxiliaryOldIncidence_filter_eq_ownerSlot U s X W hW d i
  change (V : Set Faces) = _ at hslot
  have hinj : Set.InjOn (auxiliaryOldIncidenceContact U s) (V : Set Faces) := by
    have hpositive (q : Faces) (hq : q ∈ (V : Set Faces)) : q.2 = true := by
      have hmem := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1
      rw [← Finset.mem_coe, hW] at hmem
      obtain ⟨A, r, hr, rfl⟩ := Set.mem_iUnion.mp hmem
      have href := cylInterfaceBaseFootprintComponents_subset X.history.lower
        X.history.verticalDefects A hr
      exact (orientedReferenceFace_positive_of_monotone _
        (auxiliaryReference_isMonotone S₀) r href).1
    intro q hq r hr h
    have he : q.1 = r.1 :=
      (auxiliaryBondOrbitEquiv S₀).injective ((U.auxiliaryPlaquetteEquiv s).symm.injective h)
    exact Prod.ext he ((hpositive q hq).trans (hpositive r hr).symm)
  have himage : (auxiliaryWindowContactFaces U s V : Set _) =
      auxiliaryOldIncidenceContact U s '' (V : Set Faces) :=
    Finset.coe_image
  have hcard : (auxiliaryWindowContactFaces U s V).card = V.card :=
    Finset.card_image_of_injOn hinj
  rcases auxiliaryHistory_oldIncidence_dot_or_row U s X d i with hd | ⟨J, f, hJ, hf⟩
  · rw [← hslot, ← himage] at hd
    have hl : (auxiliaryWindowContactFaces U s V).card ≤ 1 :=
      Finset.card_le_one_iff_subsingleton.mpr hd
    omega
  · rw [← hslot, ← himage] at hJ
    refine ⟨J, f, ?_, hJ, hf⟩
    have hF : Function.Injective (fun k => (f k).val) := Subtype.val_injective.comp f.injective
    have he := congrArg Set.ncard hJ
    rw [Set.ncard_coe_finset, hcard, Set.ncard_range_of_injective hF, Nat.card_eq_fintype_card, Fintype.card_fin] at he
    exact he.symm

end
end TiltedIsing.Impl.RG
