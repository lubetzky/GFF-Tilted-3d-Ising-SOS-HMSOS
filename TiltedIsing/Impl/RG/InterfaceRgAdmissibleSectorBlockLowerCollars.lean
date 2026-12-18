-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockEnds
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPatternFaces

/-! # Reference faces of the lower sorting collars -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- An assigned lower reference face projects into the actual block footprint. -/
theorem auxiliaryNormalizedBlock_lowerAssignedFace_in_window
    (B : AuxiliaryNormalizedBlock S₀) (d : CylHistoryDefect B.val.history.lower)
    (f : OrientedReferenceFace)
    (hf : f ∈ cylHistoryAssignedFootprint B.val.history.lower d)
    (hr : f ∈ orientedReferenceFaces (auxiliaryReference S₀))
    {v : HexVertex} (hv : v ∈ projectedPlaquetteTriangles f.1) :
    quotientHex Λ v ∈ auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) := by
  let X := B.val
  let H := X.history
  let a := cylInterfaceLowerBaseObject H.lower H.verticalDefects d
  let C := (cylInterfaceBaseOverlapGraph H.lower H.verticalDefects).connectedComponentMk a
  have ha : a ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff C a).mpr rfl
  have hd : d ∈ ((cylHistoryOverlapGraph H.lower).connectedComponentMk d).supp :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ d).mpr rfl
  have hC : f ∈ (cylInterfaceBaseFootprintComponents H.lower H.verticalDefects C).1 :=
    Set.mem_iUnion₂.mpr ⟨a, ha, Set.mem_iUnion₂.mpr ⟨d, hd, hf⟩⟩
  have hExpanded : cylOrientedFace (auxiliaryPeriodMap S₀) f ∈ auxiliaryHistoryExpandedFaces X :=
    Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ _, auxiliaryHistoryExpandedFootprint_contains_old
      X C ⟨f, hC, rfl⟩⟩
  let e := U.auxiliaryPlaquetteEquiv s
  let p := e.symm (interfaceCylinderPlaquetteProjection S₀ f.1)
  have hp : p ∈ auxiliaryNormalizedBlockFootprint U s B := Finset.mem_image_of_mem _ hExpanded
  let r : ↥(interfacePerturbedContactFaces U s (auxiliaryReference S₀)) :=
    ⟨p, auxiliaryHistoryExpandedFaces_contact_subset U s X hp⟩
  apply (mem_auxiliaryContactWindowTriangleSupport_iff U s _ _).mpr
  refine ⟨r, hp, ?_⟩
  obtain ⟨_, hplaquette⟩ := orientedReferenceFace_positive_of_monotone _
    (auxiliaryReference_isMonotone S₀) f hr
  rw [auxiliaryContactReferenceTile_eq_projectPeriodicTile U s _ _ hplaquette r
    (e.apply_symm_apply _), periodicTileEdge_project _ _ _ _ (plaquetteEdge_adj _ _)]
  simpa [projectedPlaquetteTriangles, Sym2.mem_iff] using
    (Set.mem_image_of_mem (quotientHex Λ) (show v ∈ (projectedPlaquetteTriangles f.1 : Set _) from hv))

/-- The original auxiliary pattern contains every projected face in the
two-square collar of an actual outer change (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_outerCollarFace_in_window
    (B : AuxiliaryNormalizedBlock S₀) (c : Cube)
    (hc : B.val.history.lower.intermediate c ≠ auxiliaryReference S₀ c)
    (f : OrientedReferenceFace)
    (hf : f ∈ axisReferenceFootprint 0 (auxiliaryReference S₀) (nbhd2 {axisPlanePoint 0 c}))
    {v : HexVertex} (hv : v ∈ projectedPlaquetteTriangles f.1) :
    quotientHex Λ v ∈ auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) := by
  let H := B.val.history.lower
  have existsOwner : ∃ d ∈ H.outerDefects,
      axisPlanePoint 0 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S₀) 0 d.support := by
    by_contra! hn
    apply hc
    rw [H.intermediateIsPatch]
    exact combineCylAxisDefectFamily_eq_off_support H.outerDefects H.outerSeparated c
      (fun d hd h => hn d hd h)
  obtain ⟨d, hd, hcd⟩ := existsOwner
  have hs : {axisPlanePoint 0 c} ⊆ cylAxisSupportLift (auxiliaryPeriodMap S₀) 0 d.support := by
    rintro _ rfl
    exact hcd
  exact auxiliaryNormalizedBlock_lowerAssignedFace_in_window U s B (.inl ⟨d, hd⟩) f
    ⟨hf.1, nbhd2_mono_of_subset hs hf.2.1, nbhd2_mono_of_subset hs hf.2.2⟩ hf.1 hv

/-- The whole inner owner collar projects into the actual block window.
A new intermediate face has a changed outer endpoint (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_innerOwnerFace_in_window
    (B : AuxiliaryNormalizedBlock S₀) (d : CylHistoryInnerDefect B.val.history.lower)
    (f : OrientedReferenceFace)
    (hf : f ∈ cylHistoryInnerFootprint B.val.history.lower d)
    {v : HexVertex} (hv : v ∈ projectedPlaquetteTriangles f.1) :
    quotientHex Λ v ∈ auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) := by
  let H := B.val.history.lower
  by_cases hr : f ∈ orientedReferenceFaces (auxiliaryReference S₀)
  · exact auxiliaryNormalizedBlock_lowerAssignedFace_in_window U s B (.inr d) f
      (Set.mem_iUnion₂.mpr ⟨f, hf, Or.inl ⟨rfl, hf.1, hr⟩⟩) hr hv
  · have hchange : H.intermediate f.1.1 ≠ auxiliaryReference S₀ f.1.1 ∨
        H.intermediate (f.1.1 + TiltedIsing.unitVec f.1.2) ≠
          auxiliaryReference S₀ (f.1.1 + TiltedIsing.unitVec f.1.2) := by
      by_contra! he
      exact hr ((orientedReferenceFaces_mem_congr H.intermediate (auxiliaryReference S₀)
        f he.1 he.2).mp hf.1)
    rcases hchange with hl | hr
    · exact auxiliaryNormalizedBlock_stageChange_in_window U s B H.intermediate
        (Or.inl rfl) f.1.1 hl (Finset.mem_biUnion.mpr
          ⟨(f.1.2, true), Finset.mem_univ _, by simpa [cubeBoundaryBond] using hv⟩)
    · exact auxiliaryNormalizedBlock_stageChange_in_window U s B H.intermediate
        (Or.inl rfl) (f.1.1 + TiltedIsing.unitVec f.1.2) hr (Finset.mem_biUnion.mpr
          ⟨(f.1.2, false), Finset.mem_univ _, by simpa [cubeBoundaryBond] using hv⟩)

/-- The original auxiliary pattern contains every projected face in the
two-square collar of an actual inner change (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_innerCollarFace_in_window
    (B : AuxiliaryNormalizedBlock S₀) (c : Cube)
    (hc : B.val.history.lower.finalSurface c ≠ B.val.history.lower.intermediate c)
    (f : OrientedReferenceFace)
    (hf : f ∈ axisReferenceFootprint 1 B.val.history.lower.intermediate (nbhd2 {axisPlanePoint 1 c}))
    {v : HexVertex} (hv : v ∈ projectedPlaquetteTriangles f.1) :
    quotientHex Λ v ∈ auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) := by
  let H := B.val.history.lower
  have existsOwner : ∃ d ∈ H.innerDefects,
      axisPlanePoint 1 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S₀) 1 d.support := by
    by_contra! hn
    apply hc
    rw [H.finalIsPatch]
    exact combineCylAxisDefectFamily_eq_off_support H.innerDefects H.innerSeparated c
      (fun d hd h => hn d hd h)
  obtain ⟨d, hd, hcd⟩ := existsOwner
  have hs : {axisPlanePoint 1 c} ⊆ cylAxisSupportLift (auxiliaryPeriodMap S₀) 1 d.support := by
    rintro _ rfl
    exact hcd
  exact auxiliaryNormalizedBlock_innerOwnerFace_in_window U s B ⟨d, hd⟩ f
    ⟨hf.1, nbhd2_mono_of_subset hs hf.2.1, nbhd2_mono_of_subset hs hf.2.2⟩ hv

end
end TiltedIsing.Impl.RG
