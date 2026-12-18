-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryThirdOrbitMasks
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryFaceOrbits
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryHistoryReadback
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage

/-! # Simultaneous orbit readout of the revised sorting owners -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

/-- The individual defects before lower carrying and base regrouping. -/
def AuxiliaryLiftFirstRawOwner {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S) :=
  CylHistoryDefect X.history.lower ⊕ ↥X.history.verticalDefects

/-- Before carrying, the inner mask is on the physical intermediate graph.
The outer mask and the third-stage base assignment are on the reference. -/
def auxiliaryLiftFirstRawOwnerFaces {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S) :
    AuxiliaryLiftFirstRawOwner X → Set (CylOrientedFace (auxiliaryPeriodMap S))
  | .inl (.inl d) => cylOrientedFace _ '' cylLiftFirstHistoryOuterFootprint X.history.lower d
  | .inl (.inr d) => cylOrientedFace _ '' cylLiftFirstHistoryInnerFootprint X.history.lower d
  | .inr d => cylOrientedFace _ '' cylLiftFirstInterfaceBaseAssignedFootprint X.history.lower
      X.history.verticalDefects (.inr d)

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S

/-- One actual copied history carries all three complete owner masks, and
preserves their physical-face overlaps before carrying the inner masks.
This uses one common lift for all owners (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_historyCopy_rawOwnerOverlap
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (root : P.liftSupport) (hM : P.ContainedIn S.planeMatching)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (N : HoneycombTorusMatching L)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (h₃M : AuxiliarySectorVerticalActive S)
    (h₃N : AuxiliarySectorVerticalActive
      (interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (height : ℤ) :
    let S' := interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N
    let G' := auxiliaryPeriodMap S'
    let a := height - matchingHeight S.planeMatching root.val.1
    let b := height - matchingHeight S'.planeMatching root.val.1
    let A : Cube := (a, a, a)
    let B : Cube := (b, b, b)
    let W := P.liftComponent root
    ∃ Y : AuxiliaryInterfaceHistory S',
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.lower.intermediate Y.history.lower.intermediate ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.lower.finalSurface Y.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.interface Y.history.interface ∧
      ∃ e : AuxiliaryLiftFirstRawOwner X ≃ AuxiliaryLiftFirstRawOwner Y,
        (∀ d, AuxiliaryLiftFirstRootedFaceCopy G G' W (A - B)
          (auxiliaryLiftFirstRawOwnerFaces X d) (auxiliaryLiftFirstRawOwnerFaces Y (e d))) ∧
        (∀ d d', (auxiliaryLiftFirstRawOwnerFaces X d ∩ auxiliaryLiftFirstRawOwnerFaces X d').Nonempty ↔
          (auxiliaryLiftFirstRawOwnerFaces Y (e d) ∩ auxiliaryLiftFirstRawOwnerFaces Y (e d')).Nonempty) := by
  intro S' G' a b A B W
  obtain ⟨Y, hH, hJ, hI, ⟨e₀, hm₀⟩, ⟨e₁, hm₁⟩⟩ :=
    auxiliaryLiftFirst_historyCopy_lowerOrbitMasks X P hP root hM hW N hN h₃M h₃N height
  obtain ⟨Z, hIZ, e₂, hm₂⟩ :=
    auxiliaryLiftFirst_historyCopy_thirdAssignedOrbitMasks X P hP root hM hW N hN h₃M h₃N height
  have hYZ : Y = Z := auxiliaryHistory_interface_injective S'
    (auxiliaryStageCopy_eq_of_support S'.planeMatching W A B (auxiliaryReference S)
      X.history.interface Y.history.interface Z.history.interface hI hIZ)
  subst Z
  let e : AuxiliaryLiftFirstRawOwner X ≃ AuxiliaryLiftFirstRawOwner Y :=
    Equiv.sumCongr (Equiv.sumCongr e₀ e₁) e₂
  have masks (d : AuxiliaryLiftFirstRawOwner X) : AuxiliaryLiftFirstRootedFaceCopy G G' W (A - B)
      (auxiliaryLiftFirstRawOwnerFaces X d) (auxiliaryLiftFirstRawOwnerFaces Y (e d)) := by
    rcases d with (d | d) | d
    · exact hm₀ d
    · exact hm₁ d
    · exact hm₂ d
  exact ⟨Y, hH, hJ, hI, e, masks, fun d d' =>
    liftFirst_rootedFaceCopy_inter_nonempty_iff P hP root S.planeMatching S'.planeMatching
      hM hN (A - B) (masks d) (masks d')⟩

end TiltedIsing.Impl.RG
