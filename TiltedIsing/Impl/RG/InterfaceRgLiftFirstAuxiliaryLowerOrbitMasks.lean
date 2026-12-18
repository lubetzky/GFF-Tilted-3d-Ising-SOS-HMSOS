-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRootedOwners

/-! # Quotient masks of the two assembled lower-stage families -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

/-- A common anchored set of physical faces reads out two corresponding
sets of cylinder face orbits. -/
def AuxiliaryLiftFirstRootedFaceCopy {L : Type} [AddCommGroup L]
    (G G' : L →+ Cube) (W : Set HexVertex) (t : Cube)
    (V : Set (CylOrientedFace G)) (V' : Set (CylOrientedFace G')) : Prop :=
  ∃ F : Set OrientedReferenceFace,
    (∀ f ∈ F, ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) ∧
    V = cylOrientedFace G '' F ∧
    V' = cylOrientedFace G' '' (orientedFaceShift t '' F)

private theorem ownerOrbitMask_of_rootedMask {L : Type} [AddCommGroup L]
    {G G' : L →+ Cube} (i : Fin 3) {ρ ρ' σ : Cube → Bool}
    {F : Finset (CylAxisDefect G i ρ)} {F' : Finset (CylAxisDefect G' i ρ')}
    (hρ : CylPeriodic G ρ) (hρ' : CylPeriodic G' ρ')
    {W : Set HexVertex} {t : Cube} {e : ↥F ≃ ↥F'}
    (hm : AuxiliaryLiftFirstOwnerMasks i σ W t e)
    (d : ↥F) (r : Square) (hr : r ∈ cylAxisSupportLift G i d.val.support)
    (hf : ∀ f ∈ cylLiftFirstComponentFaces G i ρ d.val.support r,
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W)
    (hc : ∀ c, axisPlanePoint i c ∈ cylLiftedSupportComponent G i d.val.support r →
      σ c ≠ ρ c → IsWCube W c) :
    AuxiliaryLiftFirstRootedFaceCopy G G' W t
      (cylOrientedFace G '' cylLiftFirstFaces G i ρ d.val.support)
      (cylOrientedFace G' '' cylLiftFirstFaces G' i ρ' (e d).val.support) := by
  obtain ⟨hK, hmask⟩ := hm d r hr hf hc 0
  rw [map_zero, add_zero] at hK hmask
  have hz : r + axisPlanePoint i t ∈ cylAxisSupportLift G' i (e d).val.support := by
    have hz' : r + axisPlanePoint i t ∈ cylLiftedSupportComponent G' i
        (e d).val.support (r + axisPlanePoint i t) := by
      rw [hK]
      change r + axisPlanePoint i t - axisPlanePoint i t ∈ cylLiftedSupportComponent G i d.val.support r
      rw [add_sub_cancel_right]
      exact ⟨hr, .refl⟩
    exact hz'.1
  refine ⟨_, hf, cylLiftFirstFaces_image_eq G i ρ hρ d.val.connected hr, ?_⟩
  rw [cylLiftFirstFaces_image_eq G' i ρ' hρ' (e d).val.connected hz, hmask]

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S

/-- All actual lower owners of one assembled copy have complete quotient
masks read from one prescribed lift of the pattern. The inner masks keep
physical faces of the intermediate graph, even where it folds. -/
theorem auxiliaryLiftFirst_historyCopy_lowerOrbitMasks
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
    let X₀ := X.history.lower
    ∃ Y : AuxiliaryInterfaceHistory S',
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X₀.intermediate Y.history.lower.intermediate ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X₀.finalSurface Y.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.interface Y.history.interface ∧
      (∃ e₀ : ↥X₀.outerDefects ≃ ↥Y.history.lower.outerDefects,
        ∀ d, AuxiliaryLiftFirstRootedFaceCopy G G' W (A - B)
          (cylOrientedFace G '' cylLiftFirstHistoryOuterFootprint X₀ d)
          (cylOrientedFace G' '' cylLiftFirstHistoryOuterFootprint Y.history.lower (e₀ d))) ∧
      (∃ e₁ : ↥X₀.innerDefects ≃ ↥Y.history.lower.innerDefects,
        ∀ d, AuxiliaryLiftFirstRootedFaceCopy G G' W (A - B)
          (cylOrientedFace G '' cylLiftFirstHistoryInnerFootprint X₀ d)
          (cylOrientedFace G' '' cylLiftFirstHistoryInnerFootprint Y.history.lower (e₁ d))) := by
  intro S' G' a b A B W X₀
  obtain ⟨Y, hH, hJ, hI, ⟨e₀, hm₀⟩, ⟨e₁, hm₁⟩⟩ :=
    auxiliaryLiftFirst_historyCopy_lowerOwnerMasks X P hP root hM hW N hN h₃M h₃N height
  have ha := auxiliaryLiftFirst_lowerOwners_haveRoot_on_lift X P hP root hW h₃M
  refine ⟨Y, hH, hJ, hI, ⟨e₀, ?_⟩, ⟨e₁, ?_⟩⟩
  · intro d
    obtain ⟨r, hr, hf, hc⟩ := ha.1 d
    exact ownerOrbitMask_of_rootedMask 0 (auxiliaryReference_periodic S) (auxiliaryReference_periodic S')
      hm₀ d r hr hf hc
  · intro d
    obtain ⟨r, hr, hf, hc⟩ := ha.2 d
    exact ownerOrbitMask_of_rootedMask 1 X₀.intermediatePeriodic.1 Y.history.lower.intermediatePeriodic.1
      hm₁ d r hr hf hc

end TiltedIsing.Impl.RG
