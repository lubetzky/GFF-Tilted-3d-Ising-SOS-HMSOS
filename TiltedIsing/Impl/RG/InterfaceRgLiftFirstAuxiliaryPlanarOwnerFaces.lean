-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarDefectEquiv
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarMasks
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryThirdAssignedMask
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty

/-! # Owner footprint orbits on the embedded lift -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

/-- A planar face set represents the cylindrical face orbits entirely
inside the chosen lifted diagonal component. -/
def AuxiliaryLiftFirstPlanarFaceReadout {L : Type} [AddCommGroup L] (G : L →+ Cube)
    (W : Set HexVertex) (A B : Set OrientedReferenceFace) : Prop :=
  cylOrientedFace G '' A = cylOrientedFace G '' B ∧
    ∀ f ∈ A, ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W

private theorem planarOwnerFaceReadout_of_match {L : Type} [AddCommGroup L] (G : L →+ Cube)
    (i : Fin 3) {τ τ' : Cube → Bool} (W : Set HexVertex) (D : Set Square)
    (d : CylAxisDefect G i τ)
    (geometry : AuxiliaryLiftFirstPlanarDefectMatch G i W D d)
    (per : CylPeriodic G τ) (ends : HasFiberEnds i τ) (mono : AntitoneIn i τ)
    (mono' : AntitoneIn i τ') (trace : ∀ c, MeetsW W c → τ' c = τ c) :
    AuxiliaryLiftFirstPlanarFaceReadout G W (axisReferenceFootprint i τ' (nbhd2 D))
      (cylLiftFirstFaces G i τ d.support) := by
  obtain ⟨_, r, hr, he, faces⟩ := geometry
  have mask : axisReferenceFootprint i τ' (nbhd2 D) = cylLiftFirstComponentFaces G i τ d.support r := by
    rw [he]
    exact auxiliaryLiftFirst_planarCollarMask_eq_of_agreement i ends mono mono' _ trace faces
  rw [mask]
  exact ⟨(cylLiftFirstFaces_image_eq G i τ per d.connected hr).symm, faces⟩

-- Statement (§3.2 [`sec:sos`]; §3.3.3 [`sec:interface-components`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- The same actual defect bijections preserve all outer and inner raw
-- masks and the original-reference assignment of every vertical defect.
-- Each planar mask lies wholly on the chosen sheet.
theorem auxiliaryLiftFirst_planarHistory_ownerFaceReadouts_of_reference_agreement {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected) (hM : P.ContainedIn S.planeMatching)
    (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (φ : PlanarFootprintReference)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c) :
    let G := auxiliaryPeriodMap S
    let W := P.liftComponent root
    ∃ (H : InterfaceFinitePlanarHistory φ),
      (∀ c, MeetsW W c →
        φ.spin c = auxiliaryReference S c ∧
        H.lower.intermediate.val c = X.history.lower.intermediate c ∧
        H.lower.finalState.val c = X.history.lower.finalSurface c ∧
        H.interface.val c = X.history.interface c) ∧
      AuxiliaryLiftFirstPlanarHistorySupport X W H ∧
      ∃ (eT : ↥H.lower.outerDefects ≃ ↥X.history.lower.outerDefects)
        (eF : ↥H.lower.innerDefects ≃ ↥X.history.lower.innerDefects)
        (eI : ↥H.vertical ≃ ↥X.history.verticalDefects),
        (∀ a : ↥H.lower.outerDefects,
          AuxiliaryLiftFirstPlanarDefectMatch G 0 W
            (axisDefectSupport 0 a.val.val.val φ.spin) (eT a).val ∧
          AuxiliaryLiftFirstPlanarFaceReadout G W (H.lower.outerFootprint a)
            (cylLiftFirstHistoryOuterFootprint X.history.lower (eT a))) ∧
        (∀ a : ↥H.lower.innerDefects,
          AuxiliaryLiftFirstPlanarDefectMatch G 1 W
            (axisDefectSupport 1 a.val.val.val H.lower.intermediate.val) (eF a).val ∧
          AuxiliaryLiftFirstPlanarFaceReadout G W (H.lower.innerFootprint a)
            (cylLiftFirstHistoryInnerFootprint X.history.lower (eF a))) ∧
        ∀ a : ↥H.vertical,
          AuxiliaryLiftFirstPlanarDefectMatch G 2 W
            (axisDefectSupport 2 a.val.val.val H.lower.finalState.val) (eI a).val ∧
          AuxiliaryLiftFirstPlanarFaceReadout G W
            (axisReferenceFootprint 2 H.lower.finalState.val
              (nbhd2 (axisDefectSupport 2 a.val.val.val H.lower.finalState.val)))
            (cylLiftFirstThirdReferenceFootprint X.history (eI a)) ∧
          AuxiliaryLiftFirstPlanarFaceReadout G W (H.assignedFootprint (.inr a))
            (cylLiftFirstInterfaceBaseAssignedFootprint (h := X.history.lower)
              X.history.verticalDefects (.inr (eI a))) := by
  intro G W
  obtain ⟨H, trace, support, eT, eF, eI, outer, inner, third⟩ :=
    auxiliaryLiftFirst_planarHistory_defectEquivs_of_reference_agreement X h₃ P hP hM root htrivial hW φ hφ
  have monoφ (i : Fin 3) : AntitoneIn i φ.spin :=
    antitoneIn_of_isMonotoneSurface (isMonotoneSurface_of_monotone3 φ.monotone) i
  have monoRef (i : Fin 3) : AntitoneIn i (auxiliaryReference S) :=
    antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) i
  refine ⟨H, trace, support, eT, eF, eI, ?_, ?_, ?_⟩
  · intro a
    have hactive := fun he => (Finset.ne_empty_of_mem (eT a).property)
      ((auxiliaryHistory_inactiveDefects X).1 he)
    exact ⟨outer a, planarOwnerFaceReadout_of_match G 0 W _ _ (outer a)
      (auxiliaryReference_periodic S) (auxiliaryReference_hasFiberEnds S 0 hactive)
      (monoRef 0) (monoφ 0) (fun c hc => (trace c hc).1)⟩
  · intro a
    have hactive := fun he => (Finset.ne_empty_of_mem (eF a).property)
      ((auxiliaryHistory_inactiveDefects X).2 he)
    exact ⟨inner a, planarOwnerFaceReadout_of_match G 1 W _ _ (inner a)
      X.history.lower.intermediatePeriodic.1 (X.innerStep.2 hactive).2.1
      (antitoneIn1_of_hmsosSurface X.history.lower.intermediateHmsos)
      H.lower.spinConstraints.2.2.1 (fun c hc => (trace c hc).2.1)⟩
  · intro a
    refine ⟨third a, planarOwnerFaceReadout_of_match G 2 W _ _ (third a)
      X.history.lower.finalPeriodic.1 (hasFiberEndsTwo_iff.mpr X.history.lower.finalPeriodic.2)
      X.history.lower.finalSos H.lower.spinConstraints.2.2.2.2 (fun c hc => (trace c hc).2.2.1), ?_⟩
    obtain ⟨_, r, hr, he, faces⟩ := third a
    have hAssigned := auxiliaryLiftFirst_thirdAssignedMask_anchored X P root hW h₃ (eI a) r hr faces
    have hmask : H.assignedFootprint (.inr a) =
        cylLiftFirstComponentFaces G 2 (auxiliaryReference S) (eI a).val.support r := by
      change axisReferenceFootprint 2 φ.spin
        (nbhd2 (axisDefectSupport 2 a.val.val.val H.lower.finalState.val)) = _
      rw [he]
      exact auxiliaryLiftFirst_planarCollarMask_eq_of_agreement 2
        (hasFiberEndsTwo_iff.mpr (auxiliaryReference_hasVerticalEnds S h₃))
        (monoRef 2) (monoφ 2) _ (fun c hc => (trace c hc).1) hAssigned
    rw [hmask]
    exact ⟨(cylLiftFirstFaces_image_eq G 2 _ (auxiliaryReference_periodic S)
      (eI a).val.connected hr).symm, hAssigned⟩

end TiltedIsing.Impl.RG
