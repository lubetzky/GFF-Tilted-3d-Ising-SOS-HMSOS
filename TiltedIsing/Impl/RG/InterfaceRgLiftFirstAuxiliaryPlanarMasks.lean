-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarOwners
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryWallMask
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryThirdAssignedMask
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty

/-! # Exact sorting-face masks on the lift-first plane -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

/-- Aligned reference dots fix the entire oriented mask on the same collar. -/
theorem auxiliaryLiftFirst_planarCollarMask_eq_of_agreement {W : Set HexVertex} (i : Fin 3)
    {τ τ' : Cube → Bool} (ends : HasFiberEnds i τ) (mono : AntitoneIn i τ)
    (mono' : AntitoneIn i τ') (N : Set Square)
    (trace : ∀ c, MeetsW W c → τ' c = τ c)
    (hf : ∀ f ∈ axisReferenceFootprint i τ N, ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) :
    axisReferenceFootprint i τ' N = axisReferenceFootprint i τ N := by
  have hg := axisHeightGraph_of_antitone i τ mono ends
  have h := liftFirstShiftedMask_eq_of_anchoredColumnDots i τ τ' _ hg mono' 0 N
    (fun c hc => by simpa only [add_zero] using trace c hc) hf
  have hzero : axisPlanePoint i (0 : Cube) = 0 := map_zero (axisProjection i)
  have he : (orientedFaceShift 0 : OrientedReferenceFace → OrientedReferenceFace) = id := by
    funext f
    obtain ⟨⟨c, j⟩, o⟩ := f
    simp [orientedFaceShift]
  rw [he, Set.image_id, hzero] at h
  simpa only [sub_zero, Set.setOf_mem_eq] using h.symm

/-- The planar collar and its cylindrical owner use identical dots and wall
faces on the chosen lift. Equality is on the oriented physical faces. -/
def AuxiliaryLiftFirstPlanarMaskTrace {L : Type} [AddCommGroup L] (G : L →+ Cube)
    (i : Fin 3) {τ : Cube → Bool} (F : Finset (CylAxisDefect G i τ))
    (σ' τ' : Cube → Bool) : Prop :=
  ∀ r ∈ axisDefectSupport i σ' τ', ∃ d : ↥F,
    r ∈ cylAxisSupportLift G i d.val.support ∧
    liftFirstSupportComponent (axisDefectSupport i σ' τ') r =
      cylLiftedSupportComponent G i d.val.support r ∧
    axisReferenceFootprint i τ' (nbhd2 (liftFirstSupportComponent (axisDefectSupport i σ' τ') r)) =
      cylLiftFirstComponentFaces G i τ d.val.support r

private theorem planarMaskTrace_of_ownerTrace {L : Type} [AddCommGroup L] {G : L →+ Cube}
    {i : Fin 3} {τ σ' τ' : Cube → Bool} {F : Finset (CylAxisDefect G i τ)}
    {W : Set HexVertex} (owners : AuxiliaryLiftFirstPlanarOwnerTrace G i F W σ' τ')
    (ends : ∀ _ : ↥F, HasFiberEnds i τ) (mono : AntitoneIn i τ)
    (mono' : AntitoneIn i τ') (trace : ∀ c, MeetsW W c → τ' c = τ c) :
    AuxiliaryLiftFirstPlanarMaskTrace G i F σ' τ' := by
  intro r hr
  obtain ⟨d, hd, K, faces⟩ := owners r hr
  refine ⟨d, hd, K, ?_⟩
  rw [K]
  exact auxiliaryLiftFirst_planarCollarMask_eq_of_agreement i (ends d) mono mono' _ trace faces

-- Statement (§3.2 [`sec:sos`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- In the actual complete planar lift, source owners have the very same
-- physical sorting faces on that sheet. The third-stage assignment is
-- also identical on the original reference, separate from its SOS mask.
theorem auxiliaryLiftFirst_exists_planarHistory_maskTrace {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport) :
    ∃ (φ : PlanarFootprintReference) (H : InterfaceFinitePlanarHistory φ),
      (∀ c, MeetsW (P.liftComponent root) c →
        φ.spin c = auxiliaryReference S c ∧
        H.lower.intermediate.val c = X.history.lower.intermediate c ∧
        H.lower.finalState.val c = X.history.lower.finalSurface c ∧
        H.interface.val c = X.history.interface c) ∧
      AuxiliaryLiftFirstPlanarMaskTrace (auxiliaryPeriodMap S) 0 X.history.lower.outerDefects
        H.lower.intermediate.val φ.spin ∧
      AuxiliaryLiftFirstPlanarMaskTrace (auxiliaryPeriodMap S) 1 X.history.lower.innerDefects
        H.lower.finalState.val H.lower.intermediate.val ∧
      ∀ r ∈ axisDefectSupport 2 H.interface.val H.lower.finalState.val,
        ∃ d : ↥X.history.verticalDefects,
          r ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 2 d.val.support ∧
          let K := liftFirstSupportComponent (axisDefectSupport 2 H.interface.val H.lower.finalState.val) r
          K = cylLiftedSupportComponent (auxiliaryPeriodMap S) 2 d.val.support r ∧
          axisReferenceFootprint 2 H.lower.finalState.val (nbhd2 K) =
            cylLiftFirstComponentFaces (auxiliaryPeriodMap S) 2 X.history.lower.finalSurface d.val.support r ∧
          axisReferenceFootprint 2 φ.spin (nbhd2 K) =
            cylLiftFirstComponentFaces (auxiliaryPeriodMap S) 2 (auxiliaryReference S) d.val.support r := by
  obtain ⟨φ, hφ⟩ := auxiliaryLiftFirst_exists_planarReference_on_component S P root htrivial
  obtain ⟨H, trace, _, outer, inner, third, _, _, _⟩ :=
    auxiliaryLiftFirst_planarHistory_ownerTrace_of_reference_agreement X h₃ P hP root htrivial hW φ hφ
  have monoφ (i : Fin 3) : AntitoneIn i φ.spin :=
    antitoneIn_of_isMonotoneSurface (isMonotoneSurface_of_monotone3 φ.monotone) i
  have monoRef (i : Fin 3) : AntitoneIn i (auxiliaryReference S) :=
    antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) i
  refine ⟨φ, H, trace, ?_, ?_, ?_⟩
  · apply planarMaskTrace_of_ownerTrace outer _ (monoRef 0) (monoφ 0)
      (fun c hc => (trace c hc).1)
    intro d
    exact auxiliaryReference_hasFiberEnds S 0
      (fun he => (Finset.ne_empty_of_mem d.property) ((auxiliaryHistory_inactiveDefects X).1 he))
  · apply planarMaskTrace_of_ownerTrace inner _
      (antitoneIn1_of_hmsosSurface X.history.lower.intermediateHmsos)
      H.lower.spinConstraints.2.2.1 (fun c hc => (trace c hc).2.1)
    intro d
    exact (X.innerStep.2 (fun he =>
      (Finset.ne_empty_of_mem d.property) ((auxiliaryHistory_inactiveDefects X).2 he))).2.1
  · intro r hr
    obtain ⟨d, hd, he, faces⟩ := third r hr
    refine ⟨d, hd, he, ?_, ?_⟩
    · rw [he]
      exact auxiliaryLiftFirst_planarCollarMask_eq_of_agreement 2 (hasFiberEndsTwo_iff.mpr X.history.lower.finalPeriodic.2)
        X.history.lower.finalSos H.lower.spinConstraints.2.2.2.2 _
        (fun c hc => (trace c hc).2.2.1) faces
    · rw [he]
      exact auxiliaryLiftFirst_planarCollarMask_eq_of_agreement 2 (hasFiberEndsTwo_iff.mpr (auxiliaryReference_hasVerticalEnds S h₃))
        (monoRef 2) (monoφ 2) _ (fun c hc => (trace c hc).1)
        (auxiliaryLiftFirst_thirdAssignedMask_anchored X P root hW h₃ d r hd faces)

end TiltedIsing.Impl.RG
