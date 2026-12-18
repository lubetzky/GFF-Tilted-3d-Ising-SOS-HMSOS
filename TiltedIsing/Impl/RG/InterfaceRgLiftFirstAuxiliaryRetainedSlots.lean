-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLowerSlotTrace
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRetainedOwnerMasks
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryHistoryReadback
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage

/-! # Full quotient slot readouts of all copied retained owners -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

/-- Subsets of actual reference faces on the selected lift read both complete
retained orbit masks and identify all their occupied projected slot slices. -/
def AuxiliaryLiftFirstRetainedSlotCopy {L : Type} [AddCommGroup L] (G G' : L →+ Cube)
    (i : Fin 3) (V : Set (CylOrientedFace G)) (V' : Set (CylOrientedFace G')) : Prop :=
  ∃ F F' : Set OrientedReferenceFace,
    V = cylOrientedFace G '' F ∧ V' = cylOrientedFace G' '' F' ∧
      AuxiliaryLiftFirstSlotSlices G G' i F F'

private theorem retainedMask_eq_of_component {L : Type} [AddCommGroup L]
    (G : L →+ Cube) (i : Fin 3) {ρ σ : Cube → Bool}
    (hp : CylPeriodic G ρ) (hs : CylPeriodic G σ)
    {D : Set (CylAxisSquareTorus G i)} (hD : CylAxisQuotientSqStarConnected G i D)
    {r : Square} (hr : r ∈ cylAxisSupportLift G i D) :
    (cylOrientedFace G '' cylLiftFirstFaces G i ρ D) ∩ (cylOrientedFace G '' orientedReferenceFaces σ) =
      cylOrientedFace G '' (cylLiftFirstComponentFaces G i ρ D r ∩ orientedReferenceFaces σ) := by
  rw [cylLiftFirstFaces_image_eq G i ρ hp hD hr, liftFirst_cylFace_image_inter_reference hs]

private theorem retainedMask_eq_of_matching_component {L : Type} [AddCommGroup L]
    (G : L →+ Cube) (i : Fin 3) {ρ : Cube → Bool}
    (hp : CylPeriodic G ρ)
    {D : Set (CylAxisSquareTorus G i)} (hD : CylAxisQuotientSqStarConnected G i D)
    {r : Square} (hr : r ∈ cylAxisSupportLift G i D) :
    (cylOrientedFace G '' cylLiftFirstFaces G i ρ D) ∩ (cylOrientedFace G '' orientedReferenceFaces ρ) =
      cylOrientedFace G '' cylLiftFirstComponentFaces G i ρ D r := by
  rw [retainedMask_eq_of_component G i hp hp hD hr,
    Set.inter_eq_left.mpr (fun _ h => h.1)]

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S

/-- The actual copied history preserves all retained slots, with the same
plane lozenges over each pair of slots after its quotient readout. -/
theorem auxiliaryLiftFirst_historyCopy_retainedSlots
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
        X.history.interface Y.history.interface ∧
      ∃ (e₀ : CylHistoryOuterDefect X.history.lower ≃ CylHistoryOuterDefect Y.history.lower)
        (e₁ : CylHistoryInnerDefect X.history.lower ≃ CylHistoryInnerDefect Y.history.lower)
        (e₂ : ↥X.history.verticalDefects ≃ ↥Y.history.verticalDefects),
        (∀ d, AuxiliaryLiftFirstRetainedSlotCopy G G' 0
          (auxiliaryLiftFirstRetainedOwnerFaces X (.inl (.inl d)))
          (auxiliaryLiftFirstRetainedOwnerFaces Y (.inl (.inl (e₀ d))))) ∧
        (∀ d, AuxiliaryLiftFirstRetainedSlotCopy G G' 1
          (auxiliaryLiftFirstRetainedOwnerFaces X (.inl (.inr d)))
          (auxiliaryLiftFirstRetainedOwnerFaces Y (.inl (.inr (e₁ d))))) ∧
        (∀ d, AuxiliaryLiftFirstRetainedSlotCopy G G' 2
          (auxiliaryLiftFirstRetainedOwnerFaces X (.inr d))
          (auxiliaryLiftFirstRetainedOwnerFaces Y (.inr (e₂ d)))) := by
  intro S' G' a b A B W
  obtain ⟨Y, hI, e₀, h₀⟩ :=
    auxiliaryLiftFirst_historyCopy_outerSlots_with_trace X P hP root hM hW N hN h₃M h₃N height
  obtain ⟨Y₁, hI₁, e₁, h₁⟩ :=
    auxiliaryLiftFirst_historyCopy_innerSlots_with_trace X P hP root hM hW N hN h₃M h₃N height
  obtain ⟨Y₂, hI₂, e₂, h₂⟩ :=
    auxiliaryLiftFirst_historyCopy_thirdSlotSlices X P hP root hM hW N hN h₃M h₃N height
  have eq (Z : AuxiliaryInterfaceHistory S')
      (hZ : AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.interface Z.history.interface) : Y = Z :=
    auxiliaryHistory_interface_injective S' (auxiliaryStageCopy_eq_of_support S'.planeMatching
      W A B (auxiliaryReference S) X.history.interface Y.history.interface Z.history.interface hI hZ)
  have he₁ := eq Y₁ hI₁
  have he₂ := eq Y₂ hI₂
  subst Y₁
  subst Y₂
  refine ⟨Y, hI, e₀, e₁, e₂, ?_, ?_, ?_⟩
  · intro d
    obtain ⟨r, hr, hr', hs⟩ := h₀ d
    exact ⟨_, _, retainedMask_eq_of_matching_component G 0 (auxiliaryReference_periodic S) d.val.connected hr,
      retainedMask_eq_of_matching_component G' 0 (auxiliaryReference_periodic S') (e₀ d).val.connected hr', hs⟩
  · intro d
    obtain ⟨r, hr, hr', _, hs⟩ := h₁ d
    exact ⟨_, _, retainedMask_eq_of_component G 1 X.history.lower.intermediatePeriodic.1
      (auxiliaryReference_periodic S) d.val.connected hr,
      retainedMask_eq_of_component G' 1 Y.history.lower.intermediatePeriodic.1
        (auxiliaryReference_periodic S') (e₁ d).val.connected hr', hs⟩
  · intro d
    obtain ⟨r, hr, hr', hs⟩ := h₂ d
    exact ⟨_, _, retainedMask_eq_of_matching_component G 2 (auxiliaryReference_periodic S) d.val.connected hr,
      retainedMask_eq_of_matching_component G' 2 (auxiliaryReference_periodic S') (e₂ d).val.connected hr', hs⟩

end TiltedIsing.Impl.RG
