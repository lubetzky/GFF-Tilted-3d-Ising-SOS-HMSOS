-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarWindow
public import TiltedIsing.Impl.RG.MovingFirstIntegrationSignedTranslation
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignedProjection

/-! # Signed coefficient of the bulk tuple in a principal output window -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- The signed coefficient of the actual moving planar tuple is its
lifted BBF sum in any finite window containing the support, times the
physical exterior ordering factor for that window (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
This uses the same global coefficient as the moving bulk interaction. -/
theorem lastMode_movingPlanarSignedGlobalCoefficient_eq_liftedBBF
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (Z : Fin (i.1 + 1) → HexCoord) (p' : Fin (i.1 + 1) → FirstTreeCanonicalInput)
    (hp : ∀ v, (p' v).1.1.1 = rgTranslatePlanarEdge (Z v) '' (i.2 v).1.1.1)
    (hb : ∀ v, (p' v).2 = (i.2 v).2)
    (sites : ℕ ≃ HexCoord) {d : ℕ} (U : Finset (Fin (2 * d))) :
    let P := U.image (firstTreeWindowOutput sites d)
    let patch v := (firstTreeCanonicalInputData L M (i.2 v)).2.2.translate (Z v)
    let coeff v := firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) (i.2 v)
    let words := firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (i.2 v)).1)
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex (fun v => (firstTreeCanonicalInputData L M (i.2 v)).1)
    (∀ v, coeff v ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L M (i.2 v)).2.2 D.weights).det ≠ 0) →
    movingFirstStepSignedGlobalCoefficient Q L M D member 1 sites ⟨i.1, p'⟩ P =
      ((∏ v, firstTreeCanonicalWordPhase L M (i.2 v) *
        (coeff v / (selectedPatchMatrix (firstTreeCanonicalInputData L M (i.2 v)).2.2 D.weights).det)) *
        torusFirstStepBBFCoordinateSum (firstStepFamilyPatchCovariance patch D member)
          (firstTreeInputWordFamily words) (fun j => (label j).2) idx idx
          (firstStepFamilyPatchConvolutionVector patch D member 1 (firstTreeWindowSite sites d) ∘ label) U /
        ((i.1 + 1).factorial : ℂ)) *
        initialEndpoint_orderingSign (initialEndpoint_windowTuple sites d U) := by
  intro P patch coeff words label idx hdet
  have hP : P ⊆ firstTreeWindowSupport sites d :=
    Finset.image_subset_image (Finset.subset_univ U)
  have hphys : FirstTreePhysicalSupport P := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    unfold firstTreeWindowOutput
    split <;> simp
  rw [movingFirstStepSignedGlobalCoefficient, if_pos hphys,
    movingFirstStepSignedWindowCoefficient_independent Q L M D member 1 sites sites
      (firstTreeSupportWindowSize sites P) d ⟨i.1, p'⟩ P
      (firstTreePhysicalSupport_subset_window sites P hphys) hP]
  unfold movingFirstStepSignedWindowCoefficient
  rw [show P = _ from rfl, initialEndpoint_windowInteraction_coordinate]
  exact congrArg (· * initialEndpoint_orderingSign (initialEndpoint_windowTuple sites d U))
    (lastMode_movingPlanarWindowCoordinate_eq_bbfSum_of_patchDet Q L M D member i Z p'
      hp hb (firstTreeWindowSite sites d) U hdet)

end TiltedIsing.Impl.Transfer
