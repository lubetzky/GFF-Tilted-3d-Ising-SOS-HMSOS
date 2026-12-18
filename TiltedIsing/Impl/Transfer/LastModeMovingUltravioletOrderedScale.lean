-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOrderedBBF
import TiltedIsing.Impl.RG.MovingFirstIntegrationOutputScaling
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignedProjection
import Mathlib.Tactic
import TiltedIsing.Impl.RG.TorusFirstStepImageOutputPhase

/-! # Representative scaling of the signed moving planar fibre -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- On the physical ordered window, the lifted moving bulk coefficient
at the selected representative radius is the unit-radius BBF
coefficient multiplied by one radius factor per external field
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarOrderedCoefficient_eq_scaledLiftedBBF
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (Z : Fin (i.1 + 1) → HexCoord) (p' : Fin (i.1 + 1) → FirstTreeCanonicalInput)
    (hp : ∀ v, (p' v).1.1.1 = rgTranslatePlanarEdge (Z v) '' (i.2 v).1.1.1)
    (hb : ∀ v, (p' v).2 = (i.2 v).2)
    (r : ℝ) (sites : ℕ ≃ HexCoord) {d k : ℕ} (g : Fin k → Fin (2 * d))
    (hg : Function.Injective g) :
    let U := Finset.univ.image g
    let v := firstTreeWindowOutput sites d ∘ g
    let patch j := (firstTreeCanonicalInputData L M (i.2 j)).2.2.translate (Z j)
    let coeff j := firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) (i.2 j)
    let words := firstTreePatchWord (fun j => (firstTreeCanonicalInputData L M (i.2 j)).1)
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex (fun j => (firstTreeCanonicalInputData L M (i.2 j)).1)
    (∀ j, coeff j ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L M (i.2 j)).2.2 D.weights).det ≠ 0) →
    initialEndpoint_orderingSign v *
        movingFirstStepSignedGlobalCoefficient Q L M D member r sites ⟨i.1, p'⟩ (Finset.univ.image v) =
      (r : ℂ) ^ k * ((monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ k (fun j => Pi.single (g j) 1)) *
        ((∏ j, firstTreeCanonicalWordPhase L M (i.2 j) *
          (coeff j / (selectedPatchMatrix (firstTreeCanonicalInputData L M (i.2 j)).2.2 D.weights).det)) *
          torusFirstStepBBFCoordinateSum (firstStepFamilyPatchCovariance patch D member)
            (firstTreeInputWordFamily words) (fun j => (label j).2) idx idx
            (firstStepFamilyPatchConvolutionVector patch D member 1 (firstTreeWindowSite sites d) ∘ label) U /
          ((i.1 + 1).factorial : ℂ))) := by
  intro U v patch coeff words label idx hdet
  have himage : Finset.univ.image v = U.image (firstTreeWindowOutput sites d) :=
    Finset.image_image.symm
  let P := Finset.univ.image v
  have hP : P ⊆ firstTreeWindowSupport sites d := by
    change Finset.univ.image v ⊆ _
    rw [himage]
    exact Finset.image_subset_image (Finset.subset_univ _)
  have hphys : FirstTreePhysicalSupport P := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hP ha)
    unfold firstTreeWindowOutput
    split <;> simp
  have hscale :
      movingFirstStepSignedGlobalCoefficient Q L M D member r sites ⟨i.1, p'⟩ P =
        (r : ℂ) ^ k * movingFirstStepSignedGlobalCoefficient Q L M D member 1 sites ⟨i.1, p'⟩ P := by
    rw [movingFirstStepSignedGlobalCoefficient, ite_eq_left hphys,
      movingFirstStepSignedGlobalCoefficient, ite_eq_left hphys,
      movingFirstStepSignedWindowCoefficient_independent Q L M D member r sites sites
        (firstTreeSupportWindowSize sites P) d ⟨i.1, p'⟩ P
        (firstTreePhysicalSupport_subset_window sites P hphys) hP,
      movingFirstStepSignedWindowCoefficient_independent Q L M D member 1 sites sites
        (firstTreeSupportWindowSize sites P) d ⟨i.1, p'⟩ P
        (firstTreePhysicalSupport_subset_window sites P hphys) hP]
    unfold movingFirstStepSignedWindowCoefficient
    have hU : U.card = k := by
      dsimp only [U]
      rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
    rw [show P = U.image (firstTreeWindowOutput sites d) from himage]
    rw [initialEndpoint_windowInteraction_coordinate, initialEndpoint_windowInteraction_coordinate]
    let X (c : ℝ) := firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) c
      (firstTreeWindowSite sites d) ⟨i.1, p'⟩
    let s := initialEndpoint_orderingSign (initialEndpoint_windowTuple sites d U)
    let coord := (monomialBasis d).coord U
    change coord (X r) * s = (r : ℂ) ^ k * (coord (X 1) * s)
    have hX : coord (X r) = (r : ℂ) ^ U.card * coord (X 1) :=
      firstStepFamilyCanonicalSourceSeriesTerm_scale_coordinate Q L M D member (fun _ => 1) r
        (firstTreeWindowSite sites d) ⟨i.1, p'⟩ U
    rw [hX, hU, mul_assoc]
  rw [show Finset.univ.image v = P from rfl, hscale, mul_left_comm]
  exact congrArg ((r : ℂ) ^ k * ·)
    (lastMode_movingPlanarOrderedCoefficient_eq_liftedBBF Q L M D member i Z p' hp hb sites g hg hdet)

end TiltedIsing.Impl.Transfer
