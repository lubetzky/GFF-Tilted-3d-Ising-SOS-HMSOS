-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneBareResidual
public import TiltedIsing.Impl.RG.FirstTreesEndpointMajorant
import Mathlib.Tactic

/-! # Weighted selected lines of a labelled plane tuple with emitted fields -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Weak51

/-- At one balanced fast choice of an arbitrary tuple, the tree sum of
individual unabsorbed plane residual norms keeps the complete patch.
A separate matrix charges the selected lines, so a connecting-length
reserve can be spent without changing the covariance inside the residual. -/
theorem physicalFieldBarePlanar_fastTupleHistoryMass_le_of_gram
    {C₀ : FirstStepFamilyConstants} {r : ℕ}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (D : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₀)
    (hD : ∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation D.covariance D.weights z (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (fat : Fin (r+1) → Bool)
    (P : Fin (r+1) → TorusFirstTreesPlanarInput) (m : ℝ) (hm : 0 ≤ m) :
    let patch v := (vacuumPlanarInputPatch L M (fat v) (P v)).2.2
    let words := vacuumBarePlanarWords P
    let label := firstTreeInputSlotLabel words
    let colour l := !(label l).2
    ∀ (choice : TorusFirstStepBBFChoice colour),
      let role := firstTreeChoiceRole colour choice.val
      let owner := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
        (firstTreeBalancedRoleEnum role choice.property)
      let q := firstTreeRoleCount role .fastBlack
      let C : Matrix (Fin q) (Fin q) ℂ := fun i j =>
        dressedSourceFastSpatialMatrixElement F z
          (torusFirstStepModeCoordinates (label (firstTreeRoleBlackSlot role choice.property i)).1 -
            torusFirstStepModeCoordinates (label (firstTreeRoleWhiteSlot role choice.property j)).1)
      ∀ (K : Matrix (Fin q) (Fin q) ℂ),
        (∑ S ∈ wickSpanningTrees (V := Fin (r+1)),
          ∑ h ∈ compatibleContractionHistories S.toList owner.blackVertex owner.whiteVertex,
            ‖contractionCovarianceProduct K h‖ *
              ‖outerResidualIntegral S owner.blackVertex owner.whiteVertex h C‖) *
          (∏ v, ‖(selectedPatchMatrix (patch v) D.weights).det‖) ≤
          firstTreeEndpointSum owner.blackVertex owner.whiteVertex K *
            ((∏ v, vacuumPlanarPatchGramCost (u := u) (M := m) (patch v) D.weights B) *
              Real.exp ((firstTreeRoleCount role .external : ℝ) + 2*r)) := by
  intro patch words label colour choice role owner q C K
  let det := ∏ v, ‖(selectedPatchMatrix (patch v) D.weights).det‖
  let cost := (∏ v, vacuumPlanarPatchGramCost (u := u) (M := m) (patch v) D.weights B) *
    Real.exp ((firstTreeRoleCount role .external : ℝ) + 2*r)
  have hcost : 0 ≤ cost := mul_nonneg
    (Finset.prod_nonneg fun _ _ => by unfold vacuumPlanarPatchGramCost; positivity) (Real.exp_nonneg _)
  change _ * det ≤ _ * cost
  rw [firstTreeEndpointSum, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro S hS
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ h ∈ compatibleContractionHistories S.toList owner.blackVertex owner.whiteVertex,
        ‖contractionCovarianceProduct K h‖ * cost := by
      apply Finset.sum_le_sum
      intro h hh
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      let address : PhysicalFieldBarePlanarHistory P 1 :=
        ⟨choice, ⟨S,hS⟩, ⟨h,hh⟩, fun _ => 0⟩
      exact physicalFieldBarePlanar_fastResidual_mul_patchDet_le_of_gram
        F z D hD u W B hGram L M fat P m hm address
    _ = firstTreeHistoryNormSum S.toList owner.blackVertex owner.whiteVertex K * cost := by
      rw [firstTreeHistoryNormSum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (firstTreeHistoryNormSum_le S.toList owner.blackVertex owner.whiteVertex K) hcost

end TiltedIsing.Impl.RG.Packet3
