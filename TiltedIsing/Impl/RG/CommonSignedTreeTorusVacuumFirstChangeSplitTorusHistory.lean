-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusSupportLine
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarWeightedTuple
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarWeightedTuple
import TiltedIsing.Impl.RG.TorusFirstStepImageSelectedLineBudget
import Mathlib.Tactic

/-! # Counting the weighted native histories on physical supports -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Matrix
open scoped ENNReal

/-- Attach the native patched residual bound to the weighted selected lines
of each history. Relaxing the selected slots to support edges leaves the
residual integral at its own covariance throughout. -/
theorem vacuumNativeWeightedCoordinateMass_mul_patch_le_of_residualBound
    {X : Type*} {n k : ℕ}
    (a : GaussianOccurrenceFamily (Fin (k+1)) n) (colour : Fin n → Bool)
    (C : Matrix (Fin n) (Fin n) ℂ) (weight : Fin n → Fin n → ℝ)
    (hweight : ∀ i j, 0 ≤ weight i j) (support : Fin (k+1) → Finset X)
    (line : X → X → ℝ≥0∞) (hsymm : ∀ x y, line x y = line y x)
    (p g : ℝ) (hg : 0 ≤ g)
    (i₀ : TorusFirstStepBBFCoordinateIndex (d := 0) a colour) :
    let role := firstTreeChoiceRole colour i₀.1.val
    let bal := i₀.1.property
    let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role bal)
    let b := firstTreeRoleBlackSlot role bal
    let w := firstTreeRoleWhiteSlot role bal
    let C' := C.submatrix b w
    let L : Matrix (Fin n) (Fin n) ℂ := fun i j => (weight i j : ℂ) * C i j
    let L' := L.submatrix b w
    (∀ (S : Finset (ForestPair (Fin (k+1)))) (hS : S ∈ wickSpanningTrees),
      ∀ h : ContractionHistory (firstTreeRoleCount role .fastBlack) S.toList.length,
        h ∈ compatibleContractionHistories S.toList f.blackVertex f.whiteVertex →
        ‖outerResidualIntegral S f.blackVertex f.whiteVertex h C'‖ * p ≤ g) →
    (∀ u v, firstTreeOrientedEndpointWeight f.blackVertex f.whiteVertex L' u v ≤
      firstTreeSupportEdge line (support u) (support v)) →
    ENNReal.ofReal ((∑' i : TorusFirstStepBBFCoordinateIndex (d := 0) a colour,
      vacuumCoordinateLineWeight a colour weight i *
        ‖torusFirstStepBBFCoordinateEntry C a colour id id (fun _ => 0) ∅ i‖) * p) ≤
      ENNReal.ofReal g * ∑ S : {S : Finset (ForestPair (Fin (k+1))) // S ∈ wickSpanningTrees},
        ∏ j : Fin k, firstTreeSupportEdge (fun x y => 2 * line x y)
          (support (firstTreeLabelledParent S j)) (support j.succ) := by
  classical
  intro role bal f b w C' L L' hdet hline
  rw [vacuumPlanar_weightedCoordinates_eq_historySum C weight hweight a colour i₀]
  have hmass :
      (∑ S ∈ wickSpanningTrees, ∑ h ∈ compatibleContractionHistories S.toList f.blackVertex f.whiteVertex,
        ‖contractionCovarianceProduct L' h‖ * ‖outerResidualIntegral S f.blackVertex f.whiteVertex h C'‖) * p ≤
      firstTreeEndpointSum f.blackVertex f.whiteVertex L' * g := by
    unfold firstTreeEndpointSum
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro S hS
    calc
      _ ≤ ∑ h ∈ compatibleContractionHistories S.toList f.blackVertex f.whiteVertex,
          ‖contractionCovarianceProduct L' h‖ * g := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro h hh
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hdet S hS h hh) (norm_nonneg _)
      _ = firstTreeHistoryNormSum S.toList f.blackVertex f.whiteVertex L' * g := by
        rw [firstTreeHistoryNormSum, Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (firstTreeHistoryNormSum_le _ _ _ _) hg
  refine (ENNReal.ofReal_le_ofReal hmass).trans ?_
  rw [ENNReal.ofReal_mul (firstTreeEndpointSum_nonneg f.blackVertex f.whiteVertex L'), mul_comm]
  exact mul_le_mul_of_nonneg_left (torusFirstStep_endpointSum_le_supportProducts_of_orientedBound
    f.blackVertex f.whiteVertex L' support line hsymm hline) bot_le

end TiltedIsing.Impl.RG.Packet3

