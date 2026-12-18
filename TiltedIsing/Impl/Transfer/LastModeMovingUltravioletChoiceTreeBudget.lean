-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChoiceCosts
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChoiceHistory
import Mathlib.Tactic

/-! # Summed moving ultraviolet majorant on a canonical tuple -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical ENNReal

/-- The lifted-line majorant of the moving ultraviolet comparison sums
over all balanced choices and compatible histories of a canonical tuple.
Residual Gram factors and surviving legs are paid by the product of the
independent slot budgets. The quotient tree mass is common to all the
choices (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingCanonicalChoice_budget_le_supportTrees
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {m : ℕ} (p : Fin (m + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let colour j := (label j).2
    let Γ := torusFirstStepModePeriodLattice T
    let support v := (firstTreePatchSupport (patch v)).image (quotientHex Γ)
    let edge := lastMode_movingVacuumSupportEdge D Γ
    ∀ (fast exterior : Fin (Fintype.card (FirstTreeInputSlot words)) → ℝ),
      (∀ i, 1 ≤ fast i) → (∀ i, 0 ≤ exterior i) →
    let budget (P : {P : Finset (Fin (Fintype.card (FirstTreeInputSlot words))) //
        firstTreeRoleCount (firstTreeChoiceRole colour P) .fastWhite =
          firstTreeRoleCount (firstTreeChoiceRole colour P) .fastBlack}) :=
      let role := firstTreeChoiceRole colour P.val
      let b := firstTreeRoleBlackSlot role P.property
      let w := firstTreeRoleWhiteSlot role P.property
      let e := firstTreeRoleExternalSlot role P.property
      let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
        (firstTreeBalancedRoleEnum role P.property)
      let row i := (label (b i)).1
      let col j := (label (w j)).1
      let mass i j := ∑' γ : Γ,
        let z := firstBalanceBlackCentre (patch (col j).1) (col j).2 -
          torusFirstStepModeCoordinates (-(patch (row i).1).white (row i).2) + γ.val
        firstIntegrationTreeSpatialWeight C.rowExponent z * D.envelope z
      ∑ S ∈ wickSpanningTrees (V := Fin (m + 1)),
        ∑ h ∈ compatibleContractionHistories S.toList f.blackVertex f.whiteVertex,
          (∏ i : Fin S.toList.length, mass
            ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i))
            ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i))) *
          (((∏ i, fast (b (contractionResidualBlack h i))) *
              ∏ i, fast (w (contractionResidualWhite h i))) * ∏ i, exterior (e i))
    ENNReal.ofReal (∑ P, budget P) ≤
      ENNReal.ofReal (∏ i, (fast i + exterior i)) *
        ∑ S : {S : Finset (ForestPair (Fin (m + 1))) // S ∈ wickSpanningTrees},
          ∏ j : Fin m, firstTreeSupportEdge (fun x y => 2 * edge x y)
            (support (firstTreeLabelledParent S j)) (support j.succ) := by
  intro n patch words label colour Γ support edge fast exterior hf he budget
  let treeBudget :=
    ∑ S : {S : Finset (ForestPair (Fin (m + 1))) // S ∈ wickSpanningTrees},
      ∏ j : Fin m, firstTreeSupportEdge (fun x y => 2 * edge x y)
        (support (firstTreeLabelledParent S j)) (support j.succ)
  let cost (P : Finset (Fin (Fintype.card (FirstTreeInputSlot words)))) :=
    (∏ i ∈ P, fast i) * ∏ i ∈ Pᶜ, exterior i
  have hcost (P) : 0 ≤ cost P :=
    mul_nonneg (Finset.prod_nonneg fun i _ => zero_le_one.trans (hf i))
      (Finset.prod_nonneg fun i _ => he i)
  have hterm (P) : 0 ≤ budget P := by
    unfold budget
    apply Finset.sum_nonneg
    intro S _
    apply Finset.sum_nonneg
    intro h _
    apply mul_nonneg
    · exact Finset.prod_nonneg fun _ _ => tsum_nonneg fun _ =>
        mul_nonneg (Real.exp_nonneg _) (D.envelope_nonneg _)
    · exact mul_nonneg
        (mul_nonneg (Finset.prod_nonneg fun _ _ => zero_le_one.trans (hf _))
          (Finset.prod_nonneg fun _ _ => zero_le_one.trans (hf _)))
        (Finset.prod_nonneg fun _ _ => he _)
  have htree (P) : ENNReal.ofReal (budget P) ≤ ENNReal.ofReal (cost P.val) * treeBudget := by
    let role := firstTreeChoiceRole colour P.val
    let b := firstTreeRoleBlackSlot role P.property
    let w := firstTreeRoleWhiteSlot role P.property
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum role P.property)
    let mass i j := ∑' γ : Γ,
      let z := firstBalanceBlackCentre (patch (label (w j)).1.1) (label (w j)).1.2 -
        torusFirstStepModeCoordinates (-(patch (label (b i)).1.1).white (label (b i)).1.2) + γ.val
      firstIntegrationTreeSpatialWeight C.rowExponent z * D.envelope z
    let lineMass (S : Finset (ForestPair (Fin (m + 1))))
        (h : ContractionHistory (firstTreeRoleCount role .fastBlack) S.toList.length) :=
      ∏ i : Fin S.toList.length, mass
        ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i))
        ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i))
    let lineBudget := ∑ S ∈ wickSpanningTrees (V := Fin (m + 1)),
      ∑ h ∈ compatibleContractionHistories S.toList f.blackVertex f.whiteVertex, lineMass S h
    have hline : ENNReal.ofReal lineBudget ≤ treeBudget :=
      (lastMode_movingCanonicalChoice_historyRowMass_le_supportTrees T L M p hi D P.val P.property).2.2
    have hmajorant : budget P ≤ cost P.val * lineBudget := by
      unfold lineBudget budget
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro S _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro h _
      rw [mul_comm (cost P.val) (lineMass S h)]
      have hnonneg : 0 ≤ lineMass S h :=
        Finset.prod_nonneg fun _ _ => tsum_nonneg fun _ =>
          mul_nonneg (Real.exp_nonneg _) (D.envelope_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (lastMode_residualAndExternalCost_le_choiceCost colour P.val P.property fast exterior hf he h)
        hnonneg
    exact ((ENNReal.ofReal_le_ofReal hmajorant).trans_eq (ENNReal.ofReal_mul (hcost _))).trans
      (mul_le_mul_of_nonneg_left hline bot_le)
  rw [ENNReal.ofReal_sum_of_nonneg (fun P _ => hterm P)]
  refine (Finset.sum_le_sum fun P _ => htree P).trans ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun P _ => hcost P.val)]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (lastMode_balancedChoiceCost_sum_le colour fast exterior (fun i => zero_le_one.trans (hf i)) he)) bot_le

end TiltedIsing.Impl.Transfer
