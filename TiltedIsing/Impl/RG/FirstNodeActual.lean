-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstNodeDeterminants
public import TiltedIsing.Impl.RG.FirstNodeThin
import Mathlib.Tactic

/-! # Occurrence sums with the actual fast covariance

Step 3 of the proof of Proposition 5.12 [`st:first-node`]. These objects are defined from covariance minors,
independently of any Gram representation. Gram vectors enter only in
the proof of the estimate.
-/

@[expose] public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The residual Wick minor for an external choice. The matrix uses
white rows and black columns, matching the Berezin convention. -/
noncomputable def firstNodeCovarianceMinor {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (X Y : Finset (Fin n)) : ℂ :=
  if h : Xᶜ.card = Yᶜ.card then
    (Matrix.of fun (i j : Fin Xᶜ.card) =>
      C (firstNodeRetained X i) (firstNodeRetained Y (Fin.cast h j))).det else 0

/-- Sum of the absolute Wick minors and the costs of the external
occurrences. Unlike the majorant, this definition contains no Gram data. -/
noncomputable def firstNodeCovarianceChoiceSum {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (we be : Fin n → ℝ) : ℝ :=
  ∑ X : Finset (Fin n), ∑ Y : Finset (Fin n),
    ((∏ i ∈ X, we i)*(∏ j ∈ Y, be j))*‖firstNodeCovarianceMinor C X Y‖

/-- Replace the actual covariance by a proved Gram representation only
inside the estimate. Every determinant and every external choice remains
in the left side. -/
theorem firstNodeCovarianceChoiceSum_le_of_gram {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C : Matrix (Fin n) (Fin n) ℂ) (W B : Fin n → E)
    (we be : Fin n → ℝ) (hw : ∀ i, 0 ≤ we i) (hb : ∀ i, 0 ≤ be i)
    (h : ∀ i j, C i j = ⟪W i, B j⟫_ℂ) :
    firstNodeCovarianceChoiceSum C we be ≤
      firstNodeOccurrenceEnvelope we (fun i => ‖W i‖) be (fun i => ‖B i‖) := by
  have heq : firstNodeCovarianceChoiceSum C we be = firstNodeDeterminantChoiceSum W B we be := by
    unfold firstNodeCovarianceChoiceSum firstNodeDeterminantChoiceSum
    apply Finset.sum_congr rfl
    intro X _
    apply Finset.sum_congr rfl
    intro Y _
    congr 1
    unfold firstNodeCovarianceMinor firstNodeResidualDeterminant
    split_ifs <;> simp only [h, norm_zero]
  rw [heq]
  exact firstNodeDeterminantChoiceSum_le W B we be hw hb

/-- Global residual determinants remain bounded after arbitrary tree
endpoint deletions, including when nodes become individually unbalanced.
Only the total residual determinant needs equal row and column counts. -/
theorem firstNodeCovarianceChoiceSum_selected_le_of_gram {n r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C : Matrix (Fin n) (Fin n) ℂ) (W B : Fin n → E)
    (we be : Fin n → ℝ) (hw : ∀ i, 0 ≤ we i) (hb : ∀ i, 0 ≤ be i)
    (h : ∀ i j, C i j = ⟪W i, B j⟫_ℂ)
    (white black : Fin r ↪ Fin n) :
    firstNodeCovarianceChoiceSum (C.submatrix white black) (we ∘ white) (be ∘ black) ≤
      firstNodeCompletedEnvelope we (fun i => ‖W i‖) be (fun i => ‖B i‖) := by
  apply (firstNodeCovarianceChoiceSum_le_of_gram _ (W ∘ white) (B ∘ black)
    (we ∘ white) (be ∘ black) (fun i => hw _) (fun i => hb _)
    (fun i j => h _ _)).trans
  rw [firstNodeOccurrenceEnvelope, firstNodeChoiceSum_eq, firstNodeChoiceSum_eq]
  exact mul_le_mul
    (firstNode_selected_product_le white (fun i => we i+‖W i‖)
      (fun i => add_nonneg (hw i) (norm_nonneg _)))
    (firstNode_selected_product_le black (fun i => be i+‖B i‖)
      (fun i => add_nonneg (hb i) (norm_nonneg _)))
    (Finset.prod_nonneg fun i _ => add_nonneg (hb _) (norm_nonneg _))
    (Finset.prod_nonneg fun i _ => by positivity)

/-- Actual untransformed node sum for a thin input. Step 3 of the proof of Proposition 5.12 [`st:first-node`]. -/
noncomputable def firstNodeActualThin {n : ℕ}
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ) (d a c : ℝ)
    (coefficient : ℂ) (x y : Fin n → ℤ × ℤ) : ℝ :=
  ‖coefficient‖*firstNodeCovarianceChoiceSum
    (fun i j => firstIntegrationFastKernel D (x j-y i))
    (fun _ => firstNodeWhiteExternalCost D.weights ζ d a c)
    (fun _ => firstNodeOrdinaryBlackCost D.weights ζ d a c)

/-- Actual transformed node sum for a fat input, including its selected
matrix denominator. Step 3 of the proof of Proposition 5.12 [`st:first-node`]. -/
noncomputable def firstNodeActualFat {n t : ℕ}
    (S : SelectedPatchSupport n t) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (d a c : ℝ) (coefficient : ℂ) : ℝ :=
  ‖coefficient/(selectedPatchMatrix S D.weights).det‖*firstNodeCovarianceChoiceSum
    (fun i j => ∑ k, selectedPatchMatrix S D.weights k j*
      firstIntegrationFastKernel D (selectedPatchFourierCoord (-S.black k)-
        selectedPatchFourierCoord (-S.white i)))
    (fun _ => firstNodeWhiteExternalCost D.weights ζ d a c)
    (firstNodeBlackExternalCost S D.weights ζ d a c)

theorem firstNodeActualThin_le_of_gram {n : ℕ}
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ) (d a c : ℝ) (hc : 0 ≤ c)
    (coefficient : ℂ) (x y : Fin n → ℤ × ℤ)
    (Cg u : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (h : CorrectGramRepresentation D Cg u W B) :
    firstNodeActualThin D ζ d a c coefficient x y ≤
      firstNodeThinEnvelope D ζ d a c coefficient x y W B := by
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg coefficient)
  apply le_trans _ (firstNodeOccurrenceEnvelope_le_completed _ _ _ _
    (fun _ => add_nonneg (firstNodeWhiteExternalCost_nonneg _ _ _ _ _ hc) (norm_nonneg _))
    (fun _ => by
      apply add_nonneg _ (norm_nonneg _)
      unfold firstNodeOrdinaryBlackCost firstIntegrationExternalWeightedL1
      exact div_nonneg (mul_nonneg hc (tsum_nonneg fun x => by
        unfold firstIntegrationSpatialWeight; positivity)) (Real.sqrt_nonneg d)))
  apply firstNodeCovarianceChoiceSum_le_of_gram _ (fun i => W (y i))
    (fun j => B (.ordinary (x j)))
  · exact fun _ => firstNodeWhiteExternalCost_nonneg _ _ _ _ _ hc
  · intro i
    unfold firstNodeOrdinaryBlackCost firstIntegrationExternalWeightedL1
    exact div_nonneg (mul_nonneg hc (tsum_nonneg fun x => by
      unfold firstIntegrationSpatialWeight; positivity)) (Real.sqrt_nonneg d)
  · intro i j
    exact h.1 (.ordinary (x j)) (y i)

theorem firstNodeActualFat_le_of_gram {n t : ℕ}
    (S : SelectedPatchSupport n t) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (d a c : ℝ) (hc : 0 ≤ c) (coefficient : ℂ)
    (Cg u : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (h : CorrectGramRepresentation D Cg u W B) :
    firstNodeActualFat S D ζ d a c coefficient ≤
      firstNodePatchEnvelope S D ζ d a c coefficient W B := by
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply le_trans _ (firstNodeOccurrenceEnvelope_le_completed _ _ _ _
    (fun _ => add_nonneg (firstNodeWhiteExternalCost_nonneg _ _ _ _ _ hc) (norm_nonneg _))
    (fun i => add_nonneg (firstNodeBlackExternalCost_nonneg S _ _ _ _ _ hc i) (norm_nonneg _)))
  apply firstNodeCovarianceChoiceSum_le_of_gram _
    (fun i => W (selectedPatchFourierCoord (-S.white i)))
    (fun j => B (firstNodePatchForm S D.weights j))
  · exact fun _ => firstNodeWhiteExternalCost_nonneg _ _ _ _ _ hc
  · exact firstNodeBlackExternalCost_nonneg S _ _ _ _ _ hc
  · intro i j
    rw [← h.1, firstNodePatchForm_covariance]

end TiltedIsing.Impl.RG
