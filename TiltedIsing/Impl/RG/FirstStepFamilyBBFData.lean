-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyEdges
public import TiltedIsing.Impl.RG.FirstStepFamilyPaddedThin
public import TiltedIsing.Impl.RG.FirstTreesPatchCumulant
public import TiltedIsing.Impl.RG.FirstTreesPatchMarkedBound
import Mathlib.Tactic

/-! # Actual family BBF patch data and padded occurrence products

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. All covariance entries are actual
selected-matrix contractions. External costs use the class exponent.
The determinant is the original Kasteleyn determinant.
-/

@[expose] public section
open Classical
open scoped BigOperators InnerProductSpace ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann
variable {ι : Type*} {C : FirstStepFamilyConstants}
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Black forms of the actual complete family of selected patches. -/
noncomputable def firstStepFamilyPatchForms {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C)
    (j : Fin (Fintype.card (Σ i : V, Fin (n i)))) : CorrectGramBlackForm :=
  firstNodePatchForm (S (firstTreePatchEnum n j).1) D.weights (firstTreePatchEnum n j).2

/-- Actual cross-input covariance, retaining repeated physical positions. -/
noncomputable def firstStepFamilyPatchCovariance {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι) :
    Matrix (Fin (Fintype.card (Σ i : V, Fin (n i))))
      (Fin (Fintype.card (Σ i : V, Fin (n i)))) ℂ :=
  fun i j => firstStepFamilyCovariance D.covariance D.weights member
    (firstStepFamilyPatchForms S D j) (firstTreePatchRows S i)

/-- Actual balanced convolution budget at each retained occurrence. -/
noncomputable def firstStepFamilyPatchExternalBudget {n t : V → ℕ}
    (S : ∀ i, SelectedPatchSupport (n i) (t i)) (D : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) (x : FirstTreePatchLabel n) : ℝ :=
  if x.2 then firstStepFamilyWhiteCost D member c
  else firstStepFamilyBlackCost D member (S x.1.1) c x.1.2

theorem firstStepFamilyWhiteCost_nonneg (D : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) (hc : 0 ≤ c) : 0 ≤ firstStepFamilyWhiteCost D member c := by
  unfold firstStepFamilyWhiteCost firstIntegrationExternalWeightedL1
  exact mul_nonneg (mul_nonneg hc (tsum_nonneg fun x => by
    unfold firstIntegrationSpatialWeight; positivity)) (Real.sqrt_nonneg _)

theorem firstStepFamilyBlackCost_nonneg (D : FirstStepFamilyData ι C) (member : ι)
    {n t : ℕ} (S : SelectedPatchSupport n t) (c : ℝ) (hc : 0 ≤ c) (i : Fin n) :
    0 ≤ firstStepFamilyBlackCost D member S c i := by
  unfold firstStepFamilyBlackCost firstIntegrationExternalWeightedL1
  exact div_nonneg (mul_nonneg hc (tsum_nonneg fun x => by
    unfold firstIntegrationSpatialWeight; positivity)) (Real.sqrt_nonneg _)

/-- Exact regrouping of every independent occurrence budget, keeping
the source determinant gain once per input and all actual Gram norms. -/
theorem firstStepFamilyPatchEnvelope_product {n t : V → ℕ}
    (S : ∀ i, SelectedPatchSupport (n i) (t i)) (D : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) (coefficient : V → ℂ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace) :
    (∏ i, ‖coefficient i/(selectedPatchMatrix (S i) D.weights).det‖) *
      (∏ j,
        (firstStepFamilyPatchExternalBudget S D member c
          (firstTreeInputSlotLabel (firstTreePatchWord n) j) +
        if (firstTreeInputSlotLabel (firstTreePatchWord n) j).2 then
          max 1 ‖W (firstTreePatchRows S (firstTreePatchSlotIndex n j))‖
        else max 1 ‖B (firstStepFamilyPatchForms S D (firstTreePatchSlotIndex n j))‖)) =
      ∏ i, firstStepFamilyPaddedPatchEnvelope D member (S i) c (coefficient i) W B := by
  let f : FirstTreePatchLabel n → ℝ := fun x =>
    firstStepFamilyPatchExternalBudget S D member c x +
      if x.2 then max 1 ‖W (firstTreePatchWhitePosition (S x.1.1) x.1.2).1‖
      else max 1 ‖B (firstNodePatchForm (S x.1.1) D.weights x.1.2)‖
  have he (j : Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n)))) :
      (firstStepFamilyPatchExternalBudget S D member c
          (firstTreeInputSlotLabel (firstTreePatchWord n) j) +
        if (firstTreeInputSlotLabel (firstTreePatchWord n) j).2 then
          max 1 ‖W (firstTreePatchRows S (firstTreePatchSlotIndex n j))‖
        else max 1 ‖B (firstStepFamilyPatchForms S D (firstTreePatchSlotIndex n j))‖) =
        f (firstTreeInputSlotLabel (firstTreePatchWord n) j) := by
    dsimp only [firstTreePatchRows,firstTreePatchSlotIndex,firstStepFamilyPatchForms]
    rw [Equiv.apply_symm_apply]
  simp_rw [he]
  rw [firstTreeSlotProduct_labels,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [firstTreePatchWord,List.map_append,List.prod_append,List.map_ofFn,List.prod_ofFn]
  simp only [Function.comp_apply,f,firstStepFamilyPatchExternalBudget,ite_true,Bool.false_eq_true,ite_false,
    firstTreePatchWhitePosition]
  rw [firstStepFamilyPaddedPatchEnvelope,firstTreePaddedChoiceEnvelope,
    firstNodeOccurrenceEnvelope,firstNodeChoiceSum_eq,firstNodeChoiceSum_eq]

end TiltedIsing.Impl.RG
