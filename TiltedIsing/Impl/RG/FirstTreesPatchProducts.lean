-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPatchCovariance
public import TiltedIsing.Impl.RG.FirstTreesChoiceProducts
public import TiltedIsing.Impl.RG.FirstTreesPaddedFat
import Mathlib.Tactic

/-! # Actual transformed-fat choice products are the padded node envelopes

Step 3 of the proof of Proposition 5.12 [`st:first-node`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. This equality links the full original
occurrence product to the selected-patch node envelopes. It retains
each coefficient and its actual selected-matrix determinant.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

variable {V X : Type*} [Fintype V] [LinearOrder V]

theorem firstTreeInputSlotLabel_enum (words : V → List X) (i : V)
    (k : Fin (words i).length) :
    firstTreeInputSlotLabel words ((firstTreeInputSlotEnum words).symm ⟨i,k⟩) =
      (words i).get k := by
  change (fun z : FirstTreeInputSlot words => (words z.1).get z.2)
    ((firstTreeInputSlotEnum words) ((firstTreeInputSlotEnum words).symm ⟨i,k⟩)) = _
  rw [Equiv.apply_symm_apply]

/-- Product over occurrences, evaluated at their actual original labels. -/
theorem firstTreeSlotProduct_labels (words : V → List X) (f : X → ℝ) :
    (∏ j, f (firstTreeInputSlotLabel words j)) =
      ∏ i : V, ((words i).map f).prod := by
  rw [firstTreeSlotProduct_by_inputs words]
  apply Finset.prod_congr rfl
  intro i hi
  simp_rw [firstTreeInputSlotLabel_enum]
  rw [← List.prod_ofFn]
  change (List.ofFn (f ∘ (words i).get)).prod = _
  rw [← List.map_ofFn,List.ofFn_get]

/-- The actual external convolution budget at a white row or transformed
black column. The profile and radius are exactly those of the node bounds. -/
noncomputable def firstTreePatchExternalBudget {n t : V → ℕ}
    (S : ∀ i, SelectedPatchSupport (n i) (t i)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius a c : ℝ) (x : FirstTreePatchLabel n) : ℝ :=
  if x.2 then firstNodeWhiteExternalCost D.weights ζ radius a c
  else firstNodeBlackExternalCost (S x.1.1) D.weights ζ radius a c x.1.2

/-- Exact regrouping of every independent occurrence budget, keeping
the source determinant gain once per input and all actual Gram norms. -/
theorem firstTreePatchEnvelope_product {n t : V → ℕ}
    (S : ∀ i, SelectedPatchSupport (n i) (t i)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius a c : ℝ) (coefficient : V → ℂ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace) :
    (∏ i, ‖coefficient i/(selectedPatchMatrix (S i) D.weights).det‖) *
      (∏ j,
        (firstTreePatchExternalBudget S D ζ radius a c
          (firstTreeInputSlotLabel (firstTreePatchWord n) j) +
        if (firstTreeInputSlotLabel (firstTreePatchWord n) j).2 then
          max 1 ‖W (firstTreePatchRows S (firstTreePatchSlotIndex n j))‖
        else max 1 ‖B (firstTreePatchForms S D (firstTreePatchSlotIndex n j))‖)) =
      ∏ i, firstTreePaddedPatchEnvelope (S i) D ζ radius a c (coefficient i) W B := by
  let f : FirstTreePatchLabel n → ℝ := fun x =>
    firstTreePatchExternalBudget S D ζ radius a c x +
      if x.2 then max 1 ‖W (firstTreePatchWhitePosition (S x.1.1) x.1.2).1‖
      else max 1 ‖B (firstNodePatchForm (S x.1.1) D.weights x.1.2)‖
  have he (j : Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n)))) :
      (firstTreePatchExternalBudget S D ζ radius a c
          (firstTreeInputSlotLabel (firstTreePatchWord n) j) +
        if (firstTreeInputSlotLabel (firstTreePatchWord n) j).2 then
          max 1 ‖W (firstTreePatchRows S (firstTreePatchSlotIndex n j))‖
        else max 1 ‖B (firstTreePatchForms S D (firstTreePatchSlotIndex n j))‖) =
        f (firstTreeInputSlotLabel (firstTreePatchWord n) j) := by
    dsimp only [firstTreePatchRows,firstTreePatchSlotIndex,firstTreePatchForms]
    rw [Equiv.apply_symm_apply]
  simp_rw [he]
  rw [firstTreeSlotProduct_labels,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [firstTreePatchWord,List.map_append,List.prod_append,List.map_ofFn,List.prod_ofFn]
  simp only [Function.comp_apply,f,firstTreePatchExternalBudget,ite_true,Bool.false_eq_true,ite_false,
    firstTreePatchWhitePosition]
  rw [firstTreePaddedPatchEnvelope,firstTreePaddedChoiceEnvelope,
    firstNodeOccurrenceEnvelope,firstNodeChoiceSum_eq,firstNodeChoiceSum_eq]

end TiltedIsing.Impl.RG
