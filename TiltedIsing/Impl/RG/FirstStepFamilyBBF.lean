-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesMarkedChoices
public import TiltedIsing.Impl.RG.FirstTreesWeightedPatchEdges
public import TiltedIsing.Impl.RG.FirstStepFamilyBBFData
import Mathlib.Tactic

/-! # Marked spatial estimate for the actual transformed patch cumulant

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Coefficients and selected-matrix determinants are
retained in the actual complete vertices. The finite estimate connects
the marked spatial comparison to the same padded envelopes used by
the parameter choice and the global thin/fat summation.
-/

@[expose] public section
open Classical
open scoped BigOperators InnerProductSpace ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann
variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- Actual connected Berezin polynomial of the family patch inputs. -/
noncomputable def firstStepFamilyPatchCumulant
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (coefficient : V → ℂ) (e : FirstTreePatchLabel n → GeneratorSpace d) : Algebra d :=
  gaussianCovarianceJointCumulant (firstStepFamilyPatchCovariance S D member)
    (fun v => (coefficient v/(selectedPatchMatrix (S v) D.weights).det) •
      firstTreePatchFullInput e v)

/-- The actual selected-matrix cumulant satisfies the spatially weighted
marked support-tree comparison. Geometry and external budgets are
finite proof ingredients of this helper, not premises of a source node. -/
theorem firstStepFamilyPatchCumulant_marked_bound_of_budgets
    {r d : ℕ} {n t : Fin (r+1) → ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (coefficient : Fin (r+1) → ℂ) (e : FirstTreePatchLabel n → GeneratorSpace d)
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u₀ W B)
    (block : A → Fin (r+1)) (inputs : SimpleGraph A)
    (hinput : ∀ x y, block x = block y → inputs.Reachable x y)
    (slot : Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n))) → A)
    (hslot : ∀ j, block (slot j) = (firstTreeInputWordFamily (firstTreePatchWord n)).owner j)
    (position : A → FieldOccurrence)
    (hposition : ∀ j, (position (slot j)).2 =
      (firstTreePatchLabelPosition S (firstTreeInputSlotLabel (firstTreePatchWord n) j)).1)
    (output : Fin (2*d) → FieldOccurrence) (root : Fin (2*d))
    (profile : FirstTreePatchLabel n → ℝ) (hp : ∀ x, 0 ≤ profile x)
    (hmark : ∀ j, ‖e (firstTreeInputSlotLabel (firstTreePatchWord n) j) root‖ *
      Real.exp (2*a*occurrenceEdgeCost (position (slot j)) (output root)) ≤
        firstStepFamilyPatchExternalBudget S D member c
          (firstTreeInputSlotLabel (firstTreePatchWord n) j) *
            profile (firstTreeInputSlotLabel (firstTreePatchWord n) j))
    (hleg : ∀ j, (∑ y, ‖e (firstTreeInputSlotLabel (firstTreePatchWord n) j) y‖ *
      Real.exp (2*a*occurrenceEdgeCost (position (slot j)) (output y))) ≤
        firstStepFamilyPatchExternalBudget S D member c
          (firstTreeInputSlotLabel (firstTreePatchWord n) j)) :
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal (if root ∈ U then
      ‖(monomialBasis d).coord U (firstStepFamilyPatchCumulant S D member coefficient e)‖ *
        Real.exp (a*anchoredTreeLength (U.image output)) else 0)) ≤
      ENNReal.ofReal ((∏ v,
        firstStepFamilyPaddedPatchEnvelope D member (S v) c (coefficient v) W B) *
        Real.exp (2*a*(∑ e ∈ inputs.edgeFinset, firstTreeMappedEdgeCost position e)) *
          ∑ j, profile (firstTreeInputSlotLabel (firstTreePatchWord n) j)) *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (firstStepFamilyEndpointEdges D (2*a))
            (firstTreePatchSupport (S (firstTreeLabelledParent T j)))
            (firstTreePatchSupport (S j.succ)) := by
  let words := firstTreePatchWord n
  let label := firstTreeInputSlotLabel words
  let colour := fun j => (label j).2
  let idx := firstTreePatchSlotIndex n
  let u := fun j => W (firstTreePatchRows S (idx j))
  let v := fun j => B (firstStepFamilyPatchForms S D (idx j))
  let site := fun j => firstTreePatchLabelPosition S (label j)
  let external := fun j => firstStepFamilyPatchExternalBudget S D member c (label j)
  have hcov (i j) (hi : colour i = true) (hj : colour j = false) :
      ENNReal.ofReal (‖firstStepFamilyPatchCovariance S D member (idx i) (idx j)‖ *
        Real.exp (2*a*occurrenceEdgeCost (position (slot i)) (position (slot j)))) ≤
      firstStepFamilyPatchEdges D (2*a) (site i) (site j) := by
    change (label i).2 = true at hi
    change (label j).2 = false at hj
    have hposi : (position (slot i)).2 = (firstTreePatchWhitePosition (S (label i).1.1) (label i).1.2).1 := by
      have hh := hposition i
      change (position (slot i)).2 = (firstTreePatchLabelPosition S (label i)).1 at hh
      simpa only [firstTreePatchLabelPosition,hi,ite_true] using hh
    have hposj : (position (slot j)).2 = (firstTreePatchBlackPosition (S (label j).1.1) (label j).1.2).1 := by
      have hh := hposition j
      change (position (slot j)).2 = (firstTreePatchLabelPosition S (label j)).1 at hh
      simpa only [firstTreePatchLabelPosition,hj,Bool.false_eq_true,ite_false] using hh
    have hedge := firstStepFamilyPatchCovariance_weighted_edge (S (label j).1.1) D member (2*a)
      (label j).1.2 (firstTreePatchWhitePosition (S (label i).1.1) (label i).1.2)
      (position (slot j)).1 (position (slot i)).1
    dsimp only [firstStepFamilyPatchCovariance,firstStepFamilyPatchForms,
      firstTreePatchRows,idx,firstTreePatchSlotIndex] at ⊢
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    change ENNReal.ofReal (‖firstStepFamilyCovariance D.covariance D.weights member
      (firstNodePatchForm (S (label j).1.1) D.weights (label j).1.2)
      (firstTreePatchWhitePosition (S (label i).1.1) (label i).1.2).1‖ *
      Real.exp (2*a*occurrenceEdgeCost (position (slot i)) (position (slot j)))) ≤ _
    have hfi : position (slot i) = ((position (slot i)).1,
      (firstTreePatchWhitePosition (S (label i).1.1) (label i).1.2).1) := Prod.ext rfl hposi
    have hfj : position (slot j) = ((position (slot j)).1,
      (firstTreePatchBlackPosition (S (label j).1.1) (label j).1.2).1) := Prod.ext rfl hposj
    rw [hfi,hfj]
    simpa only [site,firstTreePatchLabelPosition,hi,hj,Bool.false_eq_true,ite_true,ite_false] using hedge
  have he (j) : 0 ≤ external j := by
    unfold external firstStepFamilyPatchExternalBudget
    split_ifs
    · exact firstStepFamilyWhiteCost_nonneg D member c hc
    · exact firstStepFamilyBlackCost_nonneg D member _ c hc _
  have hbound := firstTreeAllChoices_marked_spatial_bound
    (firstStepFamilyPatchCovariance S D member) (firstTreeInputWordFamily words) colour idx idx
    (e ∘ label) u v (firstTreeInputWordFamily_even _ (firstTreePatchWord_even n))
    (fun i j _ _ => hgram.1 _ _) block inputs hinput slot hslot position site
    (fun i => firstTreePatchSupport (S i)) (firstStepFamilyPatchEdges D (2*a))
    (firstStepFamilyPatchEdges_symm D (2*a)) (firstTreePatchSlotPosition_injOn S true)
    (firstTreePatchSlotPosition_injOn S false) (firstTreePatchSlotPosition_mem S)
    output root a ha hcov external (profile ∘ label) he (fun j => hp _) hmark hleg
  dsimp only [words,colour,idx,label,Function.comp_apply] at hbound
  rw [firstTreePatchFullInput_insertion e] at hbound
  let coeffNorm := ∏ v, ‖coefficient v/(selectedPatchMatrix (S v) D.weights).det‖
  have hcoeff : 0 ≤ coeffNorm := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have heq (U : Finset (Fin (2*d))) :
      ENNReal.ofReal (if root ∈ U then
        ‖(monomialBasis d).coord U (firstStepFamilyPatchCumulant S D member coefficient e)‖ *
          Real.exp (a*anchoredTreeLength (U.image output)) else 0) =
      ENNReal.ofReal coeffNorm * ENNReal.ofReal (if root ∈ U then
        ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant
          (firstStepFamilyPatchCovariance S D member) (firstTreePatchFullInput e))‖ *
            Real.exp (a*anchoredTreeLength (U.image output)) else 0) := by
    by_cases hr : root ∈ U
    · simp only [hr,ite_true]
      rw [firstStepFamilyPatchCumulant,firstTreeCovarianceCumulant_smul_inputs,map_smul,norm_smul,norm_prod]
      rw [mul_assoc,ENNReal.ofReal_mul hcoeff]
    · simp only [hr,ite_false,ENNReal.ofReal_zero,mul_zero]
  simp_rw [heq]
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left hbound (bot_le : 0 ≤ ENNReal.ofReal coeffNorm)).trans_eq
  rw [← mul_assoc,← ENNReal.ofReal_mul hcoeff]
  congr 2
  rw [← mul_assoc,← mul_assoc,firstStepFamilyPatchEnvelope_product S D member c coefficient W B]

end TiltedIsing.Impl.RG
