-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilySpatial
public import TiltedIsing.Impl.RG.BulkFirstStepMarkedOutputChoices
import Mathlib.Tactic

/-! # Output-rooted spatial comparison for moving first-step patches

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]; Lemma 5.27 [`lem:moving-first-integration`]. The source marks are located at
the original input positions. The fast contraction and the slow
external leg both use the chosen moving family member.
-/

@[expose] public section

open Classical
open scoped BigOperators InnerProductSpace ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- The actual selected-matrix cumulant satisfies the spatially weighted
marked support-tree comparison. Geometry and external budgets supply
the finite comparison. -/
theorem firstStepFamilyPatchCumulant_source_output_bound_of_budgets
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
    (output : Fin (2*d) → FieldOccurrence) (marks : Finset FieldOccurrence)
    (hm : marks ⊆ Finset.univ.image position) (root : Fin (2*d))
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
        Real.exp (a*anchoredTreeLength (marks ∪ U.image output)) else 0)) ≤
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
  have hbound := firstBulkAllChoices_source_output_spatial_bound
    (firstStepFamilyPatchCovariance S D member) (firstTreeInputWordFamily words) colour idx idx
    (e ∘ label) u v (firstTreeInputWordFamily_even _ (firstTreePatchWord_even n))
    (fun i j _ _ => hgram.1 _ _) block inputs hinput slot hslot position site
    (fun i => firstTreePatchSupport (S i)) (firstStepFamilyPatchEdges D (2*a))
    (firstStepFamilyPatchEdges_symm D (2*a)) (firstTreePatchSlotPosition_injOn S true)
    (firstTreePatchSlotPosition_injOn S false) (firstTreePatchSlotPosition_mem S)
    output marks hm root a ha hcov external (profile ∘ label) he (fun j => hp _) hmark hleg
  dsimp only [words,colour,idx,label,Function.comp_apply] at hbound
  rw [firstTreePatchFullInput_insertion e] at hbound
  let coeffNorm := ∏ v, ‖coefficient v/(selectedPatchMatrix (S v) D.weights).det‖
  have hcoeff : 0 ≤ coeffNorm := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have heq (U : Finset (Fin (2*d))) :
      ENNReal.ofReal (if root ∈ U then
        ‖(monomialBasis d).coord U (firstStepFamilyPatchCumulant S D member coefficient e)‖ *
          Real.exp (a*anchoredTreeLength (marks ∪ U.image output)) else 0) =
      ENNReal.ofReal coeffNorm * ENNReal.ofReal (if root ∈ U then
        ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant
          (firstStepFamilyPatchCovariance S D member) (firstTreePatchFullInput e))‖ *
            Real.exp (a*anchoredTreeLength (marks ∪ U.image output)) else 0) := by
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

/-- All original selected-patch occurrences in a planar input tuple
obey the support-tree bound with a linear internal-size reserve and
a common root profile. This includes arbitrary overlapping thin/fat
inputs, and keeps their actual selected-matrix coefficients. -/
theorem firstStepFamilyPlanarPatchCumulant_source_output_bound
    {r d : ℕ} {n t : Fin (r+1) → ℕ}
    (P : Fin (r+1) → RGPlanarPattern)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hS : ∀ v, firstTreePatchSupport (S v) =
      (rgPlanarPatternSupportFinset (P v)).image firstTreePatchVertexEquiv)
    (D : FirstStepFamilyData ι C) (member : ι)
    (a c : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ C.externalExponent)
    (han : 2*a ≤ C.externalExponent) (ha₁ : 2*a ≤ 1) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight C.externalExponent z*
      ‖D.externalKernel member z‖))
    (coefficient : Fin (r+1) → ℂ) (site : Fin d → ℤ × ℤ)
    (hinj : Function.Injective site) (colour : Fin (2*d) → Fin 4) (root : Fin (2*d))
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (marks : Finset FieldOccurrence)
    (hm : marks ⊆ Finset.univ.biUnion (fun v =>
      (rgPlanarPatternSupportFinset (P v)).image firstTreePlanarOccurrence))
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u₀ W B) :
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal (if root ∈ U then
      ‖(monomialBasis d).coord U (firstStepFamilyPatchCumulant S D member coefficient
        (firstStepFamilyPatchConvolutionVector S D member c site))‖ *
        Real.exp (a*anchoredTreeLength (marks ∪ U.image
          (fun j => (colour j,firstTreeOutputCoordinate site j)))) else 0)) ≤
      ENNReal.ofReal ((∏ v, firstStepFamilyPaddedPatchEnvelope D member (S v)
        (2*Real.exp 1*c) (coefficient v) W B) *
        Real.exp (12*a*∑ v, (rgPlanarPatternSize (P v) : ℝ)) *
        (2*∑ v, ∑ x ∈ (rgPlanarPatternSupportFinset (P v)).image firstTreePatchVertexEquiv,
          firstStepFamilyCommonMarkedLeg D.weights (D.externalKernel member) C.externalExponent (2*a)
            (x.1-firstTreeOutputCoordinate site root))) *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (firstStepFamilyEndpointEdges D (2*a))
            ((rgPlanarPatternSupportFinset (P (firstTreeLabelledParent T j))).image
              firstTreePatchVertexEquiv)
            ((rgPlanarPatternSupportFinset (P j.succ)).image firstTreePatchVertexEquiv) := by
  let A := FirstTreePlanarSupportSlot (fun v => rgPlanarPatternSupportFinset (P v))
  letI : Nonempty A := by
    letI := (firstTreeRGPlanarSupport_connected (P 0)).nonempty
    exact ⟨⟨0,Classical.choice inferInstance⟩⟩
  let slot := firstTreePatchPlanarSlot P S hS
  let position := fun x : A => firstTreePlanarOccurrence x.2.val
  let profile := fun x : HexVertex => firstStepFamilyCommonMarkedLeg D.weights (D.externalKernel member)
    C.externalExponent (2*a) (x.1-firstTreeOutputCoordinate site root)
  have hp (x : HexVertex) : 0 ≤ profile x :=
    (firstStepFamilyCommonMarkedLeg_bounds D.weights (D.externalKernel member) C.externalExponent (2*a) hn hs).1 _
  obtain ⟨hleg,hmark⟩ := firstStepFamilyPatchConvolutionVector_spatial_budgets S D member (2*a) c hn (by positivity) han ha₁ hc hs site hinj root
  have hpos (j) := firstTreePatchPlanarSlot_position P S hS j
  have hbound := firstStepFamilyPatchCumulant_source_output_bound_of_budgets S D member a
    (2*Real.exp 1*c) ha (by positivity) coefficient
    (firstStepFamilyPatchConvolutionVector S D member c site) Cg u₀ W B hgram
    (fun x : A => x.1) (firstTreePlanarInputGraph (fun v => rgPlanarPatternSupportFinset (P v)))
    (firstTreeRGPlanarInputs_within P) slot (firstTreePatchPlanarSlot_owner P S hS)
    position hpos (fun j => (colour j,firstTreeOutputCoordinate site j)) marks (by
      intro x hx
      obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp (hm hx)
      obtain ⟨y,hy,hxy⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨⟨v,y,hy⟩,Finset.mem_univ _,hxy⟩) root
    (fun x => profile (firstTreePatchLabelPosition S x)) (fun x => hp _) (by
      intro j
      simpa only [occurrenceEdgeCost, hpos j,position,slot,profile] using
        hmark (firstTreeInputSlotLabel (firstTreePatchWord n) j)) (by
      intro j
      simpa only [occurrenceEdgeCost,hpos j,position,slot] using
        hleg (firstTreeInputSlotLabel (firstTreePatchWord n) j))
  simp_rw [hS] at hbound
  apply hbound.trans
  apply mul_le_mul_of_nonneg_right _ bot_le
  apply ENNReal.ofReal_le_ofReal
  have hprod : 0 ≤ ∏ v, firstStepFamilyPaddedPatchEnvelope D member (S v)
      (2*Real.exp 1*c) (coefficient v) W B := by
    apply Finset.prod_nonneg
    intro v hv
    exact firstStepFamilyPaddedPatchEnvelope_nonneg D member _ _ (by positivity) _ _ _
  apply mul_le_mul
  · apply mul_le_mul_of_nonneg_left _ hprod
    have he := firstTreeRGPlanarInputs_weight_absorbed P a (12*a) ha le_rfl
    simpa only [mul_assoc] using he
  · exact firstTreePatchPlanarSlot_sum_le P S hS profile hp
  · exact Finset.sum_nonneg (fun j _ => hp _)
  · positivity

end TiltedIsing.Impl.RG
