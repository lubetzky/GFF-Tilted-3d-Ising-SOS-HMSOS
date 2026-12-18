-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCanonicalPatchSlots
public import TiltedIsing.Impl.RG.FirstTreesCanonicalPatchData
public import TiltedIsing.Impl.RG.FirstTreesCommonRootSeries
public import TiltedIsing.Impl.RG.FirstTreesConvolutionBudgets
public import TiltedIsing.Impl.RG.FirstTreesPatchMarkedBound
import Mathlib.Tactic

/-! # Spatially weighted actual cumulants on every planar input tuple

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The original input graph, original transformed
occurrences, and genuine cutoff convolution vectors are instantiated
simultaneously. Geometry and leg budgets are conclusions of earlier
proofs, rather than additional assumptions of this comparison.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal InnerProductSpace
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

/-- The padded envelope is a genuine nonnegative finite product. -/
theorem firstTreePaddedPatchEnvelope_nonneg {n t : ℕ}
    (S : SelectedPatchSupport n t) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius a c : ℝ) (hc : 0 ≤ c) (coefficient : ℂ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace) :
    0 ≤ firstTreePaddedPatchEnvelope S D ζ radius a c coefficient W B := by
  unfold firstTreePaddedPatchEnvelope firstTreePaddedChoiceEnvelope firstNodeOccurrenceEnvelope
  simp only [firstNodeChoiceSum_eq]
  apply mul_nonneg (norm_nonneg _)
  apply mul_nonneg <;> apply Finset.prod_nonneg <;> intro i hi
  · exact add_nonneg (firstNodeWhiteExternalCost_nonneg _ _ _ _ _ hc)
      (le_trans (by norm_num) (le_max_left _ _))
  · exact add_nonneg (firstNodeBlackExternalCost_nonneg _ _ _ _ _ _ hc i)
      (le_trans (by norm_num) (le_max_left _ _))

/-- All original selected-patch occurrences in a planar input tuple
obey the support-tree bound with a linear internal-size reserve and
a common root profile. This includes arbitrary overlapping thin/fat
inputs, and keeps their actual selected-matrix coefficients. -/
theorem firstTreePlanarPatchCumulant_spatial_bound
    {r d : ℕ} {n t : Fin (r+1) → ℕ}
    (P : Fin (r+1) → RGPlanarPattern)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hS : ∀ v, firstTreePatchSupport (S v) =
      (rgPlanarPatternSupportFinset (P v)).image firstTreePatchVertexEquiv)
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ)
    (radius nodeExponent a c : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ nodeExponent)
    (han : 2*a ≤ nodeExponent) (ha₁ : 2*a ≤ 1) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight nodeExponent z*
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 z‖))
    (coefficient : Fin (r+1) → ℂ) (site : Fin d → ℤ × ℤ)
    (hinj : Function.Injective site) (colour : Fin (2*d) → Fin 4) (root : Fin (2*d))
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u₀ W B) :
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal (if root ∈ U then
      ‖(monomialBasis d).coord U (firstTreePatchCumulant S D coefficient
        (firstTreePatchConvolutionVector S D ζ radius c site))‖ *
        Real.exp (a*anchoredTreeLength (U.image
          (fun j => (colour j,firstTreeOutputCoordinate site j)))) else 0)) ≤
      ENNReal.ofReal ((∏ v, firstTreePaddedPatchEnvelope (S v) D ζ radius nodeExponent
        (2*Real.exp 1*c) (coefficient v) W B) *
        Real.exp (12*a*∑ v, (rgPlanarPatternSize (P v) : ℝ)) *
        (2*∑ v, ∑ x ∈ (rgPlanarPatternSupportFinset (P v)).image firstTreePatchVertexEquiv,
          firstTreeCommonMarkedLeg D.weights ζ (2*radius) nodeExponent (2*a)
            (x.1-firstTreeOutputCoordinate site root))) *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (firstTreeFastEndpointEdges D (2*a))
            ((rgPlanarPatternSupportFinset (P (firstTreeLabelledParent T j))).image
              firstTreePatchVertexEquiv)
            ((rgPlanarPatternSupportFinset (P j.succ)).image firstTreePatchVertexEquiv) := by
  let A := FirstTreePlanarSupportSlot (fun v => rgPlanarPatternSupportFinset (P v))
  letI : Nonempty A := by
    letI := (firstTreeRGPlanarSupport_connected (P 0)).nonempty
    exact ⟨⟨0,Classical.choice inferInstance⟩⟩
  let slot := firstTreePatchPlanarSlot P S hS
  let position := fun x : A => firstTreePlanarOccurrence x.2.val
  let profile := fun x : HexVertex => firstTreeCommonMarkedLeg D.weights ζ (2*radius)
    nodeExponent (2*a) (x.1-firstTreeOutputCoordinate site root)
  have hp (x : HexVertex) : 0 ≤ profile x :=
    (firstTreeCommonMarkedLeg_bounds D.weights ζ (2*radius) nodeExponent (2*a) hn hs).1 _
  obtain ⟨hleg,hmark⟩ := firstTreePatchConvolutionVector_spatial_budgets S D ζ radius
    nodeExponent (2*a) c hn (by positivity) han ha₁ hc hs site hinj root
  have hpos (j) := firstTreePatchPlanarSlot_position P S hS j
  have hbound := firstTreePatchCumulant_marked_bound_of_budgets S D ζ radius nodeExponent a
    (2*Real.exp 1*c) ha (by positivity) coefficient
    (firstTreePatchConvolutionVector S D ζ radius c site) Cg u₀ W B hgram
    (fun x : A => x.1) (firstTreePlanarInputGraph (fun v => rgPlanarPatternSupportFinset (P v)))
    (firstTreeRGPlanarInputs_within P) slot (firstTreePatchPlanarSlot_owner P S hS)
    position hpos (fun j => (colour j,firstTreeOutputCoordinate site j)) root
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
  have hprod : 0 ≤ ∏ v, firstTreePaddedPatchEnvelope (S v) D ζ radius nodeExponent
      (2*Real.exp 1*c) (coefficient v) W B := by
    apply Finset.prod_nonneg
    intro v hv
    exact firstTreePaddedPatchEnvelope_nonneg _ _ _ _ _ _ (by positivity) _ _ _
  apply mul_le_mul
  · apply mul_le_mul_of_nonneg_left _ hprod
    have he := firstTreeRGPlanarInputs_weight_absorbed P a (12*a) ha le_rfl
    simpa only [mul_assoc] using he
  · exact firstTreePatchPlanarSlot_sum_le P S hS profile hp
  · exact Finset.sum_nonneg (fun j _ => hp _)
  · positivity

end TiltedIsing.Impl.RG
