-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepMarkedRootGeometry
public import TiltedIsing.Impl.RG.FirstSourcesSpatialCumulants
public import TiltedIsing.Impl.RG.FirstTreesCanonicalCumulants
import Mathlib.Tactic

/-! # Spatial marked-tree comparison for actual mixed source cumulants

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. Interaction and pure-source vertices are treated in the
same Gaussian cumulant, using their actual physical connected supports.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- Spatial comparison retains the actual mixed Berezin coefficient. -/
theorem firstBulkCombinedCumulant_source_root_bound
    {P : Type*} (input : P → FirstSourceCombinedInput)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ)
    (radius nodeExponent a c : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ nodeExponent)
    (han : 2*a ≤ nodeExponent) (ha₁ : 2*a ≤ 1) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight nodeExponent z*
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 z‖))
    {d r : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (colour : Fin (2*d) → Fin 4) (root : FieldOccurrence)
    (hout : Function.Injective (fun j => (colour j,firstTreeOutputCoordinate site j)))
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u₀ W B)
    (p : Fin (r+1) → P) (coefficient : P → ℂ)
    (marks : Finset FieldOccurrence)
    (hm : marks ⊆ Finset.univ.biUnion (fun v =>
      (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input (p v)))).image firstTreePlanarOccurrence))
    (hdet : ∀ v, coefficient (p v) ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T (input (p v))).2.2 D.weights).det ≠ 0) :
    (∑ U : Finset (Fin (2*d)), if root ∈ marks ∪ U.image
      (fun j => (colour j,firstTreeOutputCoordinate site j)) then ENNReal.ofReal
      (‖(monomialBasis d).coord U (firstSourceCombinedCumulant L T D ζ radius c site
        (input ∘ p) (coefficient ∘ p))‖ *
        Real.exp (a*anchoredTreeLength (marks ∪ U.image
          (fun j => (colour j,firstTreeOutputCoordinate site j))))) else 0) ≤
      firstTreePatternTupleWeight
        (fun p : P =>
          (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image firstTreePatchVertexEquiv)
        (firstSourceCombinedSpatialActivity input L T D ζ radius nodeExponent a c coefficient W B)
        (firstTreeFastEndpointEdges D (2*a)) p *
        ((if root ∈ firstBulkTupleLocations (input ∘ p) then 1 else 0) +
          2*∑ v, ∑ x ∈ (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input (p v)))).image firstTreePatchVertexEquiv,
            firstTreeCommonRootLeg D.weights ζ (2*radius) nodeExponent (2*a) root x) := by
  let weight := firstTreePatternTupleWeight
    (fun p : P => (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image
      firstTreePatchVertexEquiv)
    (firstSourceCombinedSpatialActivity input L T D ζ radius nodeExponent a c coefficient W B)
    (firstTreeFastEndpointEdges D (2*a)) p
  let output := fun j => (colour j,firstTreeOutputCoordinate site j)
  let profile := 2*∑ v, ∑ x ∈
    (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input (p v)))).image firstTreePatchVertexEquiv,
    firstTreeCommonRootLeg D.weights ζ (2*radius) nodeExponent (2*a) root x
  by_cases hx : root ∈ firstBulkTupleLocations (input ∘ p)
  · apply le_trans _ (show weight ≤ weight*((if root ∈ firstBulkTupleLocations (input ∘ p)
        then 1 else 0)+profile) by simp only [hx,ite_true]; exact le_mul_of_one_le_right bot_le (by simp))
    have hi := firstBulkCombinedCumulant_source_input_bound input L T D ζ radius nodeExponent a c
      ha hn han ha₁ hc hs site hinj colour Cg u₀ W B hgram p coefficient marks hm hdet
    apply le_trans _ hi
    apply Finset.sum_le_sum
    intro U hU
    split_ifs <;> first | exact le_rfl | exact bot_le
  · have hxm : root ∉ marks := fun hr => hx (hm hr)
    by_cases ho : ∃ j, output j = root
    · obtain ⟨j,hj⟩ := ho
      have hmem (U : Finset (Fin (2*d))) : root ∈ marks ∪ U.image output ↔ j ∈ U := by
        simp only [Finset.mem_union,hxm,false_or]
        rw [← hj,Finset.mem_image]
        exact ⟨fun ⟨k,hk,he⟩ => hout he ▸ hk,fun h => ⟨j,h,rfl⟩⟩
      dsimp only [output] at hmem hj
      simp_rw [hmem]
      simp only [hx,ite_false,zero_add]
      have hbound := firstBulkCombinedCumulant_source_output_bound input L T D ζ radius nodeExponent a c
        ha hn han ha₁ hc hs site hinj colour j Cg u₀ W B hgram p coefficient marks hm hdet
      simpa only [apply_ite,ENNReal.ofReal_zero,← hj] using hbound
    · have hz (U : Finset (Fin (2*d))) : root ∉ marks ∪ U.image output := by
        simp only [Finset.mem_union,not_or]
        exact ⟨hxm,fun h => ho (by obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h; exact ⟨j,hj⟩)⟩
      dsimp only [output] at hz
      simp only [hz,ite_false,Finset.sum_const_zero]
      exact bot_le

end TiltedIsing.Impl.RG
