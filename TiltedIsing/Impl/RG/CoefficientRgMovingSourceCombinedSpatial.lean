-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceInputSpatial
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceOutputSpatial
public import TiltedIsing.Impl.RG.FirstStepFamilyMixed
public import TiltedIsing.Impl.RG.BulkFirstStepMarkedRootGeometry
import Mathlib.Tactic

/-! # Both physical roots of the moving combined source cumulant

See the proof of Theorem 5.13 [`thm:bulk-first-step`]; Lemma 5.27 [`lem:moving-first-integration`]. Input roots use the original physical
locations of the marks. Output roots use the moving external profile.
The selected-patch transform preserves the magnitude of the signed
combined coefficient.
-/

@[expose] public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann Lozenge Dimers

variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- Spatial comparison retains the actual mixed Berezin coefficient. -/
theorem firstStepFamilyCombinedCumulant_source_input_bound
    {P : Type*} (input : P → FirstSourceCombinedInput)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (a c : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ C.externalExponent)
    (han : 2*a ≤ C.externalExponent) (ha₁ : 2*a ≤ 1) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight C.externalExponent z*
      ‖D.externalKernel member z‖))
    {d r : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (colour : Fin (2*d) → Fin 4)
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u₀ W B)
    (p : Fin (r+1) → P) (coefficient : P → ℂ)
    (marks : Finset FieldOccurrence)
    (hm : marks ⊆ Finset.univ.biUnion (fun v =>
      (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input (p v)))).image firstTreePlanarOccurrence))
    (hdet : ∀ v, coefficient (p v) ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T (input (p v))).2.2 D.weights).det ≠ 0) :
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal (
      ‖(monomialBasis d).coord U (firstStepFamilySourceCombinedCumulant L T D member c site (input ∘ p) (coefficient ∘ p))‖ *
        Real.exp (a*anchoredTreeLength (marks ∪ U.image
          (fun j => (colour j,firstTreeOutputCoordinate site j)))))) ≤
      firstTreePatternTupleWeight
        (fun p : P =>
          (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image firstTreePatchVertexEquiv)
        (firstStepFamilySourceCombinedSpatialActivity input L T D member a c coefficient W B)
        (firstStepFamilyEndpointEdges D (2*a)) p := by
  simp_rw [firstStepFamilySourceCombinedCumulant_coordinate_norm L T D member c site (input ∘ p) (coefficient ∘ p) hdet]
  let E := fun v => firstStepFamilyPaddedPatchEnvelope D member (firstSourceCombinedData L T (input (p v))).2.2
    (2*Real.exp 1*c)
      (coefficient (p v)) W B
  let size := fun v => (rgPlanarPatternSize (firstSourceCombinedPattern (input (p v))) : ℝ)
  have hbound := firstStepFamilyPlanarPatchCumulant_source_input_bound (fun v => firstSourceCombinedPattern (input (p v)))
    (fun v => (firstSourceCombinedData L T (input (p v))).2.2)
    (fun v => firstSourceCombinedPattern_support L T (input (p v))) D member a c
    ha hn han ha₁ hc hs (coefficient ∘ p)
    site hinj colour Cg u₀ W B marks hm hgram
  change _ ≤ ENNReal.ofReal ((∏ v, E v)*Real.exp (12*a*∑ v, size v))*_ at hbound
  apply hbound.trans_eq
  rw [← firstTree_geometric_product E size a]
  have hE (v) : 0 ≤ E v := firstStepFamilyPaddedPatchEnvelope_nonneg D member _ _
    (by positivity) _ _ _
  rw [ENNReal.ofReal_prod_of_nonneg
    (fun v _ => mul_nonneg (hE v) (Real.exp_pos _).le)]
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  simp only [← Finset.mul_sum]
  rfl

/-- Spatial comparison retains the actual mixed Berezin coefficient. -/
theorem firstStepFamilyCombinedCumulant_source_output_bound
    {P : Type*} (input : P → FirstSourceCombinedInput)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (a c : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ C.externalExponent)
    (han : 2*a ≤ C.externalExponent) (ha₁ : 2*a ≤ 1) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight C.externalExponent z*
      ‖D.externalKernel member z‖))
    {d r : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (colour : Fin (2*d) → Fin 4) (root : Fin (2*d))
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u₀ W B)
    (p : Fin (r+1) → P) (coefficient : P → ℂ)
    (marks : Finset FieldOccurrence)
    (hm : marks ⊆ Finset.univ.biUnion (fun v =>
      (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input (p v)))).image firstTreePlanarOccurrence))
    (hdet : ∀ v, coefficient (p v) ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T (input (p v))).2.2 D.weights).det ≠ 0) :
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal (if root ∈ U then
      ‖(monomialBasis d).coord U (firstStepFamilySourceCombinedCumulant L T D member c site (input ∘ p) (coefficient ∘ p))‖ *
        Real.exp (a*anchoredTreeLength (marks ∪ U.image
          (fun j => (colour j,firstTreeOutputCoordinate site j)))) else 0)) ≤
      firstTreePatternTupleWeight
        (fun p : P =>
          (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image firstTreePatchVertexEquiv)
        (firstStepFamilySourceCombinedSpatialActivity input L T D member a c coefficient W B)
        (firstStepFamilyEndpointEdges D (2*a)) p *
        (2*∑ v, ∑ x ∈ (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input (p v)))).image firstTreePatchVertexEquiv,
          firstStepFamilyCommonRootLeg D.weights (D.externalKernel member) C.externalExponent (2*a)
            (colour root,firstTreeOutputCoordinate site root) x) := by
  simp_rw [firstStepFamilySourceCombinedCumulant_coordinate_norm L T D member c site (input ∘ p) (coefficient ∘ p) hdet]
  let E := fun v => firstStepFamilyPaddedPatchEnvelope D member (firstSourceCombinedData L T (input (p v))).2.2
    (2*Real.exp 1*c)
      (coefficient (p v)) W B
  let size := fun v => (rgPlanarPatternSize (firstSourceCombinedPattern (input (p v))) : ℝ)
  let f := fun x : HexVertex => firstStepFamilyCommonMarkedLeg D.weights (D.externalKernel member)
    C.externalExponent (2*a) (x.1-firstTreeOutputCoordinate site root)
  have hE (v) : 0 ≤ E v := firstStepFamilyPaddedPatchEnvelope_nonneg D member _ _
    (by positivity) _ _ _
  have hf (x) : 0 ≤ f x :=
    (firstStepFamilyCommonMarkedLeg_bounds D.weights (D.externalKernel member) C.externalExponent (2*a) hn hs).1 _
  have hbound := firstStepFamilyPlanarPatchCumulant_source_output_bound (fun v => firstSourceCombinedPattern (input (p v)))
    (fun v => (firstSourceCombinedData L T (input (p v))).2.2)
    (fun v => firstSourceCombinedPattern_support L T (input (p v))) D member a c
    ha hn han ha₁ hc hs (coefficient ∘ p)
    site hinj colour root Cg u₀ W B marks hm hgram
  change _ ≤ ENNReal.ofReal ((∏ v, E v)*Real.exp (12*a*∑ v, size v)*
    (2*∑ v, ∑ x ∈ (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input (p v)))).image firstTreePatchVertexEquiv,
      f x))*_ at hbound
  apply hbound.trans_eq
  rw [← firstTree_geometric_product E size a]
  have hg : 0 ≤ ∏ v, E v*Real.exp (12*a*size v) :=
    Finset.prod_nonneg (fun v _ => mul_nonneg (hE v) (Real.exp_pos _).le)
  rw [ENNReal.ofReal_mul hg,ENNReal.ofReal_prod_of_nonneg
    (fun v _ => mul_nonneg (hE v) (Real.exp_pos _).le)]
  have hmarks : ENNReal.ofReal
      (2*∑ v, ∑ x ∈ (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input (p v)))).image firstTreePatchVertexEquiv,
        f x) =
      2*∑ v, ∑ x ∈ (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input (p v)))).image firstTreePatchVertexEquiv,
        firstStepFamilyCommonRootLeg D.weights (D.externalKernel member) C.externalExponent (2*a)
          (colour root,firstTreeOutputCoordinate site root) x := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num only [ENNReal.ofReal_ofNat]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => Finset.sum_nonneg (fun x _ => hf x))]
    apply Finset.sum_congr rfl
    intro v hv
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => hf x)]
    rfl
  rw [hmarks]
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  simp only [← Finset.mul_sum]
  dsimp only [firstStepFamilySourceCombinedSpatialActivity,E,size]
  ring

/-- Spatial comparison retains the actual mixed Berezin coefficient. -/
theorem firstStepFamilyCombinedCumulant_source_root_bound
    {P : Type*} (input : P → FirstSourceCombinedInput)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (a c : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ C.externalExponent)
    (han : 2*a ≤ C.externalExponent) (ha₁ : 2*a ≤ 1) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight C.externalExponent z*
      ‖D.externalKernel member z‖))
    {d r : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (colour : Fin (2*d) → Fin 4) (root : FieldOccurrence)
    (hout : Function.Injective (fun j => (colour j,firstTreeOutputCoordinate site j)))
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u₀ W B)
    (p : Fin (r+1) → P) (coefficient : P → ℂ)
    (marks : Finset FieldOccurrence)
    (hm : marks ⊆ Finset.univ.biUnion (fun v =>
      (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input (p v)))).image firstTreePlanarOccurrence))
    (hdet : ∀ v, coefficient (p v) ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T (input (p v))).2.2 D.weights).det ≠ 0) :
    (∑ U : Finset (Fin (2*d)), if root ∈ marks ∪ U.image
      (fun j => (colour j,firstTreeOutputCoordinate site j)) then ENNReal.ofReal
      (‖(monomialBasis d).coord U (firstStepFamilySourceCombinedCumulant L T D member c site
        (input ∘ p) (coefficient ∘ p))‖ *
        Real.exp (a*anchoredTreeLength (marks ∪ U.image
          (fun j => (colour j,firstTreeOutputCoordinate site j))))) else 0) ≤
      firstTreePatternTupleWeight
        (fun p : P =>
          (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image firstTreePatchVertexEquiv)
        (firstStepFamilySourceCombinedSpatialActivity input L T D member a c coefficient W B)
        (firstStepFamilyEndpointEdges D (2*a)) p *
        ((if root ∈ firstBulkTupleLocations (input ∘ p) then 1 else 0) +
          2*∑ v, ∑ x ∈ (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input (p v)))).image firstTreePatchVertexEquiv,
            firstStepFamilyCommonRootLeg D.weights (D.externalKernel member) C.externalExponent (2*a) root x) := by
  let weight := firstTreePatternTupleWeight
    (fun p : P => (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image
      firstTreePatchVertexEquiv)
    (firstStepFamilySourceCombinedSpatialActivity input L T D member a c coefficient W B)
    (firstStepFamilyEndpointEdges D (2*a)) p
  let output := fun j => (colour j,firstTreeOutputCoordinate site j)
  let profile := 2*∑ v, ∑ x ∈
    (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input (p v)))).image firstTreePatchVertexEquiv,
    firstStepFamilyCommonRootLeg D.weights (D.externalKernel member) C.externalExponent (2*a) root x
  by_cases hx : root ∈ firstBulkTupleLocations (input ∘ p)
  · apply le_trans _ (show weight ≤ weight*((if root ∈ firstBulkTupleLocations (input ∘ p)
        then 1 else 0)+profile) by simp only [hx,ite_true]; exact le_mul_of_one_le_right bot_le (by simp))
    have hi := firstStepFamilyCombinedCumulant_source_input_bound input L T D member a c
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
      have hbound := firstStepFamilyCombinedCumulant_source_output_bound input L T D member a c
        ha hn han ha₁ hc hs site hinj colour j Cg u₀ W B hgram p coefficient marks hm hdet
      simpa only [apply_ite,ENNReal.ofReal_zero,← hj] using hbound
    · have hz (U : Finset (Fin (2*d))) : root ∉ marks ∪ U.image output := by
        simp only [Finset.mem_union,not_or]
        exact ⟨hxm,fun h => ho (by obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h; exact ⟨j,hj⟩)⟩
      dsimp only [output] at hz
      simp only [hz,ite_false,Finset.sum_const_zero]
      exact bot_le

end TiltedIsing.Impl.RG
