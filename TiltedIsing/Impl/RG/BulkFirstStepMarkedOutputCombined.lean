-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepMarkedInputPlanar
public import TiltedIsing.Impl.RG.BulkFirstStepMarkedOutputPlanar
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
theorem firstBulkCombinedCumulant_source_output_bound
    {P : Type*} (input : P → FirstSourceCombinedInput)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ)
    (radius nodeExponent a c : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ nodeExponent)
    (han : 2*a ≤ nodeExponent) (ha₁ : 2*a ≤ 1) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight nodeExponent z*
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 z‖))
    {d r : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (colour : Fin (2*d) → Fin 4) (root : Fin (2*d))
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u₀ W B)
    (p : Fin (r+1) → P) (coefficient : P → ℂ)
    (marks : Finset FieldOccurrence)
    (hm : marks ⊆ Finset.univ.biUnion (fun v =>
      (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input (p v)))).image firstTreePlanarOccurrence))
    (hdet : ∀ v, coefficient (p v) ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T (input (p v))).2.2 D.weights).det ≠ 0) :
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal (if root ∈ U then
      ‖(monomialBasis d).coord U (firstSourceCombinedCumulant L T D ζ radius c site (input ∘ p) (coefficient ∘ p))‖ *
        Real.exp (a*anchoredTreeLength (marks ∪ U.image
          (fun j => (colour j,firstTreeOutputCoordinate site j)))) else 0)) ≤
      firstTreePatternTupleWeight
        (fun p : P =>
          (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image firstTreePatchVertexEquiv)
        (firstSourceCombinedSpatialActivity input L T D ζ radius nodeExponent a c coefficient W B)
        (firstTreeFastEndpointEdges D (2*a)) p *
        (2*∑ v, ∑ x ∈ (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input (p v)))).image firstTreePatchVertexEquiv,
          firstTreeCommonRootLeg D.weights ζ (2*radius) nodeExponent (2*a)
            (colour root,firstTreeOutputCoordinate site root) x) := by
  simp_rw [firstSourceCombinedCumulant_coordinate_norm L T D ζ radius c site (input ∘ p) (coefficient ∘ p) hdet]
  let E := fun v => firstTreePaddedPatchEnvelope (firstSourceCombinedData L T (input (p v))).2.2
    D ζ radius nodeExponent (2*Real.exp 1*c)
      (coefficient (p v)) W B
  let size := fun v => (rgPlanarPatternSize (firstSourceCombinedPattern (input (p v))) : ℝ)
  let f := fun x : HexVertex => firstTreeCommonMarkedLeg D.weights ζ (2*radius)
    nodeExponent (2*a) (x.1-firstTreeOutputCoordinate site root)
  have hE (v) : 0 ≤ E v := firstTreePaddedPatchEnvelope_nonneg _ _ _ _ _ _
    (by positivity) _ _ _
  have hf (x) : 0 ≤ f x :=
    (firstTreeCommonMarkedLeg_bounds D.weights ζ (2*radius) nodeExponent (2*a) hn hs).1 _
  have hbound := firstBulkPlanarPatchCumulant_source_output_bound (fun v => firstSourceCombinedPattern (input (p v)))
    (fun v => (firstSourceCombinedData L T (input (p v))).2.2)
    (fun v => firstSourceCombinedPattern_support L T (input (p v))) D ζ radius nodeExponent a c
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
        firstTreeCommonRootLeg D.weights ζ (2*radius) nodeExponent (2*a)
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
  dsimp only [firstSourceCombinedSpatialActivity,E,size]
  ring

end TiltedIsing.Impl.RG
