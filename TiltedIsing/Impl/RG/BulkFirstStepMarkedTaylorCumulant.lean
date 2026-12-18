-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepMarkedPolynomial
public import TiltedIsing.Impl.RG.FirstSourcesSpatialSeries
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

/-- Every actual tuple has a source-rooted absolute Taylor bound with
its original selected-patch spatial tree weight and exact factorial. -/
theorem firstBulkTupleTaylorPolynomial_bound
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
    (hdet : ∀ v, coefficient (p v) ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T (input (p v))).2.2 D.weights).det ≠ 0) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (∑' m : FirstBulkSourceMultiIndex, ENNReal.ofReal (ρ^firstBulkSourceDegree m) *
      firstBulkMarkedPolynomialNorm
        ((firstBulkTupleTaylorCoefficient (input ∘ p) m : ℂ) •
          firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c site ⟨r,p⟩)
        (fun j => (colour j,firstTreeOutputCoordinate site j))
        (m.support.biUnion firstBulkSourceEdgeOccurrences) a root) ≤
      firstTreePatternTupleWeight
        (fun p : P =>
          (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image firstTreePatchVertexEquiv)
        (firstSourceCombinedSpatialActivity input L T D ζ radius nodeExponent a c
          (fun p => (firstSourceInputMajorant ρ (input p) : ℂ)*coefficient p) W B)
        (firstTreeFastEndpointEdges D (2*a)) p *
        ((if root ∈ firstBulkTupleLocations (input ∘ p) then 1 else 0) +
          2*∑ v, ∑ x ∈ (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input (p v)))).image firstTreePatchVertexEquiv,
            firstTreeCommonRootLeg D.weights ζ (2*radius) nodeExponent (2*a) root x) /
          ((r+1).factorial : ℝ≥0∞) := by
  let support := fun p : P =>
    (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image firstTreePatchVertexEquiv
  let activity := firstSourceCombinedSpatialActivity input L T D ζ radius nodeExponent a c coefficient W B
  let k := firstTreeFastEndpointEdges D (2*a)
  let profile : ℝ≥0∞ := (if root ∈ firstBulkTupleLocations (input ∘ p) then 1 else 0) +
    2*∑ v, ∑ x ∈ support (p v),
      firstTreeCommonRootLeg D.weights ζ (2*radius) nodeExponent (2*a) root x
  have hbound := firstBulkMarkedPolynomialNorm_taylor_bound
    (firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c site ⟨r,p⟩)
    (fun j => (colour j,firstTreeOutputCoordinate site j))
    (fun m : FirstBulkSourceMultiIndex => m.support.biUnion firstBulkSourceEdgeOccurrences)
    a root (firstBulkTupleTaylorCoefficient (input ∘ p))
    (fun m => ρ^firstBulkSourceDegree m)
    (fun m => firstBulkTaylorCoefficient_nonneg _ _ _) (fun m => pow_nonneg hρ _)
    (firstTreePatternTupleWeight support activity k p*profile/((r+1).factorial : ℝ≥0∞)) (by
      intro m hm
      rw [firstSourceCombinedSeriesTerm,firstBulkMarkedPolynomialNorm_factorial]
      apply ENNReal.div_le_div_right
      exact firstBulkCombinedCumulant_source_root_bound input L T D ζ radius nodeExponent a c
        ha hn han ha₁ hc hs site hinj colour root hout Cg u₀ W B hgram p coefficient
        (m.support.biUnion firstBulkSourceEdgeOccurrences)
        (firstBulkTupleTaylorCoefficient_marks (input ∘ p) m hm) hdet)
  apply hbound.trans_eq
  rw [div_eq_mul_inv,← mul_assoc,← mul_assoc,← ENNReal.tsum_mul_right]
  rw [firstBulkSpatialTupleTaylor_hasSum input L T D ζ radius nodeExponent a c coefficient W B p ρ hρ k]
  rfl

end TiltedIsing.Impl.RG
