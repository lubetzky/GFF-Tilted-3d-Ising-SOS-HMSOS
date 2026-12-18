-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepMarkedTaylorCumulant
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

/-- Both kinds of source-location root are summable in the original
labelled cumulant expansion, before any complex cancellation. -/
theorem firstBulkTaylorSeries_bound_of_rooted
    {P : Type*} (input : P → FirstSourceCombinedInput)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ)
    (radius nodeExponent a c : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ nodeExponent)
    (han : 2*a ≤ nodeExponent) (ha₁ : 2*a ≤ 1) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight nodeExponent z*
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 z‖))
    {d : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (colour : Fin (2*d) → Fin 4) (root : FieldOccurrence)
    (hout : Function.Injective (fun j => (colour j,firstTreeOutputCoordinate site j)))
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u₀ W B)
    (coefficient : P → ℂ)
    (hdet : ∀ p, coefficient p ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T (input p)).2.2 D.weights).det ≠ 0)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (δ : ℝ≥0∞)
    (hrooted : ∀ x, firstTreePatternSeries
      (fun p => (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image
        firstTreePatchVertexEquiv)
      (firstSourceCombinedSpatialActivity input L T D ζ radius nodeExponent a c
        (fun p => (firstSourceInputMajorant ρ (input p) : ℂ)*coefficient p) W B)
      (firstTreeFastEndpointEdges D (2*a)) x ≤ δ) :
    (∑' i : FirstTreeInputTupleIndex P, ∑' m : FirstBulkSourceMultiIndex,
      ENNReal.ofReal (ρ^firstBulkSourceDegree m) *
      firstBulkMarkedPolynomialNorm
        ((firstBulkTupleTaylorCoefficient (input ∘ i.2) m : ℂ) •
          firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c site i)
        (fun j => (colour j,firstTreeOutputCoordinate site j))
        (m.support.biUnion firstBulkSourceEdgeOccurrences) a root) ≤
      δ*(1+36*ENNReal.ofReal (Real.exp (2*a))) := by
  let support := fun p : P =>
    (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image firstTreePatchVertexEquiv
  let activity := firstSourceCombinedSpatialActivity input L T D ζ radius nodeExponent a c
    (fun p => (firstSourceInputMajorant ρ (input p) : ℂ)*coefficient p) W B
  let k := firstTreeFastEndpointEdges D (2*a)
  let inputMark := fun {r : ℕ} (p : Fin (r+1) → P) =>
    if root ∈ firstBulkTupleLocations (input ∘ p) then (1 : ℝ≥0∞) else 0
  let outputMark := fun {r : ℕ} (p : Fin (r+1) → P) =>
    ∑ v, ∑ x ∈ support (p v),
      firstTreeCommonRootLeg D.weights ζ (2*radius) nodeExponent (2*a) root x
  let weight := fun {r : ℕ} (p : Fin (r+1) → P) => firstTreePatternTupleWeight support activity k p
  rw [ENNReal.tsum_sigma']
  calc
    _ ≤ ∑' r : ℕ, (∑' p : Fin (r+1) → P,
        weight p*(inputMark p+2*outputMark p))/((r+1).factorial : ℝ≥0∞) := by
      apply ENNReal.tsum_le_tsum
      intro r
      rw [div_eq_mul_inv,← ENNReal.tsum_mul_right]
      exact ENNReal.tsum_le_tsum (fun p => firstBulkTupleTaylorPolynomial_bound
        input L T D ζ radius nodeExponent a c ha hn han ha₁ hc hs site hinj colour root hout
        Cg u₀ W B hgram p coefficient (fun v => hdet _) ρ hρ)
    _ = (∑' r : ℕ, (∑' p : Fin (r+1) → P, weight p*inputMark p) /
        ((r+1).factorial : ℝ≥0∞)) +
        2*(∑' r : ℕ, (∑' p : Fin (r+1) → P, weight p*outputMark p) /
        ((r+1).factorial : ℝ≥0∞)) := by
      have he (r : ℕ) (p : Fin (r+1) → P) :
          weight p*(inputMark p+2*outputMark p) =
            weight p*inputMark p+2*(weight p*outputMark p) := by ring
      simp only [he,div_eq_mul_inv,add_mul,mul_assoc,ENNReal.tsum_add,ENNReal.tsum_mul_left]
    _ ≤ δ+2*(δ*(18*ENNReal.ofReal (Real.exp (2*a)))) := by
      apply add_le_add
      · exact firstBulkInputRootSeries_bound input activity k (firstTreeFastEndpointEdges_symm D (2*a))
          root δ hrooted
      · exact mul_le_mul_of_nonneg_left
          (firstTreeCommonOutputRootSeries_bound support activity k (firstTreeFastEndpointEdges_symm D (2*a))
            D.weights ζ (2*radius) nodeExponent (2*a) hn hs root δ hrooted) bot_le
    _ = _ := by ring

end TiltedIsing.Impl.RG
