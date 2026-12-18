-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesSpatialCumulants
public import TiltedIsing.Impl.RG.FirstTreesCanonicalSeries
public import TiltedIsing.Impl.RG.FirstTreesMarkedConvergence
public import TiltedIsing.Impl.RG.FirstSourcesCombinedSeries
import Mathlib.Tactic

/-! # Summing spatially marked actual mixed source coefficients

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. This internal comparison has the paid spatial criterion
as a premise; its later canonical discharge is a separate proof step.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- Actual mixed logarithmic summand before external coefficient extraction,
with the source factorial and the original Berezin cumulant. -/
noncomputable def firstSourceCombinedSeriesTerm {P : Type*}
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex P) : Algebra d :=
  (((i.1+1).factorial : ℂ))⁻¹ •
    firstSourceCombinedCumulant L T D ζ radius c site (input ∘ i.2) (coefficient ∘ i.2)

/-- Coefficient extraction agrees exactly with the previously defined
physical mixed logarithmic coefficient, including its phase and factorial. -/
theorem firstSourceCombinedSeriesTerm_coordinate {P : Type*}
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex P) (U : Finset (Fin (2*d))) :
    (monomialBasis d).coord U
      (firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c site i) =
      firstSourceCombinedLogCoefficient L T D ζ radius c site input coefficient i U := by
  simp only [firstSourceCombinedSeriesTerm,firstSourceCombinedLogCoefficient,
    map_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]

/-- The marked mixed series is controlled by its input-rooted paid tree sum. -/
theorem firstSourceCombinedSeries_marked_bound_of_rooted_bound
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ)
    (radius nodeExponent a c : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ nodeExponent)
    (han : 2*a ≤ nodeExponent) (ha₁ : 2*a ≤ 1) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight nodeExponent z*
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 z‖))
    {d : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (colour : Fin (2*d) → Fin 4) (root : Fin (2*d))
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u₀ W B)
    (hdet : ∀ p, coefficient p ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T (input p)).2.2 D.weights).det ≠ 0)
    (δ : ℝ≥0∞)
    (hrooted : ∀ x, firstTreePatternSeries
      (fun p : P =>
        (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image firstTreePatchVertexEquiv)
      (firstSourceCombinedSpatialActivity input L T D ζ radius nodeExponent a c coefficient W B)
      (firstTreeFastEndpointEdges D (2*a)) x ≤ δ) :
    (∑' i : FirstTreeInputTupleIndex P,
      firstTreeMarkedPolynomialNorm
        (firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c site i)
        (fun j => (colour j,firstTreeOutputCoordinate site j)) a root) ≤
      2*(δ*(18*ENNReal.ofReal (Real.exp (2*a)))) := by
  let support := fun p : P =>
    (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image firstTreePatchVertexEquiv
  let activity := firstSourceCombinedSpatialActivity input L T D ζ radius nodeExponent a c coefficient W B
  let k := firstTreeFastEndpointEdges D (2*a)
  let mark := firstTreeCommonRootLeg D.weights ζ (2*radius) nodeExponent (2*a)
    (colour root,firstTreeOutputCoordinate site root)
  let markedWeight := fun {r : ℕ} (p : Fin (r+1) → P) =>
    firstTreePatternTupleWeight support activity k p * ∑ v, ∑ x ∈ support (p v), mark x
  have hfinite (r : ℕ) (p : Fin (r+1) → P) :
      firstTreeMarkedPolynomialNorm
        (firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c site ⟨r,p⟩)
        (fun j => (colour j,firstTreeOutputCoordinate site j)) a root ≤
      2*(markedWeight p / ((r+1).factorial : ℝ≥0∞)) := by
    rw [firstSourceCombinedSeriesTerm,firstTreeMarkedPolynomialNorm_factorial]
    have hb := firstSourceCombinedCumulant_spatial_bound input L T D ζ radius nodeExponent a c
      ha hn han ha₁ hc hs site hinj colour root Cg u₀ W B hgram p coefficient (fun v => hdet (p v))
    apply (ENNReal.div_le_div_right hb _).trans_eq
    dsimp only [markedWeight,support,activity,k,mark]
    simp only [div_eq_mul_inv]
    ring
  rw [ENNReal.tsum_sigma']
  calc
    _ ≤ ∑' r : ℕ, ∑' p : Fin (r+1) → P,
        2*(markedWeight p / ((r+1).factorial : ℝ≥0∞)) := by
      apply ENNReal.tsum_le_tsum
      intro r
      exact ENNReal.tsum_le_tsum (hfinite r)
    _ = 2*(∑' r : ℕ, (∑' p : Fin (r+1) → P, markedWeight p) /
        ((r+1).factorial : ℝ≥0∞)) := by
      simp_rw [ENNReal.tsum_mul_left,div_eq_mul_inv,ENNReal.tsum_mul_right]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (firstTreeCommonOutputRootSeries_bound support activity k
        (firstTreeFastEndpointEdges_symm D (2*a)) D.weights ζ (2*radius)
        nodeExponent (2*a) hn hs _ δ hrooted) bot_le

/-- Every nonempty physical external coefficient of the actual mixed
series is absolutely summable whenever its spatial marked norm is finite.
This is an internal conditional helper, not the source node. -/
theorem firstSourceCombinedLogCoefficient_summable_of_marked {P : Type*}
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (output : Fin (2*d) → FieldOccurrence) (a : ℝ) (root : Fin (2*d))
    (hfinite : (∑' i : FirstTreeInputTupleIndex P,
      firstTreeMarkedPolynomialNorm
        (firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c site i)
        output a root) ≠ ∞)
    (U : Finset (Fin (2*d))) (hr : root ∈ U) :
    Summable (fun i : FirstTreeInputTupleIndex P =>
      ‖firstSourceCombinedLogCoefficient L T D ζ radius c site input coefficient i U‖) ∧
    Summable (fun i : FirstTreeInputTupleIndex P =>
      firstSourceCombinedLogCoefficient L T D ζ radius c site input coefficient i U) := by
  simpa only [firstSourceCombinedSeriesTerm_coordinate] using
    firstTreeMarkedCoefficient_summable_of_norm_ne_top
      (fun i => firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c site i)
      output a root hfinite U hr

end TiltedIsing.Impl.RG
