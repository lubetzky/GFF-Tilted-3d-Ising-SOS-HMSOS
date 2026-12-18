-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCanonicalCumulants
import Mathlib.Tactic

/-! # Output-rooted summation of the actual canonical cumulant series

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The series contains the actual complex Berezin
coefficients of every canonical thin/fat input tuple, with precisely
its logarithmic factorial. The helper theorem transfers a rooted bound
on the actual node envelopes to this complex series.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

/-- Spatial norm of a finite exterior polynomial rooted at a prescribed
output occurrence. All exterior monomials retain their original labels. -/
noncomputable def firstTreeMarkedPolynomialNorm {d : ℕ} (X : Algebra d)
    (output : Fin (2*d) → FieldOccurrence) (a : ℝ) (root : Fin (2*d)) : ℝ≥0∞ :=
  ∑ U : Finset (Fin (2*d)), ENNReal.ofReal (if root ∈ U then
    ‖(monomialBasis d).coord U X‖ *
      Real.exp (a*anchoredTreeLength (U.image output)) else 0)

/-- Exact factorial scaling of the spatially weighted marked norm. -/
theorem firstTreeMarkedPolynomialNorm_factorial {d : ℕ} (X : Algebra d)
    (output : Fin (2*d) → FieldOccurrence) (a : ℝ) (root : Fin (2*d)) (r : ℕ) :
    firstTreeMarkedPolynomialNorm (((((r+1).factorial : ℂ))⁻¹) • X) output a root =
      firstTreeMarkedPolynomialNorm X output a root / ((r+1).factorial : ℝ≥0∞) := by
  unfold firstTreeMarkedPolynomialNorm
  simp only [map_smul,norm_smul,norm_inv,Complex.norm_natCast]
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro U hU
  by_cases hr : root ∈ U
  · simp only [hr,ite_true]
    rw [← ENNReal.ofReal_natCast ((r+1).factorial),
      ← ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < (r+1).factorial by positivity),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤
        ‖(monomialBasis d).coord U X‖*Real.exp (a*anchoredTreeLength (U.image output)))]
    congr 1
    ring
  · simp [hr]

/-- The actual canonical logarithmic cumulant summand, on the whole
original thin/fat tuple carrier. -/
noncomputable def firstTreeCanonicalSeriesTerm
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) : Algebra d :=
  (((i.1+1).factorial : ℂ))⁻¹ •
    firstTreeCanonicalCumulant Q L T D twist ζ radius c site i.2

/-- A uniform rooted bound for the actual canonical node envelopes
sums ALL actual connected coefficients at a fixed output root, with
the same spatial weight and no volume factor. This conditional helper
does not assert the yet-needed parameter discharge of its criterion. -/
theorem firstTreeCanonicalSeries_marked_bound_of_rooted_bound
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ)
    (radius nodeExponent a c : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ nodeExponent)
    (han : 2*a ≤ nodeExponent) (ha₁ : 2*a ≤ 1) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight nodeExponent z*
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 z‖))
    {d : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (colour : Fin (2*d) → Fin 4) (root : Fin (2*d))
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u₀ W B)
    (δ : ℝ≥0∞)
    (hrooted : ∀ x, firstTreePatternSeries
      (fun p : FirstTreeCanonicalInput =>
        (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
      (firstTreeCanonicalNodeActivity Q L T D twist ζ radius nodeExponent a c W B)
      (firstTreeFastEndpointEdges D (2*a)) x ≤ δ) :
    (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
      firstTreeMarkedPolynomialNorm
        (firstTreeCanonicalSeriesTerm Q L T D twist ζ radius c site i)
        (fun j => (colour j,firstTreeOutputCoordinate site j)) a root) ≤
      2*(δ*(18*ENNReal.ofReal (Real.exp (2*a)))) := by
  let support := fun p : FirstTreeCanonicalInput =>
    (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv
  let activity := firstTreeCanonicalNodeActivity Q L T D twist ζ radius nodeExponent a c W B
  let k := firstTreeFastEndpointEdges D (2*a)
  let mark := firstTreeCommonRootLeg D.weights ζ (2*radius) nodeExponent (2*a)
    (colour root,firstTreeOutputCoordinate site root)
  let markedWeight := fun {r : ℕ} (p : Fin (r+1) → FirstTreeCanonicalInput) =>
    firstTreePatternTupleWeight support activity k p * ∑ v, ∑ x ∈ support (p v), mark x
  have hfinite (r : ℕ) (p : Fin (r+1) → FirstTreeCanonicalInput) :
      firstTreeMarkedPolynomialNorm
        (firstTreeCanonicalSeriesTerm Q L T D twist ζ radius c site ⟨r,p⟩)
        (fun j => (colour j,firstTreeOutputCoordinate site j)) a root ≤
      2*(markedWeight p / ((r+1).factorial : ℝ≥0∞)) := by
    rw [firstTreeCanonicalSeriesTerm,firstTreeMarkedPolynomialNorm_factorial]
    have hb := firstTreeCanonicalCumulant_spatial_bound Q L T D twist ζ radius nodeExponent a c
      ha hn han ha₁ hc hs site hinj colour root Cg u₀ W B hgram p
    apply (ENNReal.div_le_div_right hb _).trans_eq
    dsimp only [markedWeight,support,activity,k,mark]
    simp only [div_eq_mul_inv]
    ring
  rw [ENNReal.tsum_sigma']
  calc
    _ ≤ ∑' r : ℕ, ∑' p : Fin (r+1) → FirstTreeCanonicalInput,
        2*(markedWeight p / ((r+1).factorial : ℝ≥0∞)) := by
      apply ENNReal.tsum_le_tsum
      intro r
      exact ENNReal.tsum_le_tsum (hfinite r)
    _ = 2*(∑' r : ℕ, (∑' p : Fin (r+1) → FirstTreeCanonicalInput, markedWeight p) /
        ((r+1).factorial : ℝ≥0∞)) := by
      simp_rw [ENNReal.tsum_mul_left,div_eq_mul_inv,ENNReal.tsum_mul_right]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (firstTreeCommonOutputRootSeries_bound support activity k
        (firstTreeFastEndpointEdges_symm D (2*a)) D.weights ζ (2*radius)
        nodeExponent (2*a) hn hs _ δ hrooted) bot_le

end TiltedIsing.Impl.RG
