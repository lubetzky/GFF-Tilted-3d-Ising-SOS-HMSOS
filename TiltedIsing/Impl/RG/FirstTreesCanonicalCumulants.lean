-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCanonicalFamily
public import TiltedIsing.Impl.RG.FirstTreesCanonicalPatchSpatial
public import TiltedIsing.Impl.RG.FirstTreesWindowCumulants
import Mathlib.Tactic

/-! # Actual canonical cumulants and their spatial tree comparison

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. All original thin and fat coefficients come from one
certificate; every fat input uses the canonical selected matrix. The
positive activity below is the norm of the actual padded envelope,
including precisely the internal geometric reserve.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

/-- Actual canonical connected Berezin polynomial at one ordered tuple.
The external vectors are the actual cutoff convolutions. -/
noncomputable def firstTreeCanonicalCumulant
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d : ℕ} (site : Fin d → ℤ × ℤ) {r : ℕ}
    (p : Fin (r+1) → FirstTreeCanonicalInput) : Algebra d :=
  firstTreePatchCumulant (fun v => (firstTreeCanonicalInputData L T (p v)).2.2) D
    (fun v => firstTreeCanonicalInputCoefficient Q D.weights twist (p v))
    (firstTreePatchConvolutionVector (fun v => (firstTreeCanonicalInputData L T (p v)).2.2)
      D ζ radius c site)

/-- The actual node envelope, with the linear geometric reserve paid
before the rooted-tree summation. It retains the determinant denominator. -/
noncomputable def firstTreeCanonicalNodeActivity
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius nodeExponent a c : ℝ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (p : FirstTreeCanonicalInput) : ℝ≥0∞ :=
  ENNReal.ofReal (firstTreePaddedPatchEnvelope (firstTreeCanonicalInputData L T p).2.2
    D ζ radius nodeExponent (2*Real.exp 1*c)
      (firstTreeCanonicalInputCoefficient Q D.weights twist p) W B *
        Real.exp (12*a*(rgPlanarPatternSize p.1 : ℝ)))

/-- Exact distribution of the geometric reserve over the original
input nodes; no order-dependent constant is introduced. -/
theorem firstTree_geometric_product {V : Type*} [Fintype V]
    (E size : V → ℝ) (a : ℝ) :
    (∏ v, E v*Real.exp (12*a*size v)) =
      (∏ v, E v)*Real.exp (12*a*∑ v, size v) := by
  rw [Finset.prod_mul_distrib,← Real.exp_sum,Finset.mul_sum]

/-- The actual canonical thin/fat cumulant is bounded by its full
labelled tree weight and the common output-root convolution. There are
no geometric, slot-placement or external-leg hypotheses. -/
theorem firstTreeCanonicalCumulant_spatial_bound
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ)
    (radius nodeExponent a c : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ nodeExponent)
    (han : 2*a ≤ nodeExponent) (ha₁ : 2*a ≤ 1) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight nodeExponent z*
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 z‖))
    {d r : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (colour : Fin (2*d) → Fin 4) (root : Fin (2*d))
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u₀ W B)
    (p : Fin (r+1) → FirstTreeCanonicalInput) :
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal (if root ∈ U then
      ‖(monomialBasis d).coord U (firstTreeCanonicalCumulant Q L T D twist ζ radius c site p)‖ *
        Real.exp (a*anchoredTreeLength (U.image
          (fun j => (colour j,firstTreeOutputCoordinate site j)))) else 0)) ≤
      firstTreePatternTupleWeight
        (fun p : FirstTreeCanonicalInput =>
          (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
        (firstTreeCanonicalNodeActivity Q L T D twist ζ radius nodeExponent a c W B)
        (firstTreeFastEndpointEdges D (2*a)) p *
        (2*∑ v, ∑ x ∈ (rgPlanarPatternSupportFinset (p v).1).image firstTreePatchVertexEquiv,
          firstTreeCommonRootLeg D.weights ζ (2*radius) nodeExponent (2*a)
            (colour root,firstTreeOutputCoordinate site root) x) := by
  let E := fun v => firstTreePaddedPatchEnvelope (firstTreeCanonicalInputData L T (p v)).2.2
    D ζ radius nodeExponent (2*Real.exp 1*c)
      (firstTreeCanonicalInputCoefficient Q D.weights twist (p v)) W B
  let size := fun v => (rgPlanarPatternSize (p v).1 : ℝ)
  let f := fun x : HexVertex => firstTreeCommonMarkedLeg D.weights ζ (2*radius)
    nodeExponent (2*a) (x.1-firstTreeOutputCoordinate site root)
  have hE (v) : 0 ≤ E v := firstTreePaddedPatchEnvelope_nonneg _ _ _ _ _ _
    (by positivity) _ _ _
  have hf (x) : 0 ≤ f x :=
    (firstTreeCommonMarkedLeg_bounds D.weights ζ (2*radius) nodeExponent (2*a) hn hs).1 _
  have hbound := firstTreePlanarPatchCumulant_spatial_bound (fun v => (p v).1)
    (fun v => (firstTreeCanonicalInputData L T (p v)).2.2)
    (fun v => firstTreeCanonicalInputData_support L T (p v)) D ζ radius nodeExponent a c
    ha hn han ha₁ hc hs (fun v => firstTreeCanonicalInputCoefficient Q D.weights twist (p v))
    site hinj colour root Cg u₀ W B hgram
  change _ ≤ ENNReal.ofReal ((∏ v, E v)*Real.exp (12*a*∑ v, size v)*
    (2*∑ v, ∑ x ∈ (rgPlanarPatternSupportFinset (p v).1).image firstTreePatchVertexEquiv,
      f x))*_ at hbound
  apply hbound.trans_eq
  rw [← firstTree_geometric_product E size a]
  have hg : 0 ≤ ∏ v, E v*Real.exp (12*a*size v) :=
    Finset.prod_nonneg (fun v _ => mul_nonneg (hE v) (Real.exp_pos _).le)
  rw [ENNReal.ofReal_mul hg,ENNReal.ofReal_prod_of_nonneg
    (fun v _ => mul_nonneg (hE v) (Real.exp_pos _).le)]
  have hmarks : ENNReal.ofReal
      (2*∑ v, ∑ x ∈ (rgPlanarPatternSupportFinset (p v).1).image firstTreePatchVertexEquiv,
        f x) =
      2*∑ v, ∑ x ∈ (rgPlanarPatternSupportFinset (p v).1).image firstTreePatchVertexEquiv,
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
  dsimp only [firstTreeCanonicalNodeActivity,E,size]
  ring

end TiltedIsing.Impl.RG
