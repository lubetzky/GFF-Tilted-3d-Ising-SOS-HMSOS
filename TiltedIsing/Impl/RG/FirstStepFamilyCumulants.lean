-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCanonicalFamily
public import TiltedIsing.Impl.RG.FirstStepFamilySpatial
public import TiltedIsing.Impl.RG.FirstTreesWindowCumulants
public import TiltedIsing.Impl.RG.FirstTreesCanonicalCumulants
public import TiltedIsing.Impl.RG.FirstStepFamilyVectors
public import TiltedIsing.Impl.RG.FirstStepFamilyBBF
public import TiltedIsing.Impl.RG.FirstStepFamilyRootSeries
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
variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- Actual canonical connected Berezin polynomial at one ordered tuple.
The external vectors are the actual cutoff convolutions. -/
noncomputable def firstStepFamilyCanonicalCumulant
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (twist : Fin 3 → ℂ) (c : ℝ)
    {d : ℕ} (site : Fin d → ℤ × ℤ) {r : ℕ}
    (p : Fin (r+1) → FirstTreeCanonicalInput) : Algebra d :=
  firstStepFamilyPatchCumulant (fun v => (firstTreeCanonicalInputData L T (p v)).2.2) D member
    (fun v => firstTreeCanonicalInputCoefficient Q D.weights twist (p v))
    (firstStepFamilyPatchConvolutionVector (fun v => (firstTreeCanonicalInputData L T (p v)).2.2)
      D member c site)

/-- The actual node envelope, with the linear geometric reserve paid
before the rooted-tree summation. It retains the determinant denominator. -/
noncomputable def firstStepFamilyCanonicalNodeActivity
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (twist : Fin 3 → ℂ) (a c : ℝ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (p : FirstTreeCanonicalInput) : ℝ≥0∞ :=
  ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope D member (firstTreeCanonicalInputData L T p).2.2 (2*Real.exp 1*c)
      (firstTreeCanonicalInputCoefficient Q D.weights twist p) W B *
        Real.exp (12*a*(rgPlanarPatternSize p.1 : ℝ)))

/-- The actual canonical thin/fat cumulant is bounded by its full
labelled tree weight and the common output-root convolution. There are
no geometric, slot-placement or external-leg hypotheses. -/
theorem firstStepFamilyCanonicalCumulant_spatial_bound
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (twist : Fin 3 → ℂ) 
    (a c : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ C.externalExponent)
    (han : 2*a ≤ C.externalExponent) (ha₁ : 2*a ≤ 1) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight C.externalExponent z*
      ‖D.externalKernel member z‖))
    {d r : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (colour : Fin (2*d) → Fin 4) (root : Fin (2*d))
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u₀ W B)
    (p : Fin (r+1) → FirstTreeCanonicalInput) :
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal (if root ∈ U then
      ‖(monomialBasis d).coord U (firstStepFamilyCanonicalCumulant Q L T D member twist c site p)‖ *
        Real.exp (a*anchoredTreeLength (U.image
          (fun j => (colour j,firstTreeOutputCoordinate site j)))) else 0)) ≤
      firstTreePatternTupleWeight
        (fun p : FirstTreeCanonicalInput =>
          (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
        (firstStepFamilyCanonicalNodeActivity Q L T D member twist a c W B)
        (firstStepFamilyEndpointEdges D (2*a)) p *
        (2*∑ v, ∑ x ∈ (rgPlanarPatternSupportFinset (p v).1).image firstTreePatchVertexEquiv,
          firstStepFamilyCommonRootLeg D.weights (D.externalKernel member) C.externalExponent (2*a)
            (colour root,firstTreeOutputCoordinate site root) x) := by
  let E := fun v => firstStepFamilyPaddedPatchEnvelope D member (firstTreeCanonicalInputData L T (p v)).2.2 (2*Real.exp 1*c)
      (firstTreeCanonicalInputCoefficient Q D.weights twist (p v)) W B
  let size := fun v => (rgPlanarPatternSize (p v).1 : ℝ)
  let f := fun x : HexVertex => firstStepFamilyCommonMarkedLeg D.weights (D.externalKernel member)
    C.externalExponent (2*a) (x.1-firstTreeOutputCoordinate site root)
  have hE (v) : 0 ≤ E v := firstStepFamilyPaddedPatchEnvelope_nonneg D member _ _
    (by positivity) _ _ _
  have hf (x) : 0 ≤ f x :=
    (firstStepFamilyCommonMarkedLeg_bounds D.weights (D.externalKernel member) C.externalExponent (2*a) hn hs).1 _
  have hbound := firstStepFamilyPlanarPatchCumulant_spatial_bound (fun v => (p v).1)
    (fun v => (firstTreeCanonicalInputData L T (p v)).2.2)
    (fun v => firstTreeCanonicalInputData_support L T (p v)) D member a c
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
  dsimp only [firstStepFamilyCanonicalNodeActivity,E,size]
  ring

end TiltedIsing.Impl.RG
