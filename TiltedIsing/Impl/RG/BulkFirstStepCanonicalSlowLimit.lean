-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepCanonicalFreeGaussian
import Mathlib.Tactic

/-! # Exhausting slow windows for the actual complete insertion

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. The finite slow covariance is pulled back by the
actual source convolution, including its reciprocal colour factors.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

variable {I : Type*} [Fintype I] [LinearOrder I] {n t : I → ℕ}

/-- Output sites enumerated once, independently of the insertion. -/
noncomputable def firstBulkSlowOutputSites (U : Finset (ℤ × ℤ)) :
    Fin (Fintype.card U) → ℤ × ℤ := fun j => ((Fintype.equivFin U).symm j).val

/-- The reciprocal colour normalizations cancel in every actual
finite slow contraction. -/
theorem firstBulkOriginalSlow_pullback
    (S : ∀ i, SelectedPatchSupport (n i) (t i)) (D : FirstIntegrationCutoff)
    (ζ : FirstParametersProfile) (U : Finset (ℤ × ℤ)) :
    firstBulkColourPullback
      (Matrix.of (fun i j => firstIntegrationSlowKernel D
        (firstBulkSlowOutputSites U j-firstBulkSlowOutputSites U i)))
      (firstBulkOriginalSlowBlack S D ζ.toFun D.d.1 (firstBulkSlowOutputSites U))
      (firstBulkOriginalSlowWhite S D ζ.toFun D.d.1 (firstBulkSlowOutputSites U)) =
    firstBulkFiniteSlowCovariance D ζ (firstTreePatchRows S) (firstBulkPatchColumns S) U := by
  have hs : (Real.sqrt D.d.1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr D.d.2))
  ext i j
  unfold firstBulkColourPullback firstBulkOriginalSlowBlack firstBulkOriginalSlowWhite
  have he (a b : ℂ) : (Real.sqrt D.d.1 : ℂ)*a*((Real.sqrt D.d.1 : ℂ)⁻¹*b) = a*b := by
    field_simp
  simp only [he,Matrix.of_apply]
  rw [show firstBulkFiniteSlowCovariance D ζ (firstTreePatchRows S)
      (firstBulkPatchColumns S) U i j =
      ∑ u : U, ∑ v : U,
        firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0
          (firstTreePatchRows S i-u.val) *
        firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0
          (firstBulkPatchColumns S j-v.val) * firstIntegrationSlowKernel D (v.val-u.val) by
    unfold firstBulkFiniteSlowCovariance
    rw [Finset.sum_coe_sort U (fun u => ∑ v : U,
      firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 (firstTreePatchRows S i-u) *
      firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 (firstBulkPatchColumns S j-v.val) *
      firstIntegrationSlowKernel D (v.val-u))]
    apply Finset.sum_congr rfl
    intro u hu
    exact (Finset.sum_coe_sort U (fun v =>
      firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 (firstTreePatchRows S i-u) *
      firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 (firstBulkPatchColumns S j-v) *
      firstIntegrationSlowKernel D (v-u))).symm]
  apply Fintype.sum_equiv (Fintype.equivFin U).symm
  intro u
  apply Fintype.sum_equiv (Fintype.equivFin U).symm
  intro v
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual common Gaussian exponential, after integrating its finite
remaining-field window, tends to the original free Gaussian expectation
of the complete insertion. All original input endpoints and word signs
are retained. -/
theorem firstBulkCommonGaussian_slow_tendsto
    (S : ∀ i, SelectedPatchSupport (n i) (t i))
    (word : ∀ i, List (Fin (n i) × Bool)) (coefficient : I → ℂ)
    (D : FirstIntegrationCutoff) (ζ : FirstParametersProfile)
    (hd : 2*D.d.1 ≤ 1)
    (hsep : 6*D.d.1 < ‖liquidRootPlus D.weights-liquidRootMinus D.weights‖)
    (hmargin : 4*D.d.1+max ‖liquidRootPlus D.weights‖ ‖liquidRootMinus D.weights‖ < Real.pi) :
    Tendsto (fun U : Finset (ℤ × ℤ) =>
      gaussianCovarianceFunctional
        (Matrix.of (fun i j => firstIntegrationSlowKernel D
          (firstBulkSlowOutputSites U j-firstBulkSlowOutputSites U i)))
        (externalCovarianceFunctional (firstTreePatchOriginalCovariance S D)
          (NormedSpace.exp (∑ i, firstSourceCommonGaussianVertex S word D ζ.toFun D.d.1 1
            (firstBulkSlowOutputSites U) coefficient i)))) atTop
      (𝓝 (gaussianCovarianceFunctional (firstBulkPatchFreeCovariance S D.weights)
        (NormedSpace.exp (firstBulkOriginalInsertion S word coefficient)))) := by
  simp_rw [firstBulkCommonGaussian_slow_integral,firstBulkOriginalSlow_pullback]
  exact firstBulkFiniteSlowGaussian_exponential_tendsto D ζ hd hsep hmargin
    (firstTreePatchRows S) (firstBulkPatchColumns S) (firstBulkOriginalInsertion S word coefficient)

end TiltedIsing.Impl.RG
