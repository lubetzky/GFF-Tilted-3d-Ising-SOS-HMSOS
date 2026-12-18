-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepTwoSidedSlow
public import TiltedIsing.Impl.RG.BulkFirstStepGaussianContinuity
import Mathlib.Tactic

/-! # Removing the finite output-field window

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. The two-sided slow contractions converge as the
remaining-field windows exhaust the lattice. Continuity of finite
Gaussian moments then reconstructs the original free integral.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG
open Grassmann

private def convolutionCoordinates (r b : ℤ × ℤ) :
    ((ℤ × ℤ) × (ℤ × ℤ)) ≃ ((ℤ × ℤ) × (ℤ × ℤ)) where
  toFun z := (b-z.2,r-z.1)
  invFun z := (r-z.2,b-z.1)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

/-- Absolute summability of the actual contractions indexed by the two
physical output sites, including coincident output and input sites. -/
theorem firstBulkSlowPhysicalContraction_summable
    (D : FirstIntegrationCutoff) (ζ : FirstParametersProfile)
    (hd : 2*D.d.1 ≤ 1) (r b : ℤ × ℤ) :
    Summable (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
      ‖firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 (r-z.1) *
        firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 (b-z.2) *
        firstIntegrationSlowKernel D (z.2-z.1)‖) := by
  have h := (convolutionCoordinates r b).summable_iff.mpr
    (firstBulkTwoSidedSlow_summable D ζ hd (b-r))
  convert h using 1
  ext z
  have he : b-r-(b-z.2)+(r-z.1) = z.2-z.1 := by abel
  simp only [Function.comp_def,convolutionCoordinates,Equiv.coe_fn_mk,he]
  rw [mul_comm (firstIntegrationExternalKernel _ _ _ _ (r-z.1))]

/-- The full physical two-site contraction is the actual slow kernel. -/
theorem firstBulkSlowPhysicalContraction_hasSum
    (D : FirstIntegrationCutoff) (ζ : FirstParametersProfile)
    (hd : 2*D.d.1 ≤ 1)
    (hsep : 6*D.d.1 < ‖liquidRootPlus D.weights-liquidRootMinus D.weights‖)
    (hmargin : 4*D.d.1+max ‖liquidRootPlus D.weights‖ ‖liquidRootMinus D.weights‖ < Real.pi)
    (r b : ℤ × ℤ) :
    HasSum (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
      firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 (r-z.1) *
        firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 (b-z.2) *
        firstIntegrationSlowKernel D (z.2-z.1)) (firstIntegrationSlowKernel D (b-r)) := by
  have h := (convolutionCoordinates r b).hasSum_iff.mpr
    (((firstBulkTwoSidedSlow_summable D ζ hd (b-r)).of_norm.hasSum_iff).mpr
      (firstBulkTwoSidedSlow_reconstruction D ζ hd hsep hmargin (b-r)))
  convert h using 1
  ext z
  have he : b-r-(b-z.2)+(r-z.1) = z.2-z.1 := by abel
  simp only [Function.comp_def,convolutionCoordinates,Equiv.coe_fn_mk,he]
  rw [mul_comm (firstIntegrationExternalKernel _ _ _ _ (r-z.1))]

/-- The covariance contracted against both finite remaining-field
windows; it is independent of how those windows are enumerated. -/
noncomputable def firstBulkFiniteSlowCovariance {n : ℕ}
    (D : FirstIntegrationCutoff) (ζ : FirstParametersProfile)
    (row column : Fin n → ℤ × ℤ) (S : Finset (ℤ × ℤ)) :
    Matrix (Fin n) (Fin n) ℂ := fun i j =>
  ∑ u ∈ S, ∑ v ∈ S,
    firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 (row i-u) *
      firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 (column j-v) *
      firstIntegrationSlowKernel D (v-u)

/-- Square finite windows exhaust the unrestricted absolutely convergent
sum on a product lattice. -/
theorem firstBulkHasSum_squareWindows {f : (ℤ × ℤ) × (ℤ × ℤ) → ℂ} {c : ℂ}
    (h : HasSum f c) :
    Tendsto (fun S : Finset (ℤ × ℤ) => ∑ u ∈ S, ∑ v ∈ S, f (u,v)) atTop (𝓝 c) := by
  have hp : Tendsto (fun S : Finset (ℤ × ℤ) => S.product S) atTop atTop :=
    tendsto_atTop.mpr (fun S => eventually_atTop.mpr
      ⟨S.image Prod.fst ∪ S.image Prod.snd, fun T hT => by
        intro z hz
        exact Finset.mem_product.mpr
          ⟨hT (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩)),
           hT (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩))⟩⟩)
  have hh : Tendsto (fun S : Finset ((ℤ × ℤ) × (ℤ × ℤ)) => ∑ z ∈ S, f z) atTop (𝓝 c) := h
  have ht := hh.comp hp
  have he : (fun S : Finset (ℤ × ℤ) => ∑ z ∈ S.product S, f z) =
      (fun S => ∑ u ∈ S, ∑ v ∈ S, f (u,v)) := by
    funext S
    exact Finset.sum_product S S f
  change Tendsto (fun S : Finset (ℤ × ℤ) => ∑ z ∈ S.product S, f z) atTop _ at ht
  rw [he] at ht
  exact ht

/-- Entrywise convergence of the actual output-window contractions.
The source of convergence is absolute lattice summability. -/
theorem firstBulkFiniteSlowCovariance_tendsto {n : ℕ}
    (D : FirstIntegrationCutoff) (ζ : FirstParametersProfile)
    (hd : 2*D.d.1 ≤ 1)
    (hsep : 6*D.d.1 < ‖liquidRootPlus D.weights-liquidRootMinus D.weights‖)
    (hmargin : 4*D.d.1+max ‖liquidRootPlus D.weights‖ ‖liquidRootMinus D.weights‖ < Real.pi)
    (row column : Fin n → ℤ × ℤ) (i j : Fin n) :
    Tendsto (fun S => firstBulkFiniteSlowCovariance D ζ row column S i j) atTop
      (𝓝 (firstIntegrationSlowKernel D (column j-row i))) := by
  let f : (ℤ × ℤ) × (ℤ × ℤ) → ℂ := fun z =>
    firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 (row i-z.1) *
      firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 (column j-z.2) *
      firstIntegrationSlowKernel D (z.2-z.1)
  have h : HasSum f (firstIntegrationSlowKernel D (column j-row i)) :=
    firstBulkSlowPhysicalContraction_hasSum D ζ hd hsep hmargin (row i) (column j)
  have ht := firstBulkHasSum_squareWindows h
  change Tendsto (fun S : Finset (ℤ × ℤ) => ∑ u ∈ S, ∑ v ∈ S, f (u,v)) atTop _
  exact ht

/-- Every actual finite Gaussian insertion, including its exponential,
recovers the original free covariance after the remaining-field window
is removed. Repeated physical input sites are allowed. -/
theorem firstBulkFiniteSlowGaussian_tendsto {n : ℕ}
    (D : FirstIntegrationCutoff) (ζ : FirstParametersProfile)
    (hd : 2*D.d.1 ≤ 1)
    (hsep : 6*D.d.1 < ‖liquidRootPlus D.weights-liquidRootMinus D.weights‖)
    (hmargin : 4*D.d.1+max ‖liquidRootPlus D.weights‖ ‖liquidRootMinus D.weights‖ < Real.pi)
    (row column : Fin n → ℤ × ℤ) (F : Algebra n) :
    Tendsto (fun S => gaussianCovarianceFunctional
      ((Matrix.of (fun i j => firstIntegrationFastKernel D (column j-row i)))+
        firstBulkFiniteSlowCovariance D ζ row column S) F) atTop
      (𝓝 (gaussianCovarianceFunctional
        (Matrix.of (fun i j => freeGreenKernel D.weights (column j-row i))) F)) := by
  apply firstBulkGaussian_tendsto_of_covariance
  intro i j
  have hc : Tendsto (fun _ : Finset (ℤ × ℤ) => firstIntegrationFastKernel D (column j-row i))
      atTop (𝓝 (firstIntegrationFastKernel D (column j-row i))) := tendsto_const_nhds
  have h := hc.add
    (firstBulkFiniteSlowCovariance_tendsto D ζ hd hsep hmargin row column i j)
  simpa only [Matrix.add_apply,Matrix.of_apply,firstIntegration_kernel_split] using h

end TiltedIsing.Impl.RG
