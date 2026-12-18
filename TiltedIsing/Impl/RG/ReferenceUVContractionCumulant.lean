-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
public import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import Mathlib.Tactic

/-! # Gaussian contraction of paired coefficient vertices

The ordered Gaussian cumulant is multilinear in the
vertex insertions. Its coefficient after independent integration is
the cumulant of the separately paired vertex polynomials, with the
same covariance, ordering and external readout.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- A coordinate of the Gaussian cumulant commutes with pairing in
every incoming complex coefficient measure. -/
theorem referenceUV_coefficientProduct_pair_cumulant
    {r n d : ℕ} {X : Fin r → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (μ i).variation]
    (C : Matrix (Fin n) (Fin n) ℂ)
    (v : ∀ i, X i → GaussianExternalAlgebra n d)
    (read : Algebra d →ₗ[ℂ] ℂ) {J : Type*} [Fintype J]
    (b : Module.Basis J ℂ (GaussianExternalAlgebra n d))
    (hv : ∀ i j, (μ i).Integrable (fun z => b.coord j (v i z))) :
    (∫ᵛ x, read (gaussianCovarianceJointCumulant C (fun i => v i (x i)))
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct μ]) =
        read (gaussianCovarianceJointCumulant C (fun i =>
          ∑ j, (∫ᵛ z, b.coord j (v i z) ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) • b j)) := by
  let F := firstSourceCumulantMultilinear (externalCovarianceFunctional (d := d) C) (V := Fin r)
  have hF (w : Fin r → GaussianExternalAlgebra n d) :
      read.compMultilinearMap F w = read (gaussianCovarianceJointCumulant C w) :=
    congrArg read (firstSourceCumulantMultilinear_gaussian C w)
  simpa only [hF] using referenceUV_coefficientProduct_pair_multilinear μ b
    (read.compMultilinearMap F) v hv

/-- A product test on surviving positions can be absorbed into the
incoming probes before pairing. This is the contraction identity for
the projected measure on one common position chart. -/
theorem referenceUV_coefficientProduct_pushforward_pair_cumulant
    {r n d : ℕ} {X : Fin r → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (μ i).variation]
    (C : Matrix (Fin n) (Fin n) ℂ)
    (v : ∀ i, X i → GaussianExternalAlgebra n d)
    (read : Algebra d →ₗ[ℂ] ℂ) {J : Type*} [Fintype J]
    (b : Module.Basis J ℂ (GaussianExternalAlgebra n d))
    {Z : Type*} [MeasurableSpace Z] (keep : (∀ i, X i) → Z) (hkeep : Measurable keep)
    (g : Z → ℝ) (hg : Measurable g) (K : ℝ) (hK : ∀ z, ‖g z‖ ≤ K)
    (φ : ∀ i, X i → ℝ) (ht : ∀ x, g (keep x) = ∏ i, φ i (x i))
    (hv : ∀ i j, (μ i).Integrable (fun z => (φ i z : ℂ) • b.coord j (v i z))) :
    let τ := referenceUV_coefficientProduct μ
    let D := fun x => read (gaussianCovarianceJointCumulant C (fun i => v i (x i)))
    τ.Integrable D →
    (∫ᵛ z, g z ∂•((τ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map keep)) =
      read (gaussianCovarianceJointCumulant C (fun i =>
        ∑ j, (∫ᵛ z, (φ i z : ℂ) • b.coord j (v i z)
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) • b j)) := by
  let F := firstSourceCumulantMultilinear (externalCovarianceFunctional (d := d) C) (V := Fin r)
  let v' := fun i z => (φ i z : ℂ) • v i z
  have hScale (x : ∀ i, X i) :
      (g (keep x) • read (gaussianCovarianceJointCumulant C (fun i => v i (x i)))) =
        read (gaussianCovarianceJointCumulant C (fun i => v' i (x i))) := by
    rw [← firstSourceCumulantMultilinear_gaussian, ← firstSourceCumulantMultilinear_gaussian]
    change _ = read (F (fun i => (φ i (x i) : ℂ) • v i (x i)))
    rw [F.map_smul_univ, map_smul, ht]
    simp only [Complex.real_smul, Complex.ofReal_prod, smul_eq_mul]
    rfl
  have hv' (i : Fin r) (j : J) : (μ i).Integrable (fun z => b.coord j (v' i z)) := by
    simpa only [v', map_smul] using hv i j
  dsimp only
  intro hD
  rw [referenceUV_integral_weightedPushforward _ _ hD keep hkeep g hg K hK]
  simp_rw [hScale]
  simpa only [v', map_smul] using referenceUV_coefficientProduct_pair_cumulant μ C v' read b hv'

end TiltedIsing.Impl.RG
