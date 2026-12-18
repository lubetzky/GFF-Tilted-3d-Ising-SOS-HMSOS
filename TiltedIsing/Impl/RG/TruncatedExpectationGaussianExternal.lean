-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationExternal
public import TiltedIsing.Impl.Grassmann.Wick
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Product
import Mathlib.Tactic

/-!
# The actual Gaussian functional with external Grassmann coefficients

Source Theorem 5.10 [`thm:truncated_expectation_bound`]; the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. Integrated and external generators live
in one exterior algebra, so their anticommutation is retained. Its canonical
graded tensor decomposition extends the normalized Berezin Gaussian
functional on integrated generators by the identity on external generators.
This is an actual coefficient-valued Gaussian functional, not a tree-defined
functional or an additional assumption about cumulants.
-/

public section

open Classical
open scoped TensorProduct

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The normalized Berezin Gaussian expectation, bundled as a
complex-linear functional. -/
@[expose] noncomputable def gaussianExpectationLinearMap {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (_hK : K.det ≠ 0) : Algebra n →ₗ[ℂ] ℂ :=
  K.det⁻¹ • (berezin n).comp (LinearMap.mulRight ℂ (bilinearExp n K))

theorem gaussianExpectationLinearMap_apply {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0) (F : Algebra n) :
    gaussianExpectationLinearMap K hK F = gaussianExpectation K hK F := by
  simp [gaussianExpectationLinearMap, gaussianExpectation, div_eq_mul_inv, mul_comm]

/-- The joint exterior algebra of integrated and external generators. In
particular, an integrated odd submonomial anticommutes with an external odd
submonomial; no colour-commuting replacement is made. -/
abbrev GaussianExternalAlgebra (n d : ℕ) :=
  ExteriorAlgebra ℂ (GeneratorSpace n × GeneratorSpace d)

/-- Integrate the actual integrated generators and retain the actual
external Grassmann coefficients, using the canonical graded tensor product
decomposition and the Berezin expectation. -/
@[expose] noncomputable def externalGaussianExpectation {n d : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0) :
    GaussianExternalAlgebra n d →ₗ[ℂ] Algebra d :=
  (TensorProduct.lid ℂ (Algebra d)).toLinearMap.comp
    ((TensorProduct.map (gaussianExpectationLinearMap K hK) (LinearMap.id : Algebra d →ₗ[ℂ] Algebra d)).comp
      ((GradedTensorProduct.of ℂ (fun i : ℕ => ⋀[ℂ]^i (GeneratorSpace n))
        (fun i : ℕ => ⋀[ℂ]^i (GeneratorSpace d))).symm.toLinearMap.comp
          (ExteriorAlgebra.prodEquivTensor ℂ (GeneratorSpace n) (GeneratorSpace d)).toLinearMap))

/-- On a separated product, the coefficient-valued Gaussian functional
integrates the integrated monomial and retains the external factor. This
follows from the actual graded tensor decomposition of the exterior algebra. -/
theorem externalGaussianExpectation_separated {n d : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (F : Algebra n) (A : Algebra d) :
    externalGaussianExpectation K hK
      (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) F *
        ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) A) =
      gaussianExpectation K hK F • A := by
  rw [← ExteriorAlgebra.prodEquivTensor_symm_tmul]
  simp [externalGaussianExpectation, gaussianExpectationLinearMap_apply]

/-- Normalization of the actual coefficient-valued Gaussian functional. -/
@[simp] theorem externalGaussianExpectation_one {n d : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0) :
    externalGaussianExpectation (d := d) K hK 1 = 1 := by
  simpa only [map_one, one_mul, gaussianExpectation_one, one_smul] using
    externalGaussianExpectation_separated K hK (1 : Algebra n) (1 : Algebra d)

/-- Wick's determinant rule with an actual external Grassmann coefficient,
as a consequence of the normalized Berezin/Wick API. -/
theorem externalGaussianExpectation_wick {n d q : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (b w : Fin q ↪ Fin n) (A : Algebra d) :
    externalGaussianExpectation K hK
      (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d))
          (List.ofFn fun i => pair (b i) (w i)).prod *
        ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) A) =
      (Matrix.of fun i j => K⁻¹ (w j) (b i)).det • A := by
  rw [externalGaussianExpectation_separated, gaussianExpectation_wick]
  rfl

end TiltedIsing.Impl.RG
