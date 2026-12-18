-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeActiveShellAbsorption
import TiltedIsing.Impl.RG.TruncatedExpectationExternalBlocks

/-! # Quadratic absorption with the selected fields left external -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped TensorProduct

/-- The normalized diagonal Gaussian absorption on the integrated block
also holds coefficientwise in the spectator algebra. Only active
integrated eigenvalues enter the determinant ratio (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_activeExternalGaussian_absorption_of_nonzero {n d : ℕ}
    (χ μ ν jet : Fin n → ℂ)
    (hμ : ∀ i, χ i ≠ 0 → μ i ≠ 0) (hν : ∀ i, χ i ≠ 0 → ν i ≠ 0)
    (hjet : ∀ i, μ i - ν i = χ i * jet i)
    (hzero : ∀ i, χ i = 0 → jet i = 0)
    (X : GaussianExternalAlgebra n d) :
    externalCovarianceFunctional (Matrix.diagonal fun i => χ i / μ i) X =
      (∏ i, if χ i = 0 then 1 else ν i / μ i) •
        externalCovarianceFunctional (Matrix.diagonal fun i => χ i / ν i)
          (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d))
            (bilinearExp n (movingSlowJetKernel jet)) * X) := by
  classical
  let U := GeneratorSpace n
  let V := GeneratorSpace d
  let E := ExteriorAlgebra.prodEquivTensor ℂ U V
  let I := GradedTensorProduct.of ℂ (fun i : ℕ => ⋀[ℂ]^i U) (fun i : ℕ => ⋀[ℂ]^i V)
  obtain ⟨Y, rfl⟩ := (I.trans E.symm.toLinearEquiv).surjective X
  induction Y using TensorProduct.inductionOn with
  | tmul A B =>
    change externalCovarianceFunctional _
        (E.symm (A ᵍ⊗ₜ[ℂ] B)) = _ • externalCovarianceFunctional _
          (_ * E.symm (A ᵍ⊗ₜ[ℂ] B))
    rw [ExteriorAlgebra.prodEquivTensor_symm_tmul, ← mul_assoc, ← map_mul,
      externalCovarianceFunctional_separated, externalCovarianceFunctional_separated,
      smul_smul, (bilinearExp_commute (movingSlowJetKernel jet) A).eq,
      lastMode_activeGaussian_absorption_of_nonzero χ μ ν jet hμ hν hjet hzero A]
  | add A B hA hB =>
    simp only [map_add, mul_add, smul_add, hA, hB]

end TiltedIsing.Impl.Transfer
