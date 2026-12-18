-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceFiniteHistoryTransport
public import TiltedIsing.Impl.RG.ReferenceUVGaussianProbeNaturality

/-! # Finite Grassmann transport for adapted reference coordinates

A colour-linear change of fields transports the full finite Gaussian integration
and connected coefficients using the explicit two-sided covariance pullback.
This includes arbitrary interaction terms, but identifying the particular
adapted continuum interaction and its endpoint remains a separate step.
-/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann

/-- The Gaussian integration step under a colour-linear field change. The
covariance on the original field space is the explicit two-sided pullback. -/
theorem referencePlanar_gaussianIntegration_colourLinear {n m : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (B W : Fin n → Fin m → ℂ)
    (F : Algebra n) :
    diracGaussianIntegration C
        (ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B W) F) =
      ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B W)
        (diracGaussianIntegration
          (Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b) F) := by
  apply referenceGaussianIntegration_map_of_pullback
  intro X
  exact LinearMap.congr_fun (firstStepGaussianLinearFunctional_naturality C B W) X

/-- Every finite connected coupling coefficient is transported under the
same field change, with each shell covariance pulled back explicitly. -/
theorem referencePlanar_connectedCoefficient_colourLinear {n m : ℕ}
    (Cs : List (Matrix (Fin m) (Fin m) ℂ)) (B W : Fin n → Fin m → ℂ)
    (V : Algebra n) (k : ℕ) :
    diracSuccessiveConnectedCoefficient Cs
        (ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B W) V) k =
      ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B W)
        (diracSuccessiveConnectedCoefficient
          (Cs.map fun C => Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b)
          V k) := by
  let pairs := Cs.map fun C =>
    (Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b, C)
  have ht : ∀ c ∈ pairs, ∀ F,
      gaussianCovarianceFunctional c.2
          (ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B W) F) =
        gaussianCovarianceFunctional c.1 F := by
    intro c hc F
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hc
    exact LinearMap.congr_fun (firstStepGaussianLinearFunctional_naturality C B W) F
  simpa [pairs, List.map_map, Function.comp_def] using
    referenceSuccessiveConnectedCoefficient_map_of_pullbacks pairs
      (firstStepGaussianLinearGeneratorMap B W) ht V k

end TiltedIsing.Impl.RG
