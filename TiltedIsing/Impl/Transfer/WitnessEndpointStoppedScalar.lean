-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointActualScalarHistory
import Mathlib.Tactic

/-! # Scalar increment at the matched stopping index -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG

/-- The scalar coordinate of the actual endpoint at the stopping index is
exactly its initial scalar plus the scalar shells of the scalar-free history
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). The shells use the same unmarked history and denominator
as the endpoint itself. -/
theorem witnessEndpoint_stoppedScalar_eq_shellSum_of_units {d : ℕ}
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (Z₀ Q₀ : Algebra d) (J : ℕ)
    (hunit : ∀ j < J, let Zj := finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j
      IsUnit (finiteVolumeShellMoment (C j) (ξ j) (ψ j) (Zj * IsNilpotent.exp (A j)))) :
    (monomialBasis d).coord ∅ (witnessEndpointShellHistory C ξ ψ A Z₀ Q₀ J) =
      (monomialBasis d).coord ∅ Q₀ + ∑ j ∈ Finset.range J,
        (monomialBasis d).coord ∅ (witnessEndpointGaussianStep (C j)
          (ExteriorAlgebra.map ((ξ j).prod (ψ j)))
          ((ExteriorAlgebra.map ((ξ j).prod (ψ j)))
            (finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j * IsNilpotent.exp (A j)))
          (witnessEndpointScalarFreeHistory C ξ ψ A Z₀ Q₀ j)) := by
  have h := witnessEndpoint_actualHistory_eq_scalarShells_of_units C ξ ψ A Z₀ Q₀ J hunit
  have hscalar (u : ℂ) : (monomialBasis d).coord ∅ (u • 1) = u := by
    rw [map_smul, ← monomialBasis_empty d, Module.Basis.coord_apply, Module.Basis.repr_self]
    simp
  rw [h.1, map_add, h.2, zero_add, hscalar]

end TiltedIsing.Impl.Transfer
