-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointStoppedScalar
import Mathlib.Tactic

/-! # Accumulated scalar shells at the stopping index -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG

/-- The scalar displacement of the actual stopped endpoint is bounded by the
sum of bounds for its scalar-free shells. The shells and denominators are
those of the same unmarked history (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_stoppedScalar_bound_of_shellBounds {d : ℕ}
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (Z₀ Q₀ : Algebra d) (J : ℕ) (b : ℕ → ℝ)
    (hunit : ∀ j < J, let Zj := finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j
      IsUnit (finiteVolumeShellMoment (C j) (ξ j) (ψ j) (Zj * IsNilpotent.exp (A j))))
    (hbound : ∀ j < J,
      ‖(monomialBasis d).coord ∅ (witnessEndpointGaussianStep (C j)
        (ExteriorAlgebra.map ((ξ j).prod (ψ j)))
        ((ExteriorAlgebra.map ((ξ j).prod (ψ j)))
          (finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j * IsNilpotent.exp (A j)))
        (witnessEndpointScalarFreeHistory C ξ ψ A Z₀ Q₀ j))‖ ≤ b j) :
    ‖(monomialBasis d).coord ∅ (witnessEndpointShellHistory C ξ ψ A Z₀ Q₀ J) -
      (monomialBasis d).coord ∅ Q₀‖ ≤ ∑ j ∈ Finset.range J, b j := by
  rw [witnessEndpoint_stoppedScalar_eq_shellSum_of_units C ξ ψ A Z₀ Q₀ J hunit,
    add_sub_cancel_left]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => hbound j (Finset.mem_range.mp hj))

end TiltedIsing.Impl.Transfer
