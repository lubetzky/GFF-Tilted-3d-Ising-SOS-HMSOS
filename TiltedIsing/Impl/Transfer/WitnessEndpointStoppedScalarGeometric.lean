-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointStoppedScalarBound
import Mathlib.Tactic

/-! # Summable scalar increments along the stopped endpoint history -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG

/-- The propagated remainder has zero scalar coefficient at every shell,
independently of invertibility of the zero-source output. -/
theorem witnessEndpoint_scalarFreeHistory_scalar_eq_zero {d : ℕ}
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (Z₀ Q₀ : Algebra d) (j : ℕ) :
    (monomialBasis d).coord ∅ (witnessEndpointScalarFreeHistory C ξ ψ A Z₀ Q₀ j) = 0 := by
  have hscalar (u : ℂ) : (monomialBasis d).coord ∅ (u • 1) = u := by
    rw [map_smul, ← monomialBasis_empty d, Module.Basis.coord_apply, Module.Basis.repr_self]
    simp
  cases j with
  | zero =>
    change (monomialBasis d).coord ∅ (Q₀ - (monomialBasis d).coord ∅ Q₀ • 1) = 0
    rw [map_sub, hscalar, sub_self]
  | succ j =>
    rw [witnessEndpointScalarFreeHistory, map_sub, hscalar, sub_self]

/-- A geometric bound on the scalar increment of each actual shell gives a
stopping-index-independent bound for the accumulated scalar displacement.
The shell denominator and endpoint are those of the same zero-source history
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_stoppedScalar_bound_of_geometricShells {d : ℕ}
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (Z₀ Q₀ : Algebra d) (J : ℕ) (b r : ℝ)
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hr1 : r < 1)
    (hunit : ∀ j < J, let Zj := finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j
      IsUnit (finiteVolumeShellMoment (C j) (ξ j) (ψ j) (Zj * IsNilpotent.exp (A j))))
    (hbound : ∀ j < J,
      ‖(monomialBasis d).coord ∅ (witnessEndpointGaussianStep (C j)
        (ExteriorAlgebra.map ((ξ j).prod (ψ j)))
        ((ExteriorAlgebra.map ((ξ j).prod (ψ j)))
          (finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j * IsNilpotent.exp (A j)))
        (witnessEndpointScalarFreeHistory C ξ ψ A Z₀ Q₀ j))‖ ≤ b * r ^ j) :
    ‖(monomialBasis d).coord ∅ (witnessEndpointShellHistory C ξ ψ A Z₀ Q₀ J) -
      (monomialBasis d).coord ∅ Q₀‖ ≤ b / (1 - r) := by
  have hs : Summable (fun j : ℕ => b * r ^ j) :=
    (summable_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs, abs_of_nonneg hr])).mul_left b
  have hsum : (∑ j ∈ Finset.range J, b * r ^ j) ≤ ∑' j : ℕ, b * r ^ j :=
    hs.sum_le_tsum (Finset.range J) (fun j _ => mul_nonneg hb (pow_nonneg hr _))
  have ht : (∑' j : ℕ, b * r ^ j) = b / (1 - r) := by
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs, abs_of_nonneg hr])]
    ring
  exact (witnessEndpoint_stoppedScalar_bound_of_shellBounds C ξ ψ A Z₀ Q₀ J
    (fun j => b * r ^ j) hunit hbound).trans (hsum.trans_eq ht)

end TiltedIsing.Impl.Transfer
