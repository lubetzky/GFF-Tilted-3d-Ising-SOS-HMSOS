-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointConnectedShell
import TiltedIsing.Impl.RG.ReferenceUVGaussianParity
import Mathlib.Tactic

/-! # Parity of the marked endpoint under the actual shell substitution -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped FirstSourceGaussianBanach

/-- Equal black and white degree implies even parity on the full
insertion, including its constant coefficient (Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_even_of_colourBalanced {T : RGTorusShape} {d : ℕ}
    (out : Fin (2 * d) → Lozenge.QuotientHexVertex (rgPeriodLattice T.basis))
    (Q : Algebra d) (hQ : SpatialKernelColourBalanced out Q) :
    GrassmannEven Q := by
  classical
  intro S hS
  by_contra hQcoeff
  have hbal := hQ S (show (monomialBasis d).coord S Q ≠ 0 from hQcoeff)
  have hsum := S.card_filter_add_card_filter_not (fun i => (out i).2 = true)
  have he : (S.filter (fun i => ¬ (out i).2 = true)) =
      (S.filter (fun i => (out i).2 = false)) := by
    ext i
    simp only [Finset.mem_filter]
    cases (out i).2 <;> simp
  rw [he, ← hbal] at hsum
  exact hS ⟨_, hsum.symm⟩

private theorem endpoint_parityMap_substitution {M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (f : M →ₗ[ℂ] N) (X : ExteriorAlgebra ℂ M) :
    parityMap N (ExteriorAlgebra.map f X) = ExteriorAlgebra.map f (parityMap M X) := by
  have h : (parityMap N).comp (ExteriorAlgebra.map f) =
      (ExteriorAlgebra.map f).comp (parityMap M) := by
    simp only [parityMap, ExteriorAlgebra.map_comp_map, LinearMap.neg_comp, LinearMap.comp_neg,
      LinearMap.id_comp, LinearMap.comp_id]
  exact DFunLike.congr_fun h X

private theorem endpoint_shellParity_fixed {n m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (ξ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (X : Algebra n) (h : GrassmannEven X) :
    GrassmannEven (finiteVolumeShellMoment C ξ ψ X) := by
  apply externalCovarianceFunctional_even
  rw [endpoint_parityMap_substitution, (grassmannEven_iff_parityMap X).mp h]

/-- Parity of the shell input, nilpotent correction, and insertion implies
parity of the marked quotient at each shell, with the zero-source unit
provided by the same shell. This proof applies to singular covariances. -/
theorem witnessEndpoint_gaussianStep_even_of_even {n m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (ξ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A Z Q : Algebra n)
    (hunit : IsUnit (finiteVolumeShellMoment C ξ ψ (Z * IsNilpotent.exp A)))
    (hA : IsNilpotent A) (hAeven : GrassmannEven A) (hZ : GrassmannEven Z) (hQ : GrassmannEven Q) :
    let ι := ExteriorAlgebra.map (ξ.prod ψ)
    GrassmannEven (witnessEndpointGaussianStep C ι (ι (Z * IsNilpotent.exp A)) Q) := by
  intro ι
  have hAe : GrassmannEven (IsNilpotent.exp A) := by
    rw [grassmannEven_iff_parityMap, IsNilpotent.map_exp hA,
      (grassmannEven_iff_parityMap A).mp hAeven]
  let R := finiteVolumeShellMoment C ξ ψ (Z * IsNilpotent.exp A)
  let S := finiteVolumeShellMoment C ξ ψ (Q * (Z * IsNilpotent.exp A))
  have hR := endpoint_shellParity_fixed C ξ ψ (Z * IsNilpotent.exp A) (hZ.mul hAe)
  have hS := endpoint_shellParity_fixed C ξ ψ (Q * (Z * IsNilpotent.exp A)) (hQ.mul (hZ.mul hAe))
  have hRI : GrassmannEven (Ring.inverse R) := by
    rw [grassmannEven_iff_parityMap, hunit.map_ringInverse (parityMap _),
      (grassmannEven_iff_parityMap R).mp hR]
  have he : externalCovarianceFunctional C (ι Q * ι (Z * IsNilpotent.exp A)) = S := by
    rw [← map_mul]
    rfl
  unfold witnessEndpointGaussianStep
  rw [he]
  exact hRI.mul hS

end TiltedIsing.Impl.Transfer
