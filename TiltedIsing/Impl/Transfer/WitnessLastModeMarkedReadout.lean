-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeMarkedHistory
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # The common last-mode prefactor of the marked and unmarked histories -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in

/-- The algebraic part of the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The final field map and
Berezin functional are applied to the affine polynomial coming from the
same shell history as at zero source. The shell vacuum factors multiply
the incoming Gaussian prefactor in both cases. The endpoint contribution
is the projection of the full marked endpoint at the stopping scale. -/
theorem witnessMarkedLastMode_eq_of_shellHistory {d : ℕ}
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (Z₀ Q₀ : Algebra d) (Q : ℕ → Algebra d)
    (hQ₀ : Q 0 = Q₀) (J : ℕ)
    (project : Algebra d →ₐ[ℂ] Algebra 2)
    (vacuum : ℕ → ℂ) (P₀ : ℂ) (H : Algebra 2) :
    let Z := finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀
    (∀ j < J, IsUnit (finiteVolumeShellMoment (C j) (ξ j) (ψ j)
      (Z j * IsNilpotent.exp (A j)))) →
    (∀ j < J, let ι := ExteriorAlgebra.map ((ξ j).prod (ψ j))
      Q (j + 1) = witnessEndpointGaussianStep (C j) ι (ι (Z j * IsNilpotent.exp (A j))) (Q j)) →
    (∀ j ≤ J, Commute (Z j) (Q j)) →
    (∀ j < J, grassmannScalarPart d (finiteVolumeShellMoment (C j) (ξ j) (ψ j)
      (Z j * IsNilpotent.exp (A j))) = Complex.exp (vacuum j)) →
    project (Z J) = NormedSpace.exp H →
    let P := P₀ * Complex.exp (∑ j ∈ Finset.range J, vacuum j)
    ∀ t : ℂ, P₀ * berezin 2 (project
      (witnessUnnormalizedShellHistory C ξ ψ A (Z₀ + t • (Q₀ * Z₀)) J)) =
        P * berezin 2 (NormedSpace.exp H * (1 + t • project (Q J))) := by
  intro Z hunit hstep hcomm hv hread P t
  rw [witnessMarkedShellHistory_eq_of_endpoint C ξ ψ A Z₀ Q₀ Q hQ₀ J t hunit hstep hcomm,
    witnessUnnormalizedShellHistory_eq_of_vacuumIncrements C ξ ψ A Z₀ vacuum J hv]
  have he : project (Q J) * NormedSpace.exp H = NormedSpace.exp H * project (Q J) := by
    rw [← hread, ← map_mul, ← (hcomm J le_rfl).eq, map_mul]
  change project (finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ J) = _ at hread
  simp only [map_add, map_smul, map_mul, hread, mul_add, mul_one, mul_smul_comm,
    smul_smul, he, smul_eq_mul, P]
  ring

end TiltedIsing.Impl.Transfer
