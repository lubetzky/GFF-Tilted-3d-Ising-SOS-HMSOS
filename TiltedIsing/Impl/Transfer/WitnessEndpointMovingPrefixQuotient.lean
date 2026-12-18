-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointActualHistory
import TiltedIsing.Impl.Transfer.WitnessLastModeMarkedHistory
import TiltedIsing.Impl.Grassmann.Even
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation

/-! # Normalized endpoint for the marked causal grid pencil -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped FirstSourceGaussianBanach

/-- Normalize the actual marked grid history after its bare annulus. The
unit assumptions are on its unmarked moments. The bare quotient starts
the same linear trajectory used by the scalar-shell decomposition, and
the unnormalized prefix is the unmarked prefix times the resulting
affine insertion (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_markedGridPrefix_eq_quotient_of_units {d : ℕ}
    (bareCov : Matrix (Fin d) (Fin d) ℂ)
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (f : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (X Qgrid : Algebra d) (J : ℕ) :
    let bare := finiteVolumeShellMoment bareCov LinearMap.id LinearMap.id
    let Z₀ := bare X
    let Q₀ := Ring.inverse Z₀ * bare (X * Qgrid)
    IsUnit Z₀ →
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) f A Z₀
    let Q := witnessEndpointShellHistory C (fun _ => LinearMap.id) f A Z₀ Q₀
    (∀ j ≤ J, GrassmannEven (Z j)) →
    (∀ j < J, IsUnit
      (finiteVolumeShellMoment (C j) LinearMap.id (f j) (Z j * IsNilpotent.exp (A j)))) →
    ∀ t : ℂ,
      witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A (bare (X * (1 + t • Qgrid))) J =
        witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A Z₀ J * (1 + t • Q J) := by
  intro bare Z₀ Q₀ hunit Z Q hZ hA t
  have hcomm (j : ℕ) (hj : j ≤ J) : Commute (Z j) (Q j) := (hZ j hj).commute _
  have hbareQ : Q₀ * Z₀ = bare (X * Qgrid) := by
    have hc : Commute Z₀ Q₀ := hcomm 0 (Nat.zero_le J)
    rw [← hc.eq]
    exact Ring.mul_inverse_cancel_left _ _ hunit
  have hbare : bare (X * (1 + t • Qgrid)) = Z₀ + t • (Q₀ * Z₀) := by
    rw [hbareQ, mul_add, mul_one, mul_smul_comm]
    simp only [bare, finiteVolumeShellMoment, map_add, map_smul, Z₀]
  rw [hbare]
  have h := witnessMarkedShellHistory_eq_of_endpoint C (fun _ => LinearMap.id) f A
    Z₀ Q₀ Q rfl J t hA (fun _ _ => rfl) hcomm
  let U := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A Z₀
  change _ = U J + t • (Q J * U J) at h
  have hU : Commute (U J) (Q J) := by
    have hp := witnessUnnormalizedShellHistory_eq_prod_of_nonzero C
      (fun _ => LinearMap.id) f A Z₀ J (by
        intro j hj
        rw [grassmannScalarPart_eq_augmentation]
        exact ((hA j hj).map (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)).ne_zero)
    change U J = _ at hp
    rw [hp]
    exact (hcomm J le_rfl).smul_left _
  rw [h, mul_add, mul_one, mul_smul_comm, hU.eq]

end TiltedIsing.Impl.Transfer
