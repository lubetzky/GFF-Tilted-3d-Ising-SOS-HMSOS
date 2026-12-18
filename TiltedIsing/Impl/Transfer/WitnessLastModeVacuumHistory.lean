-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Restoring the vacuum factors of a finite shell history -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG

/-- The shell map before division by its scalar coefficient. -/
@[expose] noncomputable def witnessUnnormalizedShellHistory {n : ℕ}
    (C : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (ξ ψ : ℕ → GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)
    (A : ℕ → Algebra n) (Z₀ : Algebra n) : ℕ → Algebra n
  | 0 => Z₀
  | j + 1 => finiteVolumeShellMoment (C j) (ξ j) (ψ j)
      (witnessUnnormalizedShellHistory C ξ ψ A Z₀ j * IsNilpotent.exp (A j))

private theorem shellMoment_smul {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (ξ ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n) (Z : Algebra n) (u : ℂ) :
    finiteVolumeShellMoment C ξ ψ (u • Z) = u • finiteVolumeShellMoment C ξ ψ Z := by
  simp only [finiteVolumeShellMoment, map_smul]

/-- A finite sequence of shell moments restores exactly the product of
the scalar coefficients removed by normalization. All coefficients are
taken on the normalized unmarked trajectory. -/
theorem witnessUnnormalizedShellHistory_eq_prod_of_nonzero {n : ℕ}
    (C : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (ξ ψ : ℕ → GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)
    (A : ℕ → Algebra n) (Z₀ : Algebra n) (J : ℕ) :
    let Z := finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀
    let v := fun j => grassmannScalarPart n (finiteVolumeShellMoment (C j) (ξ j) (ψ j)
      (Z j * IsNilpotent.exp (A j)))
    (∀ j < J, v j ≠ 0) →
    witnessUnnormalizedShellHistory C ξ ψ A Z₀ J =
      (∏ j ∈ Finset.range J, v j) • Z J := by
  intro Z v hVac
  induction J with
  | zero => simp [witnessUnnormalizedShellHistory, Z, finiteVolumeNormalizedPartitionHistory]
  | succ j ih =>
    have hprev := ih (fun k hk => hVac k (Nat.lt_succ_of_lt hk))
    let R := finiteVolumeShellMoment (C j) (ξ j) (ψ j) (Z j * IsNilpotent.exp (A j))
    have hnext : Z (j + 1) = (v j)⁻¹ • R := rfl
    rw [witnessUnnormalizedShellHistory, hprev, smul_mul_assoc, shellMoment_smul,
      Finset.prod_range_succ, hnext, smul_smul, mul_assoc,
      mul_inv_cancel₀ (hVac j (Nat.lt_succ_self j)), mul_one]

/-- The zero-source vacuum accounting in the proof of Proposition 5.37 [`prop:last-mode-source-formula`].
If the vacuum coefficient at each step of the normalized history is the
exponential of the shell increment, the same sequence of shell moments
before normalization is the final normalized polynomial multiplied by
the exponential of the sum of the increments. This identity uses the
actual correction and both field maps at every step. -/
theorem witnessUnnormalizedShellHistory_eq_of_vacuumIncrements {n : ℕ}
    (C : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (ξ ψ : ℕ → GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)
    (A : ℕ → Algebra n) (Z₀ : Algebra n) (vacuum : ℕ → ℂ) (J : ℕ) :
    let Z := finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀
    (∀ j < J, grassmannScalarPart n (finiteVolumeShellMoment (C j) (ξ j) (ψ j)
      (Z j * IsNilpotent.exp (A j))) = Complex.exp (vacuum j)) →
    witnessUnnormalizedShellHistory C ξ ψ A Z₀ J =
      Complex.exp (∑ j ∈ Finset.range J, vacuum j) • Z J := by
  intro Z hVac
  have hne (j : ℕ) (hj : j < J) :
      grassmannScalarPart n (finiteVolumeShellMoment (C j) (ξ j) (ψ j)
        (Z j * IsNilpotent.exp (A j))) ≠ 0 := by
    rw [hVac j hj]
    exact Complex.exp_ne_zero _
  rw [witnessUnnormalizedShellHistory_eq_prod_of_nonzero C ξ ψ A Z₀ J hne]
  congr 1
  rw [Complex.exp_sum]
  exact Finset.prod_congr rfl fun j hj => hVac j (Finset.mem_range.mp hj)

end TiltedIsing.Impl.Transfer
