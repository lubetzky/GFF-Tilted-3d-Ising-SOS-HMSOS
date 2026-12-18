-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteClassAnalytic

/-! # Accumulated vacuum factors of the finite source history -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

/-- Iterate the same finite shell moments and local corrections as the
normalized history, keeping the accumulated scalar factor (§5.5.2 [`sec:finite-volume-sources`]). -/
@[expose] noncomputable def finiteVolumeUnnormalizedPartitionHistory {d : ℕ}
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (Z₀ : Algebra d) : ℕ → Algebra d
  | 0 => Z₀
  | j + 1 => finiteVolumeShellMoment (C j) (ξ j) (ψ j)
      (finiteVolumeUnnormalizedPartitionHistory C ξ ψ A Z₀ j * IsNilpotent.exp (A j))

/-- Accumulated vacuum nonvanishing through a finite prefix gives both the
normalization formula and the nonzero step denominators, on the same
covariances and field substitutions (Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem finiteVolumeNormalizedPartitionHistory_vacua_of_prefixNonzero
    {d : ℕ} (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (Z₀ : Algebra d) (last : ℕ) :
    let Y := finiteVolumeUnnormalizedPartitionHistory C ξ ψ A Z₀
    let v := fun j => grassmannScalarPart d (Y j)
    let Z := finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀
    v 0 = 1 → (∀ j ≤ last, v j ≠ 0) →
      (∀ j ≤ last, Z j = (v j)⁻¹ • Y j) ∧
      (∀ j < last, grassmannScalarPart d (finiteVolumeShellMoment (C j) (ξ j) (ψ j)
        (Z j * IsNilpotent.exp (A j))) = v (j + 1) / v j) := by
  intro Y v Z h₀ hv
  have hmoment (j : ℕ) (hj : Z j = (v j)⁻¹ • Y j) :
      finiteVolumeShellMoment (C j) (ξ j) (ψ j) (Z j * IsNilpotent.exp (A j)) =
        (v j)⁻¹ • Y (j + 1) := by
    rw [hj, smul_mul_assoc]
    simp only [finiteVolumeShellMoment, map_smul]
    rfl
  have hnormalize (j : ℕ) : j ≤ last → Z j = (v j)⁻¹ • Y j := by
    induction j with
    | zero =>
      intro _
      change Z₀ = (v 0)⁻¹ • Z₀
      rw [h₀, inv_one, one_smul]
    | succ j ih =>
      intro hj
      change (grassmannScalarPart d (finiteVolumeShellMoment (C j) (ξ j) (ψ j)
        (Z j * IsNilpotent.exp (A j))))⁻¹ •
        finiteVolumeShellMoment (C j) (ξ j) (ψ j) (Z j * IsNilpotent.exp (A j)) = _
      rw [hmoment j (ih (Nat.le_of_succ_le hj)), map_smul, smul_smul]
      congr 1
      change ((v j)⁻¹ * v (j + 1))⁻¹ * (v j)⁻¹ = (v (j + 1))⁻¹
      rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel₀ (hv j (Nat.le_of_succ_le hj)),
        mul_one]
  refine ⟨hnormalize, fun j hj => ?_⟩
  rw [hmoment j (hnormalize j hj.le), map_smul, smul_eq_mul, mul_comm, div_eq_mul_inv]

/-- A bound on the accumulated vacuum ratios on a source disc suffices for
holomorphy of the actual connected finite-volume readout. The comparison is
relative to the vacuum at zero source at each prefix (Lemma 5.36 [`lem:finite-size-source-kernels`]).
The analogue at a single volume does not require a lower bound on the
absolute size of those vacuum factors. -/
theorem finiteVolumeNormalizedPartitionHistory_sourceDifference_differentiableOn_of_relativeVacua
    {d : ℕ} {U : Set ℂ}
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) {Z₀ : ℂ → Algebra d}
    (hZ₀ : DifferentiableOn ℂ Z₀ U) (last : ℕ)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (probe : Algebra d →ₗ[ℂ] ℂ) :
    let v := fun t j => grassmannScalarPart d
      (finiteVolumeUnnormalizedPartitionHistory C ξ ψ A (Z₀ t) j)
    (∀ t ∈ U, v t 0 = 1) →
    (∀ t ∈ U, ∀ j ≤ last, ‖v t j / v 0 j - 1‖ < 1) →
    let readout (t : ℂ) := probe (ExteriorAlgebra.map P (finiteVolumeConnectedInteraction
      (finiteVolumeNormalizedPartitionHistory C ξ ψ A (Z₀ t) last)))
    DifferentiableOn ℂ (fun t => readout t - readout 0) U := by
  intro v hunit hrelative readout
  apply finiteVolumeNormalizedPartitionHistory_sourceDifference_differentiableOn_of_nonzeroVacua
    C ξ ψ A hZ₀ last ?_ P probe
  intro j hj t ht
  have hv (k : ℕ) (hk : k ≤ last) : v t k ≠ 0 := by
    intro hz
    have h := hrelative t ht k hk
    rw [hz, zero_div, zero_sub, norm_neg, norm_one] at h
    exact (lt_irrefl _ h)
  have hsteps := (finiteVolumeNormalizedPartitionHistory_vacua_of_prefixNonzero
    C ξ ψ A (Z₀ t) last (hunit t ht) hv).2
  rw [hsteps j hj]
  exact div_ne_zero (hv (j + 1) hj) (hv j hj.le)

end TiltedIsing.Impl.RG
