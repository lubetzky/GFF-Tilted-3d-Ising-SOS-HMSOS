-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeClassRecursion
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Differentiability of the actual finite normalized source history -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- A finite Gaussian moment with fixed field substitutions is a
continuous linear map on the original exterior algebra. -/
private noncomputable def finiteVolumeSourceMomentMap {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) : Algebra d →L[ℂ] Algebra d :=
  (firstSourceGaussianContinuous C).comp
    (ExteriorAlgebra.map (ξ.prod ψ)).toLinearMap.toContinuousLinearMap

set_option backward.isDefEq.respectTransparency false in
/-- Differentiation is in the scalar source parameter. All
zero-source corrections stay fixed, as in §5.5.1 [`sec:bulk-sources`]. For a finite
prefix only its actual vacuum denominators must be nonzero; no inverse of
a covariance or mode restriction enters the proof. -/
theorem finiteVolumeNormalizedPartitionHistory_differentiableOn_of_nonzeroVacua
    {d : ℕ} {U : Set ℂ}
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) {Z₀ : ℂ → Algebra d}
    (hZ₀ : DifferentiableOn ℂ Z₀ U) (j : ℕ)
    (hVac : ∀ k < j, ∀ t ∈ U,
      grassmannScalarPart d (finiteVolumeShellMoment (C k) (ξ k) (ψ k)
        (finiteVolumeNormalizedPartitionHistory C ξ ψ A (Z₀ t) k *
          IsNilpotent.exp (A k))) ≠ 0) :
    DifferentiableOn ℂ (fun t => finiteVolumeNormalizedPartitionHistory C ξ ψ A (Z₀ t) j) U := by
  induction j with
  | zero => exact hZ₀
  | succ j ih =>
    let R (t : ℂ) := finiteVolumeShellMoment (C j) (ξ j) (ψ j)
      (finiteVolumeNormalizedPartitionHistory C ξ ψ A (Z₀ t) j * IsNilpotent.exp (A j))
    have hinput := ih (fun k hk => hVac k (Nat.lt_succ_of_lt hk))
    have hmul := hinput.mul (differentiableOn_const (c := IsNilpotent.exp (A j)))
    have hR : DifferentiableOn ℂ R U :=
      (finiteVolumeSourceMomentMap (C j) (ξ j) (ψ j)).differentiable.comp_differentiableOn hmul
    have hscalar : DifferentiableOn ℂ (grassmannScalarPart d ∘ R) U :=
      (grassmannScalarPart d).toContinuousLinearMap.differentiable.comp_differentiableOn hR
    exact (hscalar.inv (hVac j (Nat.lt_succ_self j))).smul hR

set_option backward.isDefEq.respectTransparency false in
/-- The connected source readout is differentiable on the same disc
as the normalized history. The connected logarithm is the actual
finite polynomial in the retained fields. The subtraction at zero
uses the same linear probe and retained modes (§5.4.1 [`sec:infrared-scales`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem finiteVolumeNormalizedPartitionHistory_sourceDifference_differentiableOn_of_nonzeroVacua
    {d : ℕ} {U : Set ℂ}
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) {Z₀ : ℂ → Algebra d}
    (hZ₀ : DifferentiableOn ℂ Z₀ U) (j : ℕ)
    (hVac : ∀ k < j, ∀ t ∈ U,
      grassmannScalarPart d (finiteVolumeShellMoment (C k) (ξ k) (ψ k)
        (finiteVolumeNormalizedPartitionHistory C ξ ψ A (Z₀ t) k *
          IsNilpotent.exp (A k))) ≠ 0)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (probe : Algebra d →ₗ[ℂ] ℂ) :
    let readout (t : ℂ) := probe (ExteriorAlgebra.map P (finiteVolumeConnectedInteraction
      (finiteVolumeNormalizedPartitionHistory C ξ ψ A (Z₀ t) j)))
    DifferentiableOn ℂ (fun t => readout t - readout 0) U := by
  intro readout
  let Z (t : ℂ) := finiteVolumeNormalizedPartitionHistory C ξ ψ A (Z₀ t) j
  have hZ : DifferentiableOn ℂ Z U :=
    finiteVolumeNormalizedPartitionHistory_differentiableOn_of_nonzeroVacua C ξ ψ A hZ₀ j hVac
  have hsub := hZ.sub (differentiableOn_const (c := (1 : Algebra d)))
  have hlog : DifferentiableOn ℂ (fun t => finiteVolumeConnectedInteraction (Z t)) U := by
    unfold finiteVolumeConnectedInteraction
    exact DifferentiableOn.fun_sum fun k _ =>
      (hsub.pow k).const_smul (((-1 : ℂ) ^ (k - 1)) / (k : ℂ))
  let L : Algebra d →L[ℂ] ℂ :=
    (probe.comp (ExteriorAlgebra.map P).toLinearMap).toContinuousLinearMap
  have hreadout : DifferentiableOn ℂ readout U := L.differentiable.comp_differentiableOn hlog
  exact hreadout.sub (differentiableOn_const (readout 0))

end TiltedIsing.Impl.RG
