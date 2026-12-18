-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledGaussianStart
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSourcePrefix
import Mathlib.Tactic

/-! # Gaussian identity for the sourced sampled prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped FirstSourceGaussianBanach

/-- The moving UV quadratic in the common stopped frame, split into the
discarded and selected blocks. The scalar factors are supplied by the
same finite history that supplies the sampled moments. -/
structure HmsosCanonicalSampledSplitGaussian (n : ℕ) where
  discarded : Fin n → ℂ
  selected : Fin 2 → ℂ
  covariance : ℕ → Matrix (Fin n) (Fin n) ℂ
  determinant : ℕ → ℂ
  discardedStep : ℕ → Algebra n →ₗ[ℂ] Algebra n
  selectedStep : ℕ → Algebra 2 →ₗ[ℂ] Algebra 2
  selectedReadout : ℕ → Algebra 2 →ₗ[ℂ] Algebra 2

set_option backward.isDefEq.respectTransparency false in
/-- Frame transport for the sampled Gaussian identity. At each scale it
uses the actual covariance, kinetic term, and field substitution of the
prescribed finite sampled history. The scalar step is on discarded fields;
the selected moment remains exterior (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
structure HmsosCanonicalSampledGaussianHistoryInputs
    (T : RGTorusShape) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    {n : ℕ} (h : Fintype.card (hmsosStoppedSlow T y P) = n + 2)
    (e : GeneratorSpace (n + 2) ≃ₗ[ℂ] GeneratorSpace (n + 2))
    (G : HmsosCanonicalSampledSourcePrefix (Fintype.card (hmsosStoppedSlow T y P)) n)
    (S : HmsosCanonicalSampledSplitGaussian n) : Prop where
  discarded_nonzero : ∀ i, S.discarded i ≠ 0
  initialCovariance : S.covariance 0 = Matrix.diagonal fun i => (S.discarded i)⁻¹
  frameQuadratic :
    let p := hmsosStoppedMomentum T y
    let χ := physicalDispersionCutoff P ∘ p
    let D := physicalDressedDispersion P ∘ p
    ExteriorAlgebra.map e.toLinearMap (cast (congrArg Algebra h)
      (bilinearExp _ (firstStepConvolutionSlowKernel D χ))) =
      bilinearExp (n + 2) (Matrix.diagonal (Fin.addCases S.discarded S.selected))
  discardedMoment : ∀ j < G.J, ∀ U, gaussianCovarianceFunctional (S.covariance j) U =
    S.determinant j * gaussianCovarianceFunctional (S.covariance (j + 1)) (S.discardedStep j U)
  selectedInitial : S.selectedReadout 0 =
    LinearMap.mulRight ℂ (bilinearExp 2 (Matrix.diagonal S.selected))
  selectedTransport : ∀ j < G.J,
    S.selectedReadout j = (S.selectedReadout (j + 1)).comp (S.selectedStep j)
  shellTransport : ∀ j < G.J,
    let split (U : Algebra (Fintype.card (hmsosStoppedSlow T y P))) :=
      ExteriorAlgebra.map (firstStepJointGeneratorSplit n 2)
        (ExteriorAlgebra.map e.toLinearMap (cast (congrArg Algebra h) U))
    ∀ U, split (G.shells.expectation j (U * NormedSpace.exp (bilinearForm _ (G.shells.kinetic j)))) =
      hmsosSampledGaussianLift (S.discardedStep j) (S.selectedStep j) (split U)
  terminalTransport :
    let split (U : Algebra (Fintype.card (hmsosStoppedSlow T y P))) :=
      ExteriorAlgebra.map (firstStepJointGeneratorSplit n 2)
        (ExteriorAlgebra.map e.toLinearMap (cast (congrArg Algebra h) U))
    ∀ U, S.selectedReadout G.J (externalCovarianceFunctional (S.covariance G.J) (split U)) =
      finiteVolumeShellMoment G.covariance G.integrated G.retained U * NormedSpace.exp G.quadratic
  gaussianScalar :
    let p := hmsosStoppedMomentum T y
    let χ := physicalDispersionCutoff P ∘ p
    let μ := P.mu ∘ p
    let b := Pi.basisFun ℂ (Fin (2 * (n + 2)))
    let jac := (LinearMap.toMatrix b b e.toLinearMap).det
    G.gaussianScalar =
      (((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
        firstStepConvolutionNormalization μ χ) * jac⁻¹) *
        (∏ i, S.discarded i) * ∏ j ∈ Finset.range G.J, S.determinant j

private theorem sampledGaussian_cast_mul {m n : ℕ} (h : m = n) (A B : Algebra m) :
    cast (congrArg Algebra h) (A * B) = cast (congrArg Algebra h) A * cast (congrArg Algebra h) B := by
  subst n
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Derive the Gaussian field of the sourced prefix bundle from the
local frame identities and the discarded Gaussian history. The retained
identity holds for arbitrary source polynomials before their terminal
Berezin integral, including at singular twists. -/
theorem hmsosCanonicalSampledGaussian_of_history
    (T : RGTorusShape) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    {n : ℕ} (h : Fintype.card (hmsosStoppedSlow T y P) = n + 2)
    (e : GeneratorSpace (n + 2) ≃ₗ[ℂ] GeneratorSpace (n + 2))
    (G : HmsosCanonicalSampledSourcePrefix (Fintype.card (hmsosStoppedSlow T y P)) n)
    (S : HmsosCanonicalSampledSplitGaussian n)
    (H : HmsosCanonicalSampledGaussianHistoryInputs T y P h e G S)
    (U : Algebra (Fintype.card (hmsosStoppedSlow T y P))) :
    let p := hmsosStoppedMomentum T y
    let χ := physicalDispersionCutoff P ∘ p
    let μ := P.mu ∘ p
    let D := physicalDressedDispersion P ∘ p
    let b := Pi.basisFun ℂ (Fin (2 * (n + 2)))
    let jac := (LinearMap.toMatrix b b e.toLinearMap).det
    (((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
      firstStepConvolutionNormalization μ χ) * jac⁻¹) •
      firstStepFastBerezinPartial n 2 (ExteriorAlgebra.map e.toLinearMap (cast (congrArg Algebra h)
        (U * bilinearExp _ (firstStepConvolutionSlowKernel D χ)))) =
      G.gaussianScalar • (finiteVolumeShellMoment G.covariance G.integrated G.retained
        (G.shells.moments U G.J) * NormedSpace.exp G.quadratic) := by
  intro p χ μ D b jac
  let framed (X : Algebra (Fintype.card (hmsosStoppedSlow T y P))) :=
    ExteriorAlgebra.map e.toLinearMap (cast (congrArg Algebra h) X)
  let split (X : Algebra (Fintype.card (hmsosStoppedSlow T y P))) :=
    ExteriorAlgebra.map (firstStepJointGeneratorSplit n 2) (framed X)
  let W : ℕ → GaussianExternalAlgebra n 2 :=
    fun j => Nat.rec (split U) (fun i V => hmsosSampledGaussianLift
      (S.discardedStep i) (S.selectedStep i) V) j
  have hW (j : ℕ) (hj : j ≤ G.J) : W j = split (G.shells.moments U j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hlt := Nat.lt_of_succ_le hj
      change hmsosSampledGaussianLift (S.discardedStep j) (S.selectedStep j) (W j) = _
      rw [ih hlt.le]
      exact (H.shellTransport j hlt _).symm
  have hprefix := hmsosSampledGaussian_prefix_of_discardedSteps G.J S.covariance S.determinant
    S.discardedStep S.selectedStep S.selectedReadout H.discardedMoment H.selectedTransport (split U)
  change _ = (∏ j ∈ Finset.range G.J, S.determinant j) •
    S.selectedReadout G.J (externalCovarianceFunctional (S.covariance G.J) (W G.J)) at hprefix
  rw [hW G.J le_rfl] at hprefix
  have hterm := H.terminalTransport (G.shells.moments U G.J)
  change S.selectedReadout G.J (externalCovarianceFunctional (S.covariance G.J)
    (split (G.shells.moments U G.J))) = _ at hterm
  rw [hterm] at hprefix
  have hstart := hmsosSampledGaussian_start_of_discarded_nonzero S.discarded S.selected
    H.discarded_nonzero (framed U)
  have hframe := H.frameQuadratic
  change framed (bilinearExp _ (firstStepConvolutionSlowKernel D χ)) = _ at hframe
  rw [sampledGaussian_cast_mul h, map_mul (ExteriorAlgebra.map e.toLinearMap)]
  change ((_) : ℂ) • firstStepFastBerezinPartial n 2
    (framed U * framed (bilinearExp _ (firstStepConvolutionSlowKernel D χ))) = _
  rw [hframe, hstart]
  change _ • ((∏ i, S.discarded i) •
    (externalCovarianceFunctional (Matrix.diagonal fun i => (S.discarded i)⁻¹) (split U) *
      bilinearExp 2 (Matrix.diagonal S.selected))) = _
  rw [← H.initialCovariance]
  have hinit :
      externalCovarianceFunctional (S.covariance 0) (split U) *
        bilinearExp 2 (Matrix.diagonal S.selected) =
        S.selectedReadout 0 (externalCovarianceFunctional (S.covariance 0) (split U)) :=
    (LinearMap.congr_fun H.selectedInitial _).symm
  rw [hinit, hprefix, H.gaussianScalar]
  simp only [smul_smul, mul_assoc]
  rfl

end TiltedIsing.Impl.Transfer
