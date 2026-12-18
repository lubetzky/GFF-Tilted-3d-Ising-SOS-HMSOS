-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetAbsorption
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetEmission
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalModeProduct
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldExteriorWave

/-! # Fourier emission after quotient-section absorption -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- Absorb the onsite jet on section generators, then emit to the native
grid. This equals emitting first and applying exactly the inner cutoff
and the native reciprocal jet factor. The outer projection can be applied
to both sides afterwards. -/
theorem uvFieldNativeSection_absorbedEmission_eq_physicalGrid
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup frame.family frame.member))
    (hχ : adaptedInfraredCutoff O 0 =
      physicalDispersionAdaptedCutoff (sourceFastSetup frame.family frame.member))
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (hden : ∀ i, physicalTorusUVJetFactor G frame O 0 i ≠ 0) :
    let τ := G.flavorTwist O
    let q := finiteVolumeBBFGridMomentum Γ[T] τ ∘ G.grid
    let I := coefficientRgRetainedCutoffModes O 0 q
    let M := Matrix.diagonal (fun i : Fin G.modes => if i ∈ I then (1 : ℂ) else 0)
    let B₀ : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
      finiteVolumeBBFGridBlack Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] (ix l)) (G.grid i)
    let W₀ : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
      finiteVolumeBBFGridWhite Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] (ix l)) (G.grid i)
    let B := B₀ * M
    let W := W₀ * M
    let C := B * Matrix.diagonal (physicalTorusUVIntegratedDiagonal G O 0) * W.transpose
    let J := uvFieldNativeSectionCompensator (sourceFastSetup frame.family frame.member) ix
    let RB := (1 + C * J.transpose)⁻¹
    let RW := (1 + J.transpose * C).transpose⁻¹
    let R := firstStepGaussianLinearGeneratorMap (fun i j => RB i j) (fun i j => RW i j)
    let invJet i := (physicalTorusUVJetFactor G frame O 0 i)⁻¹
    let E := (G.projection O 0).comp (uvFieldNativeSectionEmit G O ix)
    E.comp R = (physicalTorusFieldDiagonalScaling invJet).comp E := by
  intro τ q I M B₀ W₀ B W C J RB RW R invJet E
  have hMask : G.projection O 0 =
      firstStepGaussianLinearGeneratorMap (fun i j => M i j) (fun i j => M i j) := by
    apply diracGenerator_linear_ext
    · intro i
      change finiteVolumeActiveModeProjection I (blackVector i) = _
      rw [finiteVolumeActiveModeProjection_black, firstStepGaussianLinearGeneratorMap_black]
      by_cases hi : i ∈ I <;> simp [M, Matrix.diagonal_apply, hi, ite_smul]
    · intro i
      change finiteVolumeActiveModeProjection I (whiteVector i) = _
      rw [finiteVolumeActiveModeProjection_white, firstStepGaussianLinearGeneratorMap_white]
      by_cases hi : i ∈ I <;> simp [M, Matrix.diagonal_apply, hi, ite_smul]
  have hE : E = firstStepGaussianLinearGeneratorMap (fun i j => B i j) (fun i j => W i j) := by
    change (G.projection O 0).comp
      (firstStepGaussianLinearGeneratorMap (fun i j => B₀ i j) (fun i j => W₀ i j)) = _
    rw [hMask, vacuumPlanarSpatial_emittedColourMap_comp]
  have hScale : physicalTorusFieldDiagonalScaling invJet = firstStepGaussianLinearGeneratorMap
      (fun i j => Matrix.diagonal invJet i j) (fun i j => Matrix.diagonal invJet i j) := by
    simp only [physicalTorusFieldDiagonalScaling, Matrix.diagonal_apply]
  have h := uvFieldNativeSection_inverse_eq_physicalGrid G frame O hp hχ ix hden
  have hB : RB * B = B * Matrix.diagonal invJet := h.2.1
  have hW : RW * W = W * Matrix.diagonal invJet := h.2.2.1
  rw [hE, hScale, show R = firstStepGaussianLinearGeneratorMap
      (fun i j => RB i j) (fun i j => RW i j) from rfl,
    vacuumPlanarSpatial_emittedColourMap_comp, vacuumPlanarSpatial_emittedColourMap_comp,
    hB, hW]

end TiltedIsing.Impl.RG.Packet3
