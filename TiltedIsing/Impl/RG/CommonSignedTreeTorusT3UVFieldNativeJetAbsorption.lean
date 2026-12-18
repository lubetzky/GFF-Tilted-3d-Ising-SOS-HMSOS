-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetActive
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetInverse
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVEffectiveGaussian

/-! # Absorbed native covariance and receiving factors in the quotient jet section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The inverse on the complete quotient section emits the reciprocal
physical UV jet factor in both colour blocks. Its internal covariance
uses the same reciprocal. Nonvanishing is required only for the UV jet
factor, which is guarded independently of the twist's free covariance. -/
theorem uvFieldNativeSection_inverse_eq_physicalGrid
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup frame.family frame.member))
    (hχ : adaptedInfraredCutoff O 0 =
      physicalDispersionAdaptedCutoff (sourceFastSetup frame.family frame.member))
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (hden : ∀ i, physicalTorusUVJetFactor G frame O 0 i ≠ 0) :
    let P := sourceFastSetup frame.family frame.member
    let τ := G.flavorTwist O
    let q := finiteVolumeBBFGridMomentum Γ[T] τ ∘ G.grid
    let I := coefficientRgRetainedCutoffModes O 0 q
    let M := Matrix.diagonal (fun i : Fin G.modes => if i ∈ I then (1 : ℂ) else 0)
    let B₀ : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
      finiteVolumeBBFGridBlack Γ[T] τ (infraredLabelFlavor (ix l).1.1, (ix l).1.2, (ix l).2)
        (G.grid i)
    let W₀ : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
      finiteVolumeBBFGridWhite Γ[T] τ (infraredLabelFlavor (ix l).1.1, (ix l).1.2, (ix l).2)
        (G.grid i)
    let B := B₀ * M
    let W := W₀ * M
    let g := physicalTorusUVIntegratedDiagonal G O 0
    let C := B * Matrix.diagonal g * W.transpose
    let J := uvFieldNativeSectionCompensator P ix
    let f i := (physicalTorusUVJetFactor G frame O 0 i)⁻¹
    (1 + J.transpose * C).det ≠ 0 ∧
      (1 + C * J.transpose)⁻¹ * B = B * Matrix.diagonal f ∧
      (1 + J.transpose * C).transpose⁻¹ * W = W * Matrix.diagonal f ∧
      C * (1 + J.transpose * C)⁻¹ = B * Matrix.diagonal (fun i => g i * f i) * W.transpose := by
  intro P τ q I M B₀ W₀ B W g C J f
  let a (i : Fin G.modes) := if i ∈ I then witnessMovingCompensatingJet P
    (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹) else 0
  have hJ : B.transpose * J * W = Matrix.diagonal a :=
    uvFieldNativeSection_compensator_activeGridDiagonal G frame O hp hχ ix
  have hFactor (i : Fin G.modes) : 1 + g i * a i = physicalTorusUVJetFactor G frame O 0 i := by
    by_cases hi : i ∈ I
    · simp only [a, hi, ite_true, physicalTorusUVJetFactor, g, P]
    · have hg : g i = 0 := physicalTorusUVIntegratedDiagonal_supported G O 0 i hi
      change 1 + g i * a i = 1 + g i * witnessMovingCompensatingJet P
        (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
      simp only [hg, zero_mul]
  have h := uvField_nativeJetLift_inverse_readbacks B W g a J hJ
    (fun i => by rw [hFactor]; exact hden i)
  simpa only [hFactor, C, f] using h

end TiltedIsing.Impl.RG.Packet3
