-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosTunedLastModeNormalizationCoverage
public import TiltedIsing.Impl.Transfer.WitnessCanonicalNormalizationLastMode
import all TiltedIsing.Impl.Transfer.HmsosTunedLastModeNormalization
import TiltedIsing.Impl.Transfer.HmsosTunedLastModeGrid
import TiltedIsing.Impl.Transfer.HmsosCanonicalPressureFinite
import TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector
import TiltedIsing.Impl.Transfer.HmsosCanonicalLawTwistedAlgebra
public import TiltedIsing.Impl.Transfer.OneInsertionRgLastMode
import TiltedIsing.Impl.Transfer.LastModeF54SampledFullProduct
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceScalar
import Mathlib.Tactic

/-! # The native Fourier comparison in the tuned boundary coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Grassmann
open scoped Classical FirstSourceGaussianBanach

/-- Restore the two deleted factors for a native stopped integral, using
the same ordered last-mode witness and keeping its complex phase. The
terminal readouts supply the scalar and action errors (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem physicalT3_nativeFullProductError_of_terminalReadout
    {T : RGTorusShape} {y : Fin 3 → ℂ} {D : FourierTorus → ℂ} {Δ Z₀ : ℂ} {ρ : ℝ}
    (data : WitnessLastModeZeroSource T y D Δ Z₀ ρ)
    (Z phase rem a b u w v : ℂ) (K Cr Cu Cq Cdet δ : ℝ)
    (hZ : Z ≠ 0) (hPhase : phase = (torusFirstStepConvolutionFourierJacobian T y)⁻¹)
    (hK : 0 ≤ K) (hCr : 0 ≤ Cr) (hCu : 0 ≤ Cu) (hCq : 0 ≤ Cq) (hCdet : 0 ≤ Cdet)
    (hδ : 0 ≤ δ) (hr : ‖rem‖ ≤ Cr * δ) (hrSmall : Cr * δ ≤ 1)
    (hu : ‖u‖ + ‖w‖ + ‖v‖ ≤ Cu * δ) (huSmall : Cu * δ ≤ 1)
    (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K)
    (hAct : data.action = (a + u) • pair 0 0 + (b + w) • pair 1 1 +
      v • (pair 0 0 * pair 1 1)) :
    let n := (T.scale : ℂ)
    let e := Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ)
    let B := rgKasteleynModeBasis T.basis
    let θ := rgKasteleynModeShift T y
    let Dt := deletedDeterminant B θ D data.plusMode data.minusMode
    data.prefactor = phase * Complex.exp ((rgTorusVolume T : ℂ) * Δ) *
      (Z ^ 2)⁻¹ * (Z / n) ^ 2 * Dt * Complex.exp rem →
    ‖Dt‖ ≤ Cdet * ((T.scale : ℝ) ^ 2 * Real.exp (rgTorusVolume T * dispersionPressure D)) →
    ‖n * D data.minusMode‖ ≤ K →
    ‖a - n * D data.plusMode‖ ≤ Cq * e → ‖b - n * D data.minusMode‖ ≤ Cq * e →
    ‖Z₀ - (torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
        (Complex.exp ((rgTorusVolume T : ℂ) * Δ) * ∏ k ∈ rgMomentumGrid B θ, D k)‖ ≤
      (Cdet * (2 * Cr * ((K + 1) ^ 2 + 1) + (2 * K + 2) * (Cu + Cq))) *
        (δ + e) * rgDeletedDeterminantNormalization T D Δ := by
  intro n e B θ Dt hP hDt hScaled hLeft hRight
  exact lastMode_fullProductError_le_of_sampledReadout data a b u w v rem K Cr Cu Cq Cdet δ
    hK hCr hCu hCq hCdet hδ hr hrSmall hu huSmall ha hb hAct
    (Packet3.physicalT3_nativePrefactor_of_terminalScalar T y hZ hPhase hr hP).1
    hDt hScaled hLeft hRight

/-- Transport a signed native zero-source estimate to the tuned boundary
characters at the same dispersion and bulk scalar (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]).
The conversion uses the actual Fourier Jacobian in both expressions. -/
theorem physicalT3_tunedBoundaryProduct_of_nativeFourier
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup)
    (N : ℕ) (L Cd cd : ℝ) (Δ : ℂ)
    (hBound : ∀ (T : RGTorusShape) (hT : T ∈ F.tori), N ≤ (T.scale : ℕ) →
      ∀ (y : Fin 3 → ℂ) (hy : IsUnitTwist y),
        let D := rgDressedFourierDispersion P
        let V := rgTorusVolume T
        let J := torusFirstStepConvolutionFourierJacobian T y
        let G := rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        ‖rgBerezin F β hβ ξ hξ T hT w y hy.1 (fun _ => 0) -
          J⁻¹ * (Complex.exp ((V : ℂ) * Δ) * ∏ k ∈ G, D k)‖ ≤
            L * (coefficientRgMovingScale Cd cd β + Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ)) *
              rgDeletedDeterminantNormalization T D Δ) :
    HmsosTunedBoundaryProductAt hβ hξ w P N L Cd cd Δ (hmsosTunedDressedPressure P + Δ.re) := by
  intro T hT hN z y J G V d
  have hy : IsUnitTwist y :=
    ⟨hmsosTunedBoundaryEdgePhases_zero z, norm_hmsosTunedBoundaryEdgePhases z 1,
      norm_hmsosTunedBoundaryEdgePhases z 2⟩
  have hV : V = (rgTorusVolume T : ℝ) := by
    let det := T.basis.a * T.basis.d - T.basis.b * T.basis.c
    have hd : (det : ℝ) = (T.basis.a : ℝ) * T.basis.d - (T.basis.b : ℝ) * T.basis.c := by
      simp only [det, Int.cast_sub, Int.cast_mul]
    dsimp only [V, rgTorusVolume, rgPeriodBasisVolume]
    rw [freeSectorVolume_eq_abs_det, ← hd, ← Int.cast_abs]
    change ((|det| : ℤ) : ℝ) = (det.natAbs : ℝ)
    simpa only [Int.cast_natCast] using
      congrArg (fun n : ℤ => (n : ℝ)) (Int.natCast_natAbs det).symm
  have hVc : (V : ℂ) = (rgTorusVolume T : ℂ) := by rw [hV, Complex.ofReal_natCast]
  have hp : dispersionPressure (rgDressedFourierDispersion P) + Δ.re =
      hmsosTunedDressedPressure P + Δ.re :=
    hmsosCanonicalBulkExponent_eq_of_tunedDispersion P (rgDressedFourierDispersion P) Δ
      (fun k _ => rgDressedFourierDispersion_projection P k)
  dsimp only [G]
  rw [hVc, hmsosTunedBoundaryProduct_eq_rgMomentumGrid, hV, ← hp]
  exact hBound T hT hN y hy

/-- Turn the common native last-mode data into a positive tuned canonical
denominator on the supplied slice (the proof of Proposition 5.37 [`prop:last-mode-source-formula`] and the good-character bound).
The scale is that of the same physical dispersion and bulk scalar. -/
theorem physicalT3_tunedCanonicalNormalization_of_lastMode
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup) (Δ : ℂ)
    (N : ℕ) (ρ Cdet A S g : ℝ) (hCdet : 0 < Cdet) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hg : 0 < g) (hsmall : S ≤ min (g / 2) (g ^ 2 / 8))
    (hStop : ∀ (T : RGTorusShape) (hT : T ∈ F.tori), N ≤ (T.scale : ℕ) →
      RgFourCharacterReconstruction T w ∧
      LastModeCanonicalTwistDataAt F hβ hξ hT w (rgDressedFourierDispersion P) Δ ρ Cdet A S g) :
    let B := Cdet * Real.exp ρ
    let c := B⁻¹ * (g ^ 2 / 8)
    let C := 4 * (B * ((A + S) ^ 2 + S) + 1)
    0 < c ∧ HmsosTunedBulkNormalizationAt hβ hξ w N c C (hmsosTunedDressedPressure P + Δ.re) := by
  intro B c C
  refine ⟨by dsimp only [c, B]; positivity, ?_⟩
  intro T hT hN
  obtain ⟨hRec, hData⟩ := hStop T hT hN
  have hp : dispersionPressure (rgDressedFourierDispersion P) + Δ.re =
      hmsosTunedDressedPressure P + Δ.re :=
    hmsosCanonicalBulkExponent_eq_of_tunedDispersion P (rgDressedFourierDispersion P) Δ
      (fun k _ => rgDressedFourierDispersion_projection P k)
  dsimp only
  rw [tunedCanonicalPartition_eq_witnessSum, coefficientRgCanonicalVolume_eq_periodDet, ← hp]
  exact canonicalNormalizationAt_of_lastMode_and_deletedDeterminant F hβ hξ hT w
    (rgDressedFourierDispersion P) Δ ρ Cdet A S g hCdet hA hS hg
    (hsmall.trans (min_le_left _ _)) (hsmall.trans (min_le_right _ _)) hRec hData

end TiltedIsing.Impl.Transfer
