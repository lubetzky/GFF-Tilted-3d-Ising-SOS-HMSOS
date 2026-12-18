-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinarySuccessorMass
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.RG.SharpTwoEdgeWardScaleZeroReadout

/-! # Exact ordinary coefficients in the native receiving band -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters TwoBlock

/-- The actual prepared shell and its smooth kinetic representative agree on
the receiving mask before contraction and after the same field division. -/
theorem nativeOrdinaryInput_lowModes_eq_localizedKinetic
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let z := nativeStepRatio D g j
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L
    let Q := nativeReceivingLowModeProjection c L j
    Q (gmt20NativeShellInput P c L z V) = Q (nativeCenteredPositionInput D g L j) := by
  intro c P z V Q
  let K := localQuadratic c L (fun _ => 0) (fun w =>
    (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
  have hK : Q K = Q (nativeCenteredKinetic P c L j z) :=
    masked_localKinetic_eq P (packet7Radius_pos D) L j z
  have hRes (Z : Alg (irDim c L)) : Q (rescaleEven (1+z)⁻¹ Z) = rescaleEven (1+z)⁻¹ (Q Z) :=
    torus_rescale (fun l => if blockMode l ∈ lowShellModes c L j then 1 else 0) (1+z)⁻¹ Z
  change Q (rescaleEven (1+z)⁻¹ (V-K)) =
    Q (rescaleEven (1+z)⁻¹ (V-nativeCenteredKinetic P c L j z))
  simp only [hRes, map_sub, hK]

/-- Each connected ordinary order of the actual native shell agrees on
the incoming mask with the smooth position-space kinetic representative.
This comparison holds in every retained degree and before summation or
absolute values (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem nativeOrdinaryLogCoefficient_lowModes_eq_localizedKinetic
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j n : ℕ) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let z := nativeStepRatio D g j
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L
    let cov := nativeReceivingCovariance D g L j
    let Q := nativeReceivingLowModeProjection c L j
    Q (stepLogCoefficient cov (substitute (gmt20NativeShellInput P c L z V)) n) =
      Q (stepLogCoefficient cov (substitute (nativeCenteredPositionInput D g L j)) n) := by
  intro c P z V cov Q
  let F := partialWick cov
  let X := substitute (gmt20NativeShellInput P c L z V)
  let Y := substitute (nativeCenteredPositionInput D g L j)
  have hcov : ∀ l ∉ lowShellModes c L j, cov l = 0 :=
    P.shellCovariance_eq_zero_off_lowShellModes c (packet7Radius_pos D) L j z
  have hWick (Z : Alg (irDim c L)) : Q (F (Q Z)) = Q (F Z) :=
    partialWick_lowModeProjection c L j cov hcov Z
  have hSub (Z : Alg (irDim c L)) : Q (substitute Z) = substitute (Q Z) :=
    torus_substitute_of_mode (fun l => if l ∈ lowShellModes c L j then 1 else 0) Z
  have hXY : Q X = Q Y := by
    dsimp only [X, Y]
    rw [hSub, hSub, nativeOrdinaryInput_lowModes_eq_localizedKinetic D g L j]
  have hM : PowerSeries.map Q.toRingHom (firstSourceExternalMomentSeries F X) =
      PowerSeries.map Q.toRingHom (firstSourceExternalMomentSeries F Y) := by
    ext k
    simp only [PowerSeries.coeff_map, firstSourceExternalMomentSeries,
      PowerSeries.coeff_mk, AlgHom.toRingHom_eq_coe]
    change Q (((k.factorial : ℂ)⁻¹) • F (X^k)) = Q (((k.factorial : ℂ)⁻¹) • F (Y^k))
    simp only [map_smul, ← hWick (X^k), ← hWick (Y^k), map_pow, hXY]
  change Q (stepLogCoefficient cov X n) = Q (stepLogCoefficient cov Y n)
  rw [stepLogCoefficient, stepLogCoefficient, firstSourceOrdinaryLogCoefficient_map_algHom,
    firstSourceOrdinaryLogCoefficient_map_algHom, hM]

/-- The first-shell nonlinear ordinary bound applies to the connected
coefficients of the actual native input on the receiving band. The
readout factors through the incoming shell mask. -/
theorem selectedOrdinaryFirstShell_nonlinearLowModeTest_enorm_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (a : ℝ) (ha : 1 ≤ a) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let t := c/2
        let Q := packet7C3Parameters D
        let A : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
        ∀ (L : ℝ), 0 < L → 1 ≤ t*L → ‖adaptedMode L (0,0)‖ ≤ c →
          let T := t*L
          ∀ (read : Alg (irDim c L) →ₗ[ℂ] ℂ), read 1 = 0 →
          (∀ Y, read (nativeReceivingLowModeProjection c L 0 Y) = read Y) →
          let test := nativeCenteredRetainedRead c L T A read
          (∀ k γ (y : Fin k → ℝ × ℝ) z, test k γ (fun l => y l + z) = test k γ y) →
          (∀ k γ y, ‖test k γ y‖ ≤ a^k) →
          let X := gmt20NativeShellInput Q c L (nativeStepRatio D g 0)
            (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 0 L)
          ∀ n : ℕ, ‖read (stepLogCoefficient (nativeReceivingCovariance D g L 0)
            (substitute X) (n+2))‖ₑ ≤ ENNReal.ofReal (T^2 * C * ‖g‖^2) * (2 : ℝ≥0∞)⁻¹ ^ n := by
  obtain ⟨d,C,hd,hC,H⟩ := selectedOrdinaryFirstShell_nonlinearTest_enorm_le P a ha
  refine ⟨d,C,hd,hC,?_⟩
  intro i g hg D c t Q A L hL hSide hp T read hr hmask test htrans hbound X n
  let cov := nativeReceivingCovariance D g L 0
  let Y := nativeCenteredPositionInput D g L 0
  have h : read (nativeReceivingLowModeProjection c L 0 (stepLogCoefficient cov (substitute X) (n+2))) =
      read (nativeReceivingLowModeProjection c L 0 (stepLogCoefficient cov (substitute Y) (n+2))) :=
    congrArg read (nativeOrdinaryLogCoefficient_lowModes_eq_localizedKinetic D g L 0 (n+2))
  rw [hmask, hmask] at h
  change ‖read (stepLogCoefficient cov (substitute X) (n+2))‖ₑ ≤ _
  rw [h]
  exact H i g hg L hL hSide hp read hr htrans hbound n

end TiltedIsing.Impl.Reference.Packet7R1
