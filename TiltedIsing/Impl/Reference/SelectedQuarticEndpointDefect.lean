-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.QuarticCommonDivisorReadout
public import TiltedIsing.Impl.Reference.QuarticEndpointNormalization
import TiltedIsing.Impl.Reference.SelectedPrescribedQuarticBounds
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.JointStepGuards
import Mathlib.Tactic

/-! # Conversion of the signed endpoint bounds to the normalized increment -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The scalar and quartic endpoint differences control the normalized
prescribed-history increment with a constant uniform in the chart and
depth. The terminal division uses the pure outgoing scalar. -/
theorem selectedNativeQuartic_prescribedDefect_le_of_signedEndpointBounds
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    {B F M : ℝ} (hM : 0 ≤ M)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U V : NativePositionWords labels) :
    let D := packet7C3SelectedChart P i
    let σ := decay (3/4)
    let l k := packet7C3ComplexQuartic D k g
    let z := nativeStepRatio D g
    let ζ := nativeDivisor D g (j+1)
    let lab : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
    let contact (d : ℂ) (Y : NativePositionWords labels) :=
      nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) d Y 0 lab
    let S := criticalComplexPrefixScalar D j (fun k => l k, fun k => z k)
    let Q := criticalComplexPrescribedQuartic D
      (criticalExtendComplexPrefix (fun (k : Fin (j+1)) => l k.val))
      (criticalExtendComplexPrefix (fun (k : Fin (j+1)) => z k.val)) j
    contact ζ U - nativePositionKineticContacts D g (j+1) 0 lab =
      nativePositionPrescribedContacts D g 1 (j+1) 0 lab →
    ((packet7C3Parameters D).sqrtDisc : ℂ)^2 * contact 1 V = Q →
    ‖contact 1 U - contact 1 V‖ ≤ B * ‖g‖ * σ^j →
    ‖z (j+1)‖ ≤ 1/201 → ‖S‖ ≤ 1/2 →
    ‖z (j+1) - S‖ ≤ F * ‖g‖ * σ^j →
    ‖Q / ζ^2‖ ≤ M →
    ‖(l (j+1) - l j) - coefficientRgPrescribedReferencePrefixBeta D j
        (fun k => l k, fun k => z k)‖ ≤
      ((2 * (1 + b * s.val))^2 * (201/200)^2 * B + 12 * M * F) * ‖g‖ * σ^j := by
  intro D σ l z ζ lab contact S Q hActual hPure hContact hz hS hScalar hPureBound
  let A := 2 * (1 + b * s.val)
  have hA : 0 ≤ A := by dsimp [A]; positivity [P.hb.le, s.property.le]
  have hΔ := packet7C3SelectedChart_sqrtDisc_le P i
  have hζ := nativeDivisor_inv_norm_le_of_smallStepRatio D g (j+1) hz
  have hReadout := nativePositionQuartic_commonDivisorDifference_eq_of_signedContacts labels D g j U V
    hActual hPure
  change l (j+1) - Q / ζ^2 = _ at hReadout
  have hDiff : ‖l (j+1) - Q / ζ^2‖ ≤ A^2 * (201/200)^2 * B * ‖g‖ * σ^j := by
    rw [hReadout, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (packet7C3Parameters D).sqrtDisc_pos.le]
    calc
      _ ≤ A^2 * (201/200)^2 * (B * ‖g‖ * σ^j) := by
        gcongr
        exact (packet7C3Parameters D).sqrtDisc_pos.le
      _ = _ := by ring
  have hζ' : ζ = 1 + z (j+1) := nativeDivisor_eq_one_add_stepRatio ..
  rw [hζ'] at hDiff hPureBound
  refine (packet7C3Restart_prescribedDefect_le_of_commonDivisorReadout D l z j hM
    (hz.trans (by norm_num)) hS hScalar hPureBound hDiff).trans_eq ?_
  dsimp only [A]
  ring

/-- On a guarded prefix the pure readout estimates bound the terminal
normalization costs uniformly before the selected chart is chosen. -/
theorem selectedNativeQuartic_prescribedDefect_le_of_guardedSignedEndpointBounds
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S r M : ℝ, 0 < S ∧ 0 < r ∧ 0 < M ∧
      ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ {B F : ℝ},
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
        {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U V : NativePositionWords labels),
        let D := packet7C3SelectedChart P i
        let σ := decay (3/4)
        let l k := packet7C3ComplexQuartic D k g
        let z := nativeStepRatio D g
        let ζ := nativeDivisor D g (j+1)
        let lab : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
        let contact (d : ℂ) (Y : NativePositionWords labels) :=
          nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
            nativePositionTrimGeometryP (nativeDivisor D g j) d Y 0 lab
        let scalar := criticalComplexPrefixScalar D j (fun k => l k, fun k => z k)
        let Q := criticalComplexPrescribedQuartic D
          (criticalExtendComplexPrefix (fun (k : Fin (j+1)) => l k.val))
          (criticalExtendComplexPrefix (fun (k : Fin (j+1)) => z k.val)) j
        contact ζ U - nativePositionKineticContacts D g (j+1) 0 lab =
          nativePositionPrescribedContacts D g 1 (j+1) 0 lab →
        ((packet7C3Parameters D).sqrtDisc : ℂ)^2 * contact 1 V = Q →
        ‖contact 1 U - contact 1 V‖ ≤ B * ‖g‖ * σ^j →
        (∀ k ≤ j, ‖l k‖ ≤ r) → (∀ k ≤ j+1, ‖z k‖ ≤ 1/201) →
        ‖z (j+1) - scalar‖ ≤ F * ‖g‖ * σ^j →
        ‖(l (j+1) - l j) - coefficientRgPrescribedReferencePrefixBeta D j
            (fun k => l k, fun k => z k)‖ ≤
          ((2 * (1 + b * s.val))^2 * (201/200)^2 * B + 12 * M * F) * ‖g‖ * σ^j := by
  obtain ⟨S, r, M, hS, hr, hM, hRead⟩ := selectedNativePrescribedReadouts_le_of_prefixGuards support hsupport
  refine ⟨S, r, M, hS, hr, hM, ?_⟩
  intro W b s P hs B F i g j I labels U V D σ l z ζ lab contact scalar Q
    hActual hPure hContact hq hz hScalar
  obtain ⟨hScalarSmall, hQ⟩ := hRead P hs i g j hq hz
  exact selectedNativeQuartic_prescribedDefect_le_of_signedEndpointBounds P hM.le
    i g j labels U V hActual hPure hContact (hz (j+1) le_rfl) hScalarSmall hScalar hQ

end TiltedIsing.Impl.Reference.Packet7R1
