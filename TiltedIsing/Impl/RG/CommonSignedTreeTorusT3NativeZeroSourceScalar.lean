-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
public import TiltedIsing.Impl.RG.TorusFirstStepSingularTwistNode
public import TiltedIsing.Impl.Transfer.DeletedDeterminantNormalization
import TiltedIsing.Impl.Transfer.LastModeFourierPhase
import Mathlib.Tactic

/-! # Scalar identities for the native T3 terminal normalization -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer

/-- The two smooth deletions in the native field history accumulate to
the inverse square of the stopped normalization (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]).
The factors are the field ratios preceding the stop. -/
theorem physicalT3_deletedSmoothProduct_eq_inverseNormalization
    (z : ℕ → ℂ) (J : ℕ) :
    (∏ j ∈ Finset.range J, ((1 + z (j + 1)) ^ 2)⁻¹) =
      ((criticalComplexCumulativeNormalization z J) ^ 2)⁻¹ := by
  induction J with
  | zero => simp [criticalComplexCumulativeNormalization]
  | succ J ih =>
      rw [Finset.prod_range_succ, ih, criticalComplexCumulativeNormalization, mul_pow, mul_inv]

/-- At the native stop the two smooth deletions cancel the field
normalization in the retained Berezin Jacobian (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem physicalT3_nativeFieldJacobian_cancel_of_nonzero {Z N : ℂ} (hZ : Z ≠ 0) :
    (Z ^ 2)⁻¹ * (Z / N) ^ 2 = (N ^ 2)⁻¹ := by
  rw [div_pow, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hZ), one_mul]

/-- The physical Fourier phase is preserved in passing from the raw
native scalar to the last-mode prefactor once the scalar remainder is
bounded (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem physicalT3_nativePrefactor_of_terminalScalar
    (T : RGTorusShape) (y : Fin 3 → ℂ) {Z P Δ Dt phase rem : ℂ} {ρ : ℝ}
    (hZ : Z ≠ 0)
    (hphase : phase = (torusFirstStepConvolutionFourierJacobian T y)⁻¹)
    (hrem : ‖rem‖ ≤ ρ)
    (hP : P = phase * Complex.exp ((rgTorusVolume T : ℂ) * Δ) *
      (Z ^ 2)⁻¹ * (Z / (T.scale : ℂ)) ^ 2 * Dt * Complex.exp rem) :
    P = (torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
        Complex.exp ((rgTorusVolume T : ℂ) * Δ) *
        ((T.scale : ℂ) ^ 2)⁻¹ * Dt * Complex.exp rem ∧
    IsLastModePrefactor P T.scale (rgTorusVolume T) Δ Dt ρ := by
  have hp : P = phase * Complex.exp ((rgTorusVolume T : ℂ) * Δ) *
      ((T.scale : ℂ) ^ 2)⁻¹ * Dt * Complex.exp rem := by
    rw [hP, mul_assoc (phase * _) _ _, physicalT3_nativeFieldJacobian_cancel_of_nonzero hZ]
  refine ⟨hphase ▸ hp, ⟨phase, rem, ?_, hrem, hp⟩⟩
  rw [hphase, norm_inv, lastMode_fourierJacobian_norm, inv_one]

end TiltedIsing.Impl.RG.Packet3
