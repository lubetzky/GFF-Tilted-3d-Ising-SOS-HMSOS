-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeRemainderRepresentation
import Mathlib.Tactic

/-! # The outgoing source division in the signed terminal rows -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- In the same chart, the inverse outgoing amplitudes differ by the
inverse carry difference times the fixed inverse coincidence amplitude. -/
theorem nativeSourceUnitAtomAmplitude_inv_succ_sub (D : AdaptedInfraredCutoffData)
    (g : ℂ) (j : ℕ) :
    let c := packet7InitialRadius D
    let unit : ℂ := ((c/2)^3 * (packet7C3Parameters D).sqrtDisc : ℝ)⁻¹ * (c/2 : ℂ)^2
    (nativeSourceUnitAtomAmplitude D g (j+2))⁻¹ -
        (nativeSourceUnitAtomAmplitude D g (j+1))⁻¹ =
      (nativeCarry D (j+1) g - nativeCarry D j g) * unit⁻¹ := by
  intro c unit
  simp only [nativeSourceUnitAtomAmplitude, nativeCarry, mul_inv_rev, mul_sub, unit]
  push_cast
  ring

/-- For every common terminal label, place the change of outgoing units
after taking the difference in the unnormalized signed coefficients. -/
theorem nativeSourceUnitAtomAmplitude_normalizedRows_enorm_le {I : Type*}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (N O : I → ℂ) :
    let c := packet7InitialRadius D
    let unit : ℂ := ((c/2)^3 * (packet7C3Parameters D).sqrtDisc : ℝ)⁻¹ * (c/2 : ℂ)^2
    (∑' τ, ‖N τ / nativeSourceUnitAtomAmplitude D g (j+2) -
        O τ / nativeSourceUnitAtomAmplitude D g (j+1)‖ₑ) ≤
      ‖(nativeSourceUnitAtomAmplitude D g (j+2))⁻¹‖ₑ * (∑' τ, ‖N τ-O τ‖ₑ) +
      ‖unit⁻¹‖ₑ * ‖nativeCarry D (j+1) g - nativeCarry D j g‖ₑ * (∑' τ, ‖O τ‖ₑ) := by
  intro c unit
  let a := (nativeSourceUnitAtomAmplitude D g (j+2))⁻¹
  let b := (nativeSourceUnitAtomAmplitude D g (j+1))⁻¹
  have hRow (τ : I) :
      N τ * a - O τ * b = a * (N τ - O τ) + (a - b) * O τ := by ring
  change (∑' τ, ‖N τ * a - O τ * b‖ₑ) ≤ _
  simp_rw [hRow]
  refine (ENNReal.tsum_le_tsum fun τ => enorm_add_le (a * (N τ - O τ)) ((a-b) * O τ)).trans_eq ?_
  simp only [enorm_mul]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  change _ + ‖a-b‖ₑ * _ = _
  rw [show a-b = (nativeCarry D (j+1) g - nativeCarry D j g) * unit⁻¹ from
    nativeSourceUnitAtomAmplitude_inv_succ_sub D g j, enorm_mul, mul_comm _ ‖unit⁻¹‖ₑ]

end TiltedIsing.Impl.Reference.Packet7R1
