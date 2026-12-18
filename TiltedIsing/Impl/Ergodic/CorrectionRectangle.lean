-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ergodic.CorrectionSpectrum
public import TiltedIsing.Impl.Ergodic.RectangleSine
import Mathlib.Tactic

/-!
# The correction field in the explicit rectangle sine spectrum

The expected spectral energy in §6.2 [`sec:transfer-criteria`], with the sine modes written
out explicitly. Completeness of these modes is not used by the energy estimate.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl

/-- Expected negative-order sine spectral energy of the actual centered correction field.
The index is the fixed bijection `Nat.unpair : ℕ ≃ ℕ × ℕ`. See §6.2 [`sec:transfer-criteria`]. -/
noncomputable def correctionRectangleSineEnergy {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : ErgodicCorrectionFieldAction Ω μ)
    (R₀ : Lp ℝ 2 μ) (U : CorrectionRectangle) (s : ℝ) (k : ℕ+) : ℝ :=
  ∑' j : ℕ, (1 + U.eigenvalue (Nat.unpair j)) ^ (-s) *
    ‖spatialModeCoefficient U.measure
      (ergodicCorrectionOrbitVector A.koopmanSystem k (ergodicCorrectionFieldCenter R₀))
      (U.sineMode (Nat.unpair j))‖ ^ 2

/-- The actual stationary ergodic correction has vanishing expected sine spectral energy
on every bounded rectangle, for each positive order. This is an energy-form helper for
§6.2 [`sec:transfer-criteria`]; the interpretation as the full Sobolev norm also needs completeness
of the explicit sine family. -/
theorem correctionRectangleSineEnergy_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : ErgodicCorrectionFieldAction Ω μ) (R₀ : Lp ℝ 2 μ)
    (U : CorrectionRectangle) (s : ℝ) (hs : 0 < s) :
    Tendsto (correctionRectangleSineEnergy A R₀ U s) atTop (𝓝 0) := by
  apply correctionField_spectralEnergy_tendsto_zero_of_lower_bound A R₀ U.window
    U.measurableSet_window
    (by simp [ergodicCorrectionPlaneVolume, U.volume_window])
    (fun j => U.sineMode (Nat.unpair j))
    (fun j => U.memLp_sineMode (Nat.unpair j))
    (fun i j => ?_) (fun j => U.eigenvalue (Nat.unpair j))
    (fun j => U.spectralGrowth * j)
    (fun j => mul_nonneg U.spectralGrowth_pos.le (Nat.cast_nonneg j))
    (fun i j hij => mul_le_mul_of_nonneg_left (by exact_mod_cast hij) U.spectralGrowth_pos.le)
    ((Filter.Tendsto.const_mul_atTop U.spectralGrowth_pos tendsto_natCast_atTop_atTop))
    U.eigenvalue_unpair_lower_bound s hs
  have h := U.integral_sineMode_mul (Nat.unpair i) (Nat.unpair j)
  have hi : Nat.unpair i = Nat.unpair j ↔ i = j :=
    Nat.pairEquiv.symm.injective.eq_iff
  simpa only [CorrectionRectangle.measure, ergodicCorrectionPlaneVolume, hi] using h

end TiltedIsing.Impl
