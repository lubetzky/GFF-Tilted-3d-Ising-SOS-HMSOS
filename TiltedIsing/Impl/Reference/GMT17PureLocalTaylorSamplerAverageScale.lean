-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerPlanarLimit
import Mathlib.Tactic

/-! # Rescaled Taylor sampling averages

The Peano average of a Fourier row is the cell area times the average of
the scale-one torus kernel. This is an exact identity before taking limits.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- Rescale every row in a continuous Peano average before integrating. -/
theorem fourierProbeRow_taylorTrim_average_eq_scaleOne
    (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (k : ℕ) (plus : Bool) (x d : ℝ × ℝ) (w : ℝ → ℂ) (hw : Continuous w)
    (j : Fin N × Fin N) :
    fourierProbeRow c0 L N plus (fun n =>
      let q := adaptedMode L n
      taylorTrimCutoff c0 k q * signedProbePhase plus q x *
        (∫ τ : ℝ in 0..1, w τ * Complex.exp (directionalProbe plus d q * (τ : ℂ)))) j =
      (((L / (2 : ℝ)^k / N)^2 : ℝ) : ℂ) *
        ∫ τ : ℝ in 0..1, w τ * torusProbeKernel c0 (L / (2 : ℝ)^k)
          (taylorSamplingProfile c0)
          (((2 : ℝ)^k)⁻¹ • (if plus then x + τ • d - samplePoint L N j
            else samplePoint L N j - (x + τ • d))) := by
  rw [fourierProbeRow_average_eq_integral c0 L N plus (taylorTrimCutoff c0 k) x d w hw]
  simp_rw [fourierProbeRow_taylorTrimCutoff_eq_scaleOne c0 hc hL hN k]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro τ _
  ring

end TiltedIsing.Impl.Reference.GMT20Parameters
