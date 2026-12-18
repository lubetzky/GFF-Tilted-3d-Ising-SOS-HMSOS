-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerAverageScale
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorReplacementExpansion
import Mathlib.Tactic

/-! # Scale-one representation of the Taylor replacement rows -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

namespace TaylorReplacement

/-- Peano weights for the three replacement rules. -/
def peanoWeight : TaylorReplacement → ℝ → ℂ
  | .second => fun τ => 1 - (τ : ℂ)
  | _ => fun _ => 1

/-- The Peano weight is continuous for each replacement rule. -/
theorem continuous_peanoWeight (R : TaylorReplacement) : Continuous R.peanoWeight := by
  cases R <;> unfold peanoWeight <;> fun_prop

/-- Both Peano weights have modulus at most one on the integration interval. -/
theorem norm_peanoWeight_le (R : TaylorReplacement) (τ : ℝ)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : ‖R.peanoWeight τ‖ ≤ 1 := by
  cases R with
  | first => simp [peanoWeight]
  | second =>
    change ‖1 - (τ : ℂ)‖ ≤ 1
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
    linarith [hτ.1]
  | derivative => simp [peanoWeight]

/-- The actual replacement row is the cell area times a scale-one kernel average. -/
theorem row_eq_scaleOne (R : TaylorReplacement) (c0 : ℝ) (hc : 0 < c0)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (k : ℕ) (plus : Bool) (x d : ℝ × ℝ) (j : Fin N × Fin N) :
    R.row c0 L N k plus x d j =
      (((L / (2 : ℝ)^k / N)^2 : ℝ) : ℂ) *
        ∫ τ : ℝ in 0..1, R.peanoWeight τ * torusProbeKernel c0 (L / (2 : ℝ)^k)
          (taylorSamplingProfile c0)
          (((2 : ℝ)^k)⁻¹ • (if plus then x + τ • d - samplePoint L N j
            else samplePoint L N j - (x + τ • d))) := by
  have h := fourierProbeRow_taylorTrim_average_eq_scaleOne c0 hc hL hN k plus x d
    R.peanoWeight R.continuous_peanoWeight j
  apply Eq.trans ?_ h
  cases R <;> unfold row <;> congr 1 <;> funext n <;>
    simp [firstTaylorProbeMultiplier, secondTaylorProbeMultiplier, peanoWeight]

end TaylorReplacement

end TiltedIsing.Impl.Reference.GMT20Parameters
