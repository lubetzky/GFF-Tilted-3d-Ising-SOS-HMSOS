-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
public import TiltedIsing.Impl.RG.CriticalFlowCausalOuterChart

/-! # Real restriction of the complex normalized shells

§5.4.2 [`sec:critical-flow`]. The outer chart used on the complex
history domain has the same propagators as the real half-cutoff chart.
-/

public section
namespace TiltedIsing.Impl.RG

/-- Complex cumulative normalization restricts to the real product of
field ratios at each scale. -/
theorem criticalComplexCumulativeNormalization_ofReal
    (z : ℕ → ℝ) (j : ℕ) :
    criticalComplexCumulativeNormalization (fun k => (z k : ℂ)) j =
      (criticalCumulativeNormalization z j : ℂ) := by
  induction j with
  | zero => simp only [criticalComplexCumulativeNormalization,
      criticalCumulativeNormalization, Complex.ofReal_one]
  | succ j ih =>
      simp only [criticalComplexCumulativeNormalization, criticalCumulativeNormalization,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, ih]

/-- The complex multiplier agrees with the real causal shell at every
index, including the matching shell at index zero. -/
theorem criticalComplexShells_ofReal
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℝ) (hz : z 0 = 0)
    (reference : Bool) (j : ℕ) :
    criticalComplexShells D (fun k => (z k : ℂ)) reference j =
      criticalCausalShells (criticalHalfCutoff D)
        (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) reference)
        z (criticalCumulativeNormalization z) reference j := by
  rw [criticalCausalShells_eq_outer D z (criticalCumulativeNormalization z)
    hz rfl reference j]
  funext w q
  change jetWickAdaptedRunningMultiplier D j w
    (fun p => 1 + (z j : ℂ) * (adaptedInfraredCutoff D j p : ℂ))
    (criticalComplexCumulativeNormalization (fun k => (z k : ℂ)) (j - 1))
    (1 + (z j : ℂ)) reference q = _
  rw [criticalComplexCumulativeNormalization_ofReal]

end TiltedIsing.Impl.RG
