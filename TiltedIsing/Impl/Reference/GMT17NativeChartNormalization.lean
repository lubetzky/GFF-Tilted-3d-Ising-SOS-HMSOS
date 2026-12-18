-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartKineticStarts
import Mathlib.Tactic

/-! # Density normalization of the scalar cell readout

The unit used to divide a cell slope also multiplies the centered
insertion. The doubled unit below diagnoses both operations without
changing the definition of the working chart.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The same chart data evaluated with a kinetic unit per two physical starts. -/
noncomputable def chartTwoStartUnitCandidate (D : InfraredShellData) : KernelChart :=
  { chartCellCandidate D with
    unitJet := fun ω a => 2 * chartCellUnit ω a
    unit_ne := mul_ne_zero (by norm_num) chartCellUnit_ne }

/-- Rescaling the unit halves the measured ratio on the same ordered row. -/
theorem chartTwoStartUnit_read_ratio (D : InfraredShellData) {j : ℕ} (h : Hist j)
    (B : JetKernel chartCellFermi) :
    ((chartTwoStartUnitCandidate D).read h B).2.1 =
      ((chartCellCandidate D).read h B).2.1 / 2 := by
  change (B.localReadout (infraredScale D (j + 1))).slope 0 0 / (2 * chartCellUnit 0 0) =
    (B.localReadout (infraredScale D (j + 1))).slope 0 0 / chartCellUnit 0 0 / 2
  rw [div_div, mul_comm (2 : ℂ)]

/-- At the same prescribed native ratio, the two-start unit cancels the
first-jet discrepancy of the full two-start insertion on the conserving
line. The exact residual is twice the one-start residual. -/
theorem chartTwoStartUnit_kinetic_residual (D : InfraredShellData) (j : ℕ)
    {K : PlaneKernel} (h : PlaneKineticForm K) (ω : Fin 2) (q : ℝ × ℝ) :
    chartNativeKineticBothStarts K ω q -
      ((chartTwoStartUnitCandidate D).kin j (planeRatio K)).symbol 1
        (jetQuadraticLabels ω) (fun _ => q) =
      2 * (chartCellKineticSymbol ω (planeRatio K) q -
        ((chartCellCandidate D).kin j (planeRatio K)).symbol 1
          (jetQuadraticLabels ω) (fun _ => q)) := by
  rw [chartNativeKineticBothStarts_eq_twice_folded h,
    chartCenteredKinetic_symbol_of_sine _ rfl, chartCenteredKinetic_symbol_of_sine _ rfl]
  change 2 * chartCellKineticSymbol ω (planeRatio K) q -
    (planeRatio K * (2 * chartCellUnit ω 0) * (Real.sin q.1 : ℂ) +
      planeRatio K * (2 * chartCellUnit ω 1) * (Real.sin q.2 : ℂ)) =
    2 * (chartCellKineticSymbol ω (planeRatio K) q -
      (planeRatio K * chartCellUnit ω 0 * (Real.sin q.1 : ℂ) +
        planeRatio K * chartCellUnit ω 1 * (Real.sin q.2 : ℂ)))
  ring

/-- The remaining discrepancy has zero first jet for each cell axis. -/
theorem chartTwoStartUnit_kinetic_residual_hasDerivAt (D : InfraredShellData) (j : ℕ)
    {K : PlaneKernel} (h : PlaneKineticForm K) (ω a : Fin 2) :
    HasDerivAt (fun t : ℝ =>
      chartNativeKineticBothStarts K ω (t • jetMomentumBasis a) -
        ((chartTwoStartUnitCandidate D).kin j (planeRatio K)).symbol 1
          (jetQuadraticLabels ω) (fun _ => t • jetMomentumBasis a)) 0 0 := by
  simp_rw [chartTwoStartUnit_kinetic_residual D j h]
  have hd := ((chartCellKineticSymbol_hasDerivAt ω a (planeRatio K)).sub
    (chartCenteredKinetic_hasDerivAt D j ω a (planeRatio K))).const_mul (2 : ℂ)
  simpa only [Pi.sub_apply, sub_self, mul_zero] using hd

end TiltedIsing.Impl.Reference.GMT17Native
