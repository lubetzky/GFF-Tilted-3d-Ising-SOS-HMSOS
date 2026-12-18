-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonSmallness
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedWideDivisor

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

local instance comparisonVacuumFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The matched history supplies both degree inequalities used by
the raw vacuum comparison at the sampled calculus weight. -/
theorem s8Stopped_comparisonVacuumGuards_of_matched_and_degree
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} {N : ℕ} (p : S8SelectorPoint S N β)
    (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
    (critical : SourceCriticalCoordinates)
    {lo I c₁ cΓ ρ : ℝ} (hρ : 0 < ρ)
    (hDegree : 50 * Real.sqrt (lastMode_physicalShellGramCost S.H.val I lo c₁ cΓ) ≤ ρ) :
    let T := p.toNativeTrajectory hm critical
    let A := movingNativeChart T.outer
    let ζ := PhysicalT2BulkHistory.divisor A T.compensated
    let u := PhysicalT2BulkHistory.state A T.compensated
    let cg := lastMode_physicalShellGramCost S.H.val I lo c₁ cΓ
    T.IsMatched →
    (∀ j, ‖KernelChart.z (u j).1‖ ≤ 1 / 4) ∧
    ∀ j, ‖ζ j - 1‖ ≤ 1 / 96 ∧
      (2 * ‖ζ j‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 ∧
      (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ j‖)) +
        4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1 := by
  intro T A ζ u cg hMatch
  obtain ⟨_, _, hRatios⟩ := hMatch.ratios
  have hNorm (j : ℕ) : ‖KernelChart.z (u j).1‖ < 1 / 96 := by
    change ‖KernelChart.z (PhysicalT2BulkHistory.state A T.compensated j).1‖ < _
    rw [T.nativeState_ratio_eq hMatch j, ← (hRatios j).1]
    exact (hRatios j).2.2.1
  refine ⟨fun j => (hNorm j).le.trans (by norm_num), ?_⟩
  intro j
  have hNear : ‖ζ j - 1‖ ≤ 1 / 96 := by
    change ‖1 + KernelChart.z (u (j + 1)).1 - 1‖ ≤ _
    simpa only [add_sub_cancel_left] using (hNorm (j + 1)).le
  have hDivEq : ζ j = T.prescription.normalization j :=
    T.nativeState_divisor_eq_prescription hMatch j
  obtain ⟨_, _, hBoost, hPlanar⟩ :=
    T.nativeState_degreeReserves_of_matched_of_wideDegree hMatch hρ hDegree j
  rw [← hDivEq] at hBoost hPlanar
  have hSqrt : Real.sqrt cΓ ≤ Real.sqrt cg := Real.sqrt_le_sqrt (le_max_left ..)
  have hL : 4 * (Real.sqrt cΓ / ρ) ≤ 4 * (Real.sqrt cg / ρ) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hSqrt hρ.le) (by norm_num)
  refine ⟨hNear, ?_, hBoost⟩
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← one_div]
  exact (add_le_add le_rfl hL).trans hPlanar

end TiltedIsing.Impl.RG.Packet3

end
