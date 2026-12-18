-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MatchedBulkFlowMatchingMap
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # Compactness of the smaller matching ball

See the proof of Theorem 5.29 [`thm:matched-bulk-flow`]. The matching ball is closed and compact in the
finite-dimensional physical chart. On this ball, arbitrarily accurate
fixed points of the matching map suffice for exact matching.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The chart's Euclidean expression controls the product norm. -/
theorem physicalChartParameter_norm_le_chartNorm (y : PhysicalChartParameter) :
    ‖y‖ ≤ physicalChartParameterNorm y := by
  have h₁ : ‖y.1‖ ≤ physicalChartParameterNorm y := by
    unfold physicalChartParameterNorm
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖y.2.1‖, sq_nonneg ‖y.2.2‖])
  have h₂ : ‖y.2.1‖ ≤ physicalChartParameterNorm y := by
    unfold physicalChartParameterNorm
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖y.1‖, sq_nonneg ‖y.2.2‖])
  have h₃ : ‖y.2.2‖ ≤ physicalChartParameterNorm y := by
    unfold physicalChartParameterNorm
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖y.1‖, sq_nonneg ‖y.2.1‖])
  exact max_le h₁ (max_le h₂ h₃)

/-- Compactness of the actual ball used in the moving matching step. -/
theorem matchedBulkFlow_chartBall_isCompact (r : ℝ) :
    IsCompact {y : PhysicalChartParameter | physicalChartParameterNorm y ≤ r} := by
  have hc : Continuous physicalChartParameterNorm := by
    unfold physicalChartParameterNorm
    fun_prop
  have hclosed : IsClosed {y : PhysicalChartParameter | physicalChartParameterNorm y ≤ r} :=
    isClosed_le hc continuous_const
  apply (isCompact_closedBall (0 : PhysicalChartParameter) r).of_isClosed_subset hclosed
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (physicalChartParameter_norm_le_chartNorm y).trans hy

/-- A continuous matching map with arbitrarily accurate approximate
fixed points on the smaller chart ball has an exact fixed point. -/
theorem matchedBulkFlow_fixedPoint_of_approximate
    (Φ : PhysicalChartParameter → PhysicalChartParameter) (r : ℝ)
    (hΦ : ContinuousOn Φ {y | physicalChartParameterNorm y ≤ r})
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ y, physicalChartParameterNorm y ≤ r ∧ ‖Φ y - y‖ < ε) :
    ∃ y, physicalChartParameterNorm y ≤ r ∧ Φ y = y := by
  have hnonempty : {y : PhysicalChartParameter | physicalChartParameterNorm y ≤ r}.Nonempty := by
    obtain ⟨y, hy, _⟩ := happrox 1 zero_lt_one
    exact ⟨y, hy⟩
  have hc := (hΦ.sub continuousOn_id).norm
  obtain ⟨y, hy, hmin⟩ := (matchedBulkFlow_chartBall_isCompact r).exists_isMinOn hnonempty hc
  refine ⟨y, hy, ?_⟩
  by_contra hne
  obtain ⟨y', hy', hlt⟩ := happrox _ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  exact (not_lt_of_ge (hmin hy')) hlt

end TiltedIsing.Impl.RG
