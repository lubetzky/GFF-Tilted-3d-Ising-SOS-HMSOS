-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalDataMovingDispersionStatement
public import TiltedIsing.Impl.RG.CoefficientRgMatchedUniformConstruction
public import TiltedIsing.Impl.RG.MatchedBulkFlowMatchedJets
import Mathlib.Tactic

/-! # The tuned quadratic datum in the outer matching chart -/

public section

namespace TiltedIsing.Impl.RG

/-- Convert the tuned plus jet from the causal half chart to the outer
matching chart. The constant coefficient has one inverse power of
the scale. The gradients have none (§5.4.1 [`sec:infrared-scales`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
@[expose] noncomputable def coefficientRgOuterTunedPlusJet
    (q : CriticalNuJet (Fin 2) × CriticalVJet (Fin 2 × Fin 2)) : PhysicalChartParameter :=
  ((criticalPlusQuadratic q).1 / 2, (criticalPlusQuadratic q).2)

/-- Going from the causal half chart to the outer chart preserves
continuity of the tuned data used by the matching map. -/
theorem coefficientRgOuterTunedPlusJet_continuous :
    Continuous coefficientRgOuterTunedPlusJet := by
  have hν : Continuous (fun q : CriticalNuJet (Fin 2) × CriticalVJet (Fin 2 × Fin 2) =>
      q.1 0) := (continuous_apply 0).comp continuous_fst
  have hv (i : Fin 2) : Continuous
      (fun q : CriticalNuJet (Fin 2) × CriticalVJet (Fin 2 × Fin 2) => q.2 (0, i)) :=
    (continuous_apply (0, i)).comp continuous_snd
  exact (hν.div_const 2).prodMk ((hv 0).prodMk (hv 1))

/-- The conversion preserves the common quadratic bound. -/
theorem coefficientRgOuterTunedPlusJet_norm_le
    (q : CriticalNuJet (Fin 2) × CriticalVJet (Fin 2 × Fin 2)) :
    ‖coefficientRgOuterTunedPlusJet q‖ ≤ ‖q‖ := by
  have hν : ‖q.1 0‖ ≤ ‖q‖ := (norm_le_pi_norm _ _).trans (norm_fst_le q)
  have hv (i : Fin 2) : ‖q.2 (0, i)‖ ≤ ‖q‖ :=
    (norm_le_pi_norm _ _).trans (norm_snd_le q)
  change max ‖q.1 0 / 2‖ (max ‖q.2 (0, 0)‖ ‖q.2 (0, 1)‖) ≤ ‖q‖
  refine max_le ?_ (max_le (hv 0) (hv 1))
  have htwo : ‖(2 : ℂ)‖ = 2 := by
    rw [← Complex.ofReal_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  rw [norm_div, htwo]
  exact (div_le_self (norm_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans hν

/-- The tuned part of the matching map can be read directly from the
moving critical-data conclusion. The constant is the same across every
parameter of the chart ball and each estimate uses the physical outer
chart units (Lemma 5.28 [`lem:critical-data-moving-dispersion`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem coefficientRgMovingOuterTunedJet_of_criticalData
    {s₀ b ε : ℝ}
    {outer : DressedSourceParameter s₀ b → AdaptedInfraredCutoffData}
    {U : (β : ℝ) → (y : DressedSourceParameter s₀ b) → JetKernel (outer y).shell.p}
    {d : ℝ → ℝ}
    (h : CriticalDataMovingDispersionStatement s₀ b ε outer U d) :
    ∃ β₀ C : ℝ, 0 < C ∧ ∀ β ≥ β₀,
      ∃ x : DressedSourceParameter s₀ b → SourceCriticalCoordinates,
        (Continuous (fun y => coefficientRgOuterTunedPlusJet (criticalHistoryQuadratic (x y) 0))) ∧
        ∀ y, ‖coefficientRgOuterTunedPlusJet (criticalHistoryQuadratic (x y) 0)‖ ≤ C * d β := by
  obtain ⟨β₀, C, _, hC, _, hflow⟩ := h
  refine ⟨β₀, C, hC, fun β hβ => ?_⟩
  obtain ⟨x, hx, hc, _⟩ := hflow β hβ
  refine ⟨x, coefficientRgOuterTunedPlusJet_continuous.comp (hc 0).1, fun y => ?_⟩
  obtain ⟨_, _, _, _, hbound⟩ := hx y
  apply (coefficientRgOuterTunedPlusJet_norm_le _).trans
  have hzero := hbound 0
  rw [pow_zero, mul_one] at hzero
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans hzero

/-- Once the tuned history in the matching map is identified with
the outer-chart readout of the causal history, the two tuned-jet
fields follow with the common estimate constant (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem CoefficientRgMatchedChartJets.tunedFields_of_movingHistory
    (MP : CoefficientRgMatchedFlowParameters) (J : CoefficientRgMatchedChartJets)
    {C d : ℝ}
    (x : DressedSourceParameter MP.s₀.val MP.bStar → SourceCriticalCoordinates)
    (hx : Continuous (fun y => criticalHistoryQuadratic (x y) 0))
    (hbound : ∀ y, ‖criticalHistoryQuadratic (x y) 0‖ ≤ C * d)
    (htie : ∀ y : DressedSourceParameter MP.s₀.val MP.bStar,
      criticalPlusQuadratic ((J.tuned y.val).q 0) =
        coefficientRgOuterTunedPlusJet (criticalHistoryQuadratic (x y) 0)) :
    ContinuousOn (fun y => criticalPlusQuadratic ((J.tuned y).q 0))
        {y | physicalChartParameterNorm y ≤ MP.bStar * MP.s₀.val} ∧
      ∀ y, physicalChartParameterNorm y ≤ MP.bStar * MP.s₀.val →
        ‖criticalPlusQuadratic ((J.tuned y).q 0)‖ ≤ C * d := by
  constructor
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (coefficientRgOuterTunedPlusJet_continuous.comp hx).congr fun y => (htie y).symm
  · intro y hy
    rw [htie ⟨y, hy⟩]
    exact (coefficientRgOuterTunedPlusJet_norm_le _).trans (hbound ⟨y, hy⟩)

end TiltedIsing.Impl.RG
