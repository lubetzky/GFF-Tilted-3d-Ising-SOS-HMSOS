-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceTupleExpansion
public import TiltedIsing.Impl.RG.CoefficientRgSourceShellSymmetricInputs

/-! # Physical Taylor inputs for source-shell summability -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- The remaining analytic inputs for the tied source producer
(the proof of Lemma 5.33 [`lem:source-shell-summability`]). The power series belong to the actual
ultraviolet and shell functions. Spatial bounds act on their intrinsic
ordered Taylor readouts, including the two-source estimate resolved at
the merger scale. -/
@[expose] def CoefficientRgSourceShellPhysicalTaylorInputs [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (C c r₀ : ℝ) : Prop :=
  let U (F : Finset CoefficientRgEdge) := coefficientRgFirstStepUltravioletSource bulkKernel F
  let G (j : ℕ) (F : Finset CoefficientRgEdge) :=
    sourceRGSourceOnlyScaleTerm D shells H V₀ (F := F)
      (coefficientRgFirstStepSourceField bulkKernel D.shell.p) j
  (∀ F, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (U F) p 0 (ENNReal.ofReal r₀)) ∧
  (∀ j F, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (G j F) p 0 (ENNReal.ofReal r₀)) ∧
  (∀ (j m : ℕ) (e : Fin m → CoefficientRgEdge),
    ‖coefficientRgSourceTupleReadout (G j) e‖ ≤
      C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
        Real.exp (-c * Real.sqrt (infraredScale D.shell j * coefficientRgEdgeTupleDiameter e))) ∧
  (∀ (m : ℕ) (e : Fin m → CoefficientRgEdge),
    ‖coefficientRgSourceTupleReadout U e‖ ≤
      C ^ m * Real.exp (-c * Real.sqrt (infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e))) ∧
  ∀ (j : ℕ) (e : Fin 2 → CoefficientRgEdge), ‖coefficientRgSourceTupleReadout (G j) e‖ ≤ C ^ 2 *
    ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j - k) *
      ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (2 * k) *
      Real.exp (-c * Real.sqrt (infraredScale D.shell k * coefficientRgEdgeTupleDiameter e))

/-- The intrinsic Taylor readouts supply the expansion field of the
physical shell estimate on the same ball. The resolved bounds then give
the shell summability conclusion (Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceShellSummability_of_physicalTaylorInputs [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {shells : SourceRGNormalizedShells}
    {H : JetKernelPrescribedHistory} {V₀ : JetKernel D.shell.p}
    {bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ}
    {C c r₀ : ℝ} (hC : 0 < C) (hc : 0 < c) (hr₀ : 0 < r₀)
    (h : CoefficientRgSourceShellPhysicalTaylorInputs D shells H V₀ bulkKernel C c r₀) :
    SourceShellSummabilityStatementAt D shells H V₀ bulkKernel := by
  obtain ⟨hu, hg, hj, huv, hmerge⟩ := h
  apply sourceShellSummability_of_analyticInputs hC hc hr₀
  refine ⟨hj, huv, hmerge, ?_⟩
  intro F A hA
  have hb : A ∈ Metric.eball 0 (ENNReal.ofReal r₀) := by
    rwa [Metric.mem_eball, edist_lt_ofReal, dist_zero_right]
  exact coefficientRgSourceOnlyTuple_expansions_of_powerSeries D shells H V₀ bulkKernel hu hg F A hb

end TiltedIsing.Impl.RG
