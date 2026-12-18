-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalMovingCutoffScaledJets

/-! # Common Gevrey reserves for the moving cutoff -/

public section

namespace TiltedIsing.Impl.RG

/-- At common bounds for the rescaled chart matrices with the source's fixed profile, the
periodized moving cutoffs have one Gevrey pair across both the weight and moving parameters
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgMovingCutoff_uniformGevreyTwo_of_chartBounds
    {ι : Type*} (F : ι → DressedDispersionSourceFastFamily) {T : ℝ}
    (hT : 0 ≤ T)
    (hprofile : ∀ i, (F i).source.chart.chi = honeycombShellCutoff)
    (hchart : ∀ i, 2 * (dressedSourceChartControl (F i).source).matrixBound /
      (F i).s₀.val ≤ T) :
    UniformGevreyTwoFamily
      ((i : ι) × DressedSourceParameter (F i).s₀.val (F i).bStar) ℂ
      (fun p k => (physicalDispersionCutoff (sourceFastSetup (F p.1) p.2) k : ℂ)) := by
  obtain ⟨C, R, hC, hR, hcut⟩ := coefficientRgMovingCutoff_GevreyTwo_with_chartBounds
  obtain ⟨hsmooth, hjets⟩ := hcut F hT hprofile hchart
  exact ⟨C, R * (T + 1), hC, mul_pos hR (by linarith),
    fun i => hsmooth i.1 i.2, fun i => hjets i.1 i.2⟩

end TiltedIsing.Impl.RG
