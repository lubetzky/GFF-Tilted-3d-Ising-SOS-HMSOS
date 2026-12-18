-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredShellInstanceDispersion
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-! # The radial infrared cutoff profile

§5.4.1 [`sec:infrared-scales`] requires a radial decreasing cutoff, one on the unit
ball and zero outside the radius-two ball. The squared-radius profile
below has those properties and is smooth on the whole momentum plane.
The quantitative Gevrey bound is a separate obligation.
-/

@[expose] public section
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- A concrete radial smooth cutoff with the source's exact radii. -/
noncomputable def honeycombShellCutoff (q : ℝ × ℝ) : ℝ :=
  Real.smoothTransition ((4 - (q.1 ^ 2 + q.2 ^ 2)) / 3)

/-- The cutoff is smooth, including the origin and both gluing circles. -/
theorem honeycombShellCutoff_contDiff : ContDiff ℝ ∞ honeycombShellCutoff := by
  apply Real.smoothTransition.contDiff.comp
  fun_prop

/-- The cutoff is even. -/
theorem honeycombShellCutoff_even (q : ℝ × ℝ) :
    honeycombShellCutoff (-q) = honeycombShellCutoff q := by
  simp [honeycombShellCutoff]

/-- Equal Euclidean radii have equal cutoff values. -/
theorem honeycombShellCutoff_radial (q r : ℝ × ℝ)
    (h : momentumNorm q = momentumNorm r) :
    honeycombShellCutoff q = honeycombShellCutoff r := by
  have hn (q : ℝ × ℝ) : momentumNorm q ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
    exact Real.sq_sqrt (by positivity)
  have he : q.1 ^ 2 + q.2 ^ 2 = r.1 ^ 2 + r.2 ^ 2 := by
    rw [← hn q, ← hn r, h]
  simp only [honeycombShellCutoff, he]

/-- The cutoff decreases as the Euclidean radius increases. -/
theorem honeycombShellCutoff_antitone (q r : ℝ × ℝ)
    (h : momentumNorm q ≤ momentumNorm r) :
    honeycombShellCutoff r ≤ honeycombShellCutoff q := by
  apply Real.smoothTransition.monotone
  have hsq := sq_le_sq₀ (momentumNorm_nonneg q) (momentumNorm_nonneg r)
  have hq : momentumNorm q ^ 2 = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hr : momentumNorm r ^ 2 = r.1 ^ 2 + r.2 ^ 2 := Real.sq_sqrt (by positivity)
  have := hsq.mpr h
  rw [hq, hr] at this
  linarith

/-- The source's inner ball has cutoff exactly one. -/
theorem honeycombShellCutoff_one (q : ℝ × ℝ) (h : momentumNorm q ≤ 1) :
    honeycombShellCutoff q = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hq : momentumNorm q ^ 2 = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith [momentumNorm_nonneg q]

/-- The source's exterior has cutoff exactly zero. -/
theorem honeycombShellCutoff_zero (q : ℝ × ℝ) (h : 2 ≤ momentumNorm q) :
    honeycombShellCutoff q = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hq : momentumNorm q ^ 2 = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith [momentumNorm_nonneg q]

/-- The remaining quantitative cutoff bound suffices to assemble the actual
infrared datum; this conditional helper is not an inhabitance certificate. -/
noncomputable def honeycombInfraredShellData_of_gevreyTwo
    (h : IsGevreyTwo honeycombShellCutoff) : InfraredShellData where
  toShellDispersionData := honeycombShellDispersionData
  dStar := ⟨honeycombShellScale, honeycombShellScale_spec.1⟩
  chi := honeycombShellCutoff
  chart_radius := honeycombShellScale_spec.2.1
  dStar_small := honeycombShellScale_spec.2.2.1
  zero_separation := honeycombShellScale_spec.2.2.2
  chi_gevreyTwo := h
  chi_even := honeycombShellCutoff_even
  chi_radial := honeycombShellCutoff_radial
  chi_antitone := honeycombShellCutoff_antitone
  chi_one := honeycombShellCutoff_one
  chi_zero := honeycombShellCutoff_zero

end TiltedIsing.Impl.RG
