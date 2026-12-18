-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexShellInterpolation
import Mathlib.Tactic

/-! # The real reference recursion in the outer complex shell chart -/

public section

namespace TiltedIsing.Impl.RG

/-- For a real ratio history initialized at zero, the actual matching
shell and subsequent real reference shells coincide with the
outer-chart complex multipliers at the real ratios. -/
theorem criticalCanonicalReferencePairing_eq_complex
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℝ) (hz : z 0 = 0) (j : ℕ) :
    criticalCanonicalReferencePairing D z j =
      sourceRGShellPairing D (criticalComplexShells D (fun k => (z k : ℂ)) true j) := by
  have hZ (k : ℕ) :
      (criticalCumulativeNormalization z k : ℂ) =
        criticalComplexCumulativeNormalization (fun i => (z i : ℂ)) k := by
    induction k with
    | zero => simp [criticalCumulativeNormalization, criticalComplexCumulativeNormalization]
    | succ k ih =>
      simp only [criticalCumulativeNormalization, criticalComplexCumulativeNormalization,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, ih]
  simp only [criticalCanonicalReferencePairing]
  rw [criticalCausalShells_eq_outer D z (criticalCumulativeNormalization z) hz rfl true j]
  simp only [hZ]
  rfl

/-- The reference output appearing in the accepted S2 proposition uses
the same -trimmed recursion as the outer complex reference. The
comparison retains the quartic history and every already absorbed
field ratio, including the exceptional first matching shell
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem criticalCanonicalReferenceUnrescaled_eq_complex
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ) (hz : z 0 = 0) (j : ℕ) :
    criticalCanonicalReferenceUnrescaled D l z j =
      criticalComplexCanonicalUnrescaled D
        (criticalComplexPureHistory (fun k => (l k : ℂ))) (JetKernel.zero D.shell.p)
        (fun k => (z k : ℂ)) true j := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let f := criticalCanonicalReferencePairing D z
  let g k := sourceRGShellPairing D (criticalComplexShells D (fun k => (z k : ℂ)) true k)
  have hg (k : ℕ) : f k = g k := criticalCanonicalReferencePairing_eq_complex D z hz k
  have he : f = g := funext hg
  let H := criticalComplexCurvatureHistory (fun k => (l k : ℂ)) (fun k => (z k : ℂ)) j
  have hH : criticalCanonicalReadoutHistory l z j = H := by
    simp [H, criticalCanonicalReadoutHistory, criticalPureReferenceHistory,
      criticalComplexCurvatureHistory, criticalComplexPureHistory]
    rfl
  change (jetKernelCanonicalIntegration f).integration j
    ((jetKernelCanonicalIntegration f).flowInput D.shell (criticalCanonicalReadoutHistory l z j)
      (JetKernel.zero D.shell.p) j) =
    (jetKernelCanonicalIntegration g).integration j
      ((jetKernelCanonicalIntegration g).flowInput D.shell H (JetKernel.zero D.shell.p) j)
  rw [he, hH]

end TiltedIsing.Impl.RG
