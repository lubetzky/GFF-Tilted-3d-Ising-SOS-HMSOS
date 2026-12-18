-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovariance

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic

/-!
# Coordinate derivative calculus for infrared covariances

The source uses arbitrary multi-index derivatives in `lem:infrared-covariance` (Lemma 5.18 [`lem:infrared-covariance`]).
This module develops their Leibniz calculus for the reciprocal estimates.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff

/-- Coordinate differentiation preserves smoothness. -/
theorem shellPartialX_contDiff {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (shellPartialX f) := by
  change ContDiff ℝ ∞ (fun x => fderiv ℝ f x (1, 0))
  exact (ContinuousLinearMap.apply ℝ ℂ (1, 0)).contDiff.comp
    (contDiff_infty_iff_fderiv.mp hf).2

/-- Coordinate differentiation preserves smoothness in the second coordinate. -/
theorem shellPartialY_contDiff {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (shellPartialY f) := by
  change ContDiff ℝ ∞ (fun x => fderiv ℝ f x (0, 1))
  exact (ContinuousLinearMap.apply ℝ ℂ (0, 1)).contDiff.comp
    (contDiff_infty_iff_fderiv.mp hf).2

/-- Repeated first-coordinate derivatives of a smooth function are smooth. -/
theorem shellPartialXIterate_contDiff (n : ℕ) {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (shellPartialXIterate n f) := by
  induction n with
  | zero => simpa [shellPartialXIterate] using hf
  | succ n ih => simpa [shellPartialXIterate] using shellPartialX_contDiff ih

/-- Repeated second-coordinate derivatives of a smooth function are smooth. -/
theorem shellPartialYIterate_contDiff (n : ℕ) {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (shellPartialYIterate n f) := by
  induction n with
  | zero => simpa [shellPartialYIterate] using hf
  | succ n ih => simpa [shellPartialYIterate] using shellPartialY_contDiff ih

/-- The first-coordinate derivative obeys the pointwise product rule. -/
theorem shellPartialX_mul {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : ℝ × ℝ) :
    shellPartialX (fun y => f y * g y) x =
      shellPartialX f x * g x + f x * shellPartialX g x := by
  rw [shellPartialX, fderiv_fun_mul
    (hf.contDiffAt.differentiableAt (by simp))
    (hg.contDiffAt.differentiableAt (by simp))]
  simp [shellPartialX, smul_eq_mul]
  ring

/-- The second-coordinate derivative obeys the pointwise product rule. -/
theorem shellPartialY_mul {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : ℝ × ℝ) :
    shellPartialY (fun y => f y * g y) x =
      shellPartialY f x * g x + f x * shellPartialY g x := by
  rw [shellPartialY, fderiv_fun_mul
    (hf.contDiffAt.differentiableAt (by simp))
    (hg.contDiffAt.differentiableAt (by simp))]
  simp [shellPartialY, smul_eq_mul]
  ring

end TiltedIsing.Impl.RG

