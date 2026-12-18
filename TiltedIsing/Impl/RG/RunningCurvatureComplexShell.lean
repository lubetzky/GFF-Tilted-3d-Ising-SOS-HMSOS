-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RunningCurvatureComplexHistory
public import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedCurvatureFourier
import Mathlib.Tactic

/-! # Complex perturbations on an adapted shell

Lemma 5.20 [`lem:running-curvature`]. Putting the phase of the complex
curvature parameter in the quadratic symbol preserves its Gevrey bounds.
The existing Fourier and Gram estimates can then use the modulus as
their size parameter.
-/

public section
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- The phase factor used in the norm estimate, including at zero. -/
@[expose] noncomputable def runningCurvaturePhase (r : ℂ) : ℂ :=
  r / (‖r‖ : ℂ)

/-- The real size parameter times the phase recovers the complex parameter. -/
theorem runningCurvature_norm_mul_phase (r : ℂ) :
    (‖r‖ : ℂ) * runningCurvaturePhase r = r := by
  by_cases h : r = 0
  · simp [h, runningCurvaturePhase]
  · unfold runningCurvaturePhase
    rw [mul_comm]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))

/-- Extract a real size for the curvature estimate while retaining its
complex phase in the quadratic remainder. -/
@[expose] noncomputable def RunningCurvatureShell.withComplexRatio
    (S : RunningCurvatureShell) (r : ℂ) : RunningCurvatureShell :=
  { S with
    quadratic := fun q => runningCurvaturePhase r * S.quadratic q
    ratio := ‖r‖ }

/-- The complex full/reference comparison has the same adapted shell
bounds, with the modulus of its relative curvature. -/
theorem DressedSourceAdaptedCurvatureShellBounds.withComplexRatio
    {D : AdaptedInfraredCutoffData} {δ A B K R : ℝ}
    {S : RunningCurvatureShell} (h : DressedSourceAdaptedCurvatureShellBounds D δ A B K R S)
    (r : ℂ) (hr₁ : ‖r‖ ≤ 1) (hr : ‖r‖ * B ≤ δ / 2) :
    DressedSourceAdaptedCurvatureShellBounds D δ A B K R (S.withComplexRatio r) := by
  have hp : ‖runningCurvaturePhase r‖ ≤ 1 := by
    rw [runningCurvaturePhase, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg r)]
    exact div_le_one_of_le₀ le_rfl (norm_nonneg r)
  refine ⟨h.cut_smooth, h.linear_smooth, contDiff_const.mul h.quadratic_smooth,
    h.cut_support, h.cut_jets, ?_, norm_nonneg _, hr₁, hr⟩
  intro q hq
  obtain ⟨hlo, hlin, hquad⟩ := h.denominator q hq
  refine ⟨hlo, hlin, fun u v => ?_⟩
  change ‖shellMultiPartial (fun x => runningCurvaturePhase r * S.quadratic x) (u, v) q‖ ≤ _
  rw [runningMultiPartial_const_mul h.quadratic_smooth, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans (hquad u v)

/-- The reparameterized difference is exactly the complex reciprocal
subtraction, including away from the shell support. -/
theorem RunningCurvatureShell.withComplexRatio_difference
    (S : RunningCurvatureShell) (r : ℂ) (s : ℝ) (q : ℝ × ℝ) :
    (S.withComplexRatio r).difference s q =
      (s : ℂ)⁻¹ * (S.cut (s⁻¹ • q) / (S.linear (s⁻¹ • q) + r * S.quadratic (s⁻¹ • q)) -
        S.cut (s⁻¹ • q) / S.linear (s⁻¹ • q)) := by
  simp only [RunningCurvatureShell.difference, RunningCurvatureShell.withComplexRatio,
    ← mul_assoc, runningCurvature_norm_mul_phase]

/-- The reciprocal subtraction is analytic in the complex curvature
parameter wherever the full denominator is separated from zero. -/
theorem RunningCurvatureShell.withComplexRatio_difference_analyticAt
    (S : RunningCurvatureShell) (s : ℝ) (q : ℝ × ℝ) (r : ℂ)
    (h : S.linear (s⁻¹ • q) + r * S.quadratic (s⁻¹ • q) ≠ 0) :
    AnalyticAt ℂ (fun z => (S.withComplexRatio z).difference s q) r := by
  simp only [RunningCurvatureShell.withComplexRatio_difference]
  have hd : AnalyticAt ℂ (fun z => S.linear (s⁻¹ • q) + z * S.quadratic (s⁻¹ • q)) r :=
    analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  exact analyticAt_const.mul ((analyticAt_const.div hd h).sub analyticAt_const)

end TiltedIsing.Impl.RG

