-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSampling
import Mathlib.Tactic

/-! # The enlarged circular plateau fits the physical momentum chart -/

public section
namespace TiltedIsing.Impl.RG

/-- The Euclidean operator norm of inverse adaptation costs at most
two relative to the product norm used in the shell data. -/
theorem jetAdaptedMomentumInverse_norm_le (D : AdaptedInfraredCutoffData) :
    ‖jetAdaptedMomentumInverse D‖ ≤ 2 * ‖D.A.symm.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  let q := D.A.symm (z.re, z.im)
  change ‖Complex.equivRealProdCLM.symm q‖ ≤ 2 * ‖D.A.symm.toContinuousLinearMap‖ * ‖z‖
  have hs : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hq : ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖z‖ := by
    refine (D.A.symm.toContinuousLinearMap.le_opNorm (z.re, z.im)).trans ?_
    gcongr
    rw [← jetKernelOneStep_momentumNorm]
    exact momentumProductNorm_le _
  calc
    _ = momentumNorm q := by
      rw [← jetKernelOneStep_momentumNorm]
      rfl
    _ ≤ Real.sqrt 2 * ‖q‖ := momentumNorm_le_sqrt_two_mul_productNorm q
    _ ≤ 2 * ‖q‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq (by norm_num)

private theorem shellLocalRadius_le_half (D : ShellDispersionData) (w : Fin 2) :
    shellLocalRadius D w ≤ 1 / 2 := by
  have hR : 0 < shellLocalRadius D w := shellLocalRadius_pos D w
  unfold shellLocalRadius at *
  have hn : (shellLocalRadiusSet D w).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty, zero_div] at hR
    exact (lt_irrefl 0) hR
  have hsup : sSup (shellLocalRadiusSet D w) ≤ 1 :=
    csSup_le hn fun r hr => hr.2
  linarith

/-- The standing adapted chart hypotheses suffice for the larger
sampling plateau at every scale. No further cutoff hypothesis is needed. -/
theorem jetEnlargedSamplingRadius_valid_of_adaptedCutoff (D : AdaptedInfraredCutoffData)
    (h : ℕ) :
    0 < jetEnlargedSamplingRadius D h ∧ 2 * jetEnlargedSamplingRadius D h < Real.pi := by
  apply jetEnlargedSamplingRadius_chart
  have hs : 0 < infraredScale D.shell h := div_pos D.shell.dStar.property (by positivity)
  have hle : infraredScale D.shell h ≤ D.shell.dStar.val := infraredScale_le_dStar D.shell h
  have hm := D.adapted_chart_margin.trans_le
    ((min_le_left _ _).trans (shellLocalRadius_le_half D.shell.toShellDispersionData 0))
  calc
    _ ≤ (2 * ‖D.A.symm.toContinuousLinearMap‖) * (4 * infraredScale D.shell h) :=
      mul_le_mul_of_nonneg_right (jetAdaptedMomentumInverse_norm_le D) (by positivity)
    _ ≤ (2 * ‖D.A.symm.toContinuousLinearMap‖) * (4 * D.shell.dStar.val) := by
      gcongr
    _ < _ := by linarith [Real.pi_gt_three]

/-- The enlarged radius also preserves separation of the Fermi charts. -/
theorem jetEnlargedSamplingRadius_separated (D : AdaptedInfraredCutoffData)
    (h : ℕ) :
    2 * jetEnlargedSamplingRadius D h <
      momentumTorusDistance (D.shell.p 0) (D.shell.p 1) := by
  have hs : 0 < infraredScale D.shell h := div_pos D.shell.dStar.property (by positivity)
  have hle : infraredScale D.shell h ≤ D.shell.dStar.val := infraredScale_le_dStar D.shell h
  have hzero := D.shell.zero_separation
  have hsep := D.adapted_separation_margin
  have ha : ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell h) ≤
      (2 * ‖D.A.symm.toContinuousLinearMap‖) * (4 * D.shell.dStar.val) :=
    mul_le_mul (jetAdaptedMomentumInverse_norm_le D) (by linarith)
      (by positivity) (by positivity)
  unfold jetEnlargedSamplingRadius
  rcases le_total 1 ‖jetAdaptedMomentumInverse D‖ with hm | hm
  · rw [max_eq_right hm]
    linarith
  · rw [max_eq_left hm]
    linarith

end TiltedIsing.Impl.RG
