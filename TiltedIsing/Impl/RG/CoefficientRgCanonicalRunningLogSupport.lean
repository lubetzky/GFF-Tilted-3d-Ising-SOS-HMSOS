-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCanonicalReciprocalCover
public import TiltedIsing.Impl.RG.CoefficientRgCanonicalReciprocalShape
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCausalNormalization
public import TiltedIsing.Impl.RG.CriticalFlowMatchingShell
import Mathlib.Tactic

/-! # The physical cutoff and support of the running curvature logarithm -/

public section

namespace TiltedIsing.Impl.RG

/-- The curvature part of the quadratic-absorption logarithm on one
Fermi chart (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). It is supported on the remaining
adapted cutoff. At the Fermi point the linear vanishing estimate gives
the continuous extension zero. -/
@[expose] noncomputable def coefficientRgRunningCurvatureLog
    (D : AdaptedInfraredCutoffData) (j : ℕ) (w : Fin 2) (Z z : ℝ)
    (q : ℝ × ℝ) : ℂ :=
  if q = 0 then 0 else
    let L := linearDispersion D.shell w q
    let E := localDispersion D.shell w q - L
    let u := (z : ℂ) * (adaptedInfraredCutoff D j q : ℂ)
    Complex.log (1 + u * L / (L + E / (Z : ℂ))) - Complex.log (1 + u)

private theorem shellLocalRadius_le_half_for_log (D : ShellDispersionData) (w : Fin 2) :
    shellLocalRadius D w ≤ 1 / 2 := by
  have hR := shellLocalRadius_pos D w
  unfold shellLocalRadius at *
  have hn : (shellLocalRadiusSet D w).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty, zero_div] at hR
    exact (lt_irrefl 0) hR
  have hsup : sSup (shellLocalRadiusSet D w) ≤ 1 :=
    csSup_le hn fun _ hr => hr.2
  linarith

/-- The remaining cutoff vanishes outside the physical ball of radius
`2 * s_j * ‖A⁻¹‖` (§5.4.3 [`sec:physical-matching`]). -/
theorem adaptedInfraredCutoff_zero_of_physicalRadius
    (D : AdaptedInfraredCutoffData) (j : ℕ)
    {q : ℝ × ℝ} (hq : 2 * infraredScale D.shell j * ‖D.A.symm.toContinuousLinearMap‖ < ‖q‖) :
    adaptedInfraredCutoff D j q = 0 := by
  let s := infraredScale D.shell j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hA : ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := calc
    ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
    _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ :=
      D.A.symm.toContinuousLinearMap.le_opNorm (D.A q)
    _ ≤ _ := mul_le_mul_of_nonneg_left (momentumProductNorm_le _) (norm_nonneg _)
  have hlow : 2 * s ≤ momentumNorm (D.A q) := by
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_left h.le (norm_nonneg D.A.symm.toContinuousLinearMap)
    linarith only [hA, hq, hmul,
      show ‖D.A.symm.toContinuousLinearMap‖ * (2 * s) =
        2 * s * ‖D.A.symm.toContinuousLinearMap‖ by ring]
  have harg : momentumNorm (D.A (s⁻¹ • q)) = momentumNorm (D.A q) / s := by
    rw [D.A.map_smul]
    have hv : s⁻¹ • D.A q = ((D.A q).1 / s, (D.A q).2 / s) := by
      apply Prod.ext
      · change s⁻¹ * (D.A q).1 = (D.A q).1 / s
        rw [div_eq_mul_inv, mul_comm]
      · change s⁻¹ * (D.A q).2 = (D.A q).2 / s
        rw [div_eq_mul_inv, mul_comm]
    rw [hv, momentumNorm_div _ _ hs]
  apply D.shell.chi_zero
  change 2 ≤ momentumNorm (D.A (s⁻¹ • q))
  rw [harg]
  exact (le_div_iff₀ hs).mpr hlow

/-- The same physical radius contains the closed support. -/
theorem adaptedInfraredCutoff_closedSupport_le_physicalRadius
    (D : AdaptedInfraredCutoffData) (j : ℕ) {q : ℝ × ℝ}
    (hq : q ∈ closure (Function.support (adaptedInfraredCutoff D j))) :
    ‖q‖ ≤ 2 * infraredScale D.shell j * ‖D.A.symm.toContinuousLinearMap‖ := by
  refine closure_minimal ?_ (isClosed_le continuous_norm continuous_const) hq
  intro x hx
  change ‖x‖ ≤ _
  by_contra! h
  exact hx (adaptedInfraredCutoff_zero_of_physicalRadius D j h)

/-- The adapted cutoff at scale `j` fits in a physical product-norm ball
of radius `2 * s_j * ‖A⁻¹‖`. This is also a support radius for its
curvature logarithm (§5.4.3 [`sec:physical-matching`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem coefficientRgRunningCurvatureLog_zero_of_radius
    (D : AdaptedInfraredCutoffData) (j : ℕ) (w : Fin 2) (Z z : ℝ)
    {q : ℝ × ℝ} (hq : 2 * infraredScale D.shell j * ‖D.A.symm.toContinuousLinearMap‖ < ‖q‖) :
    coefficientRgRunningCurvatureLog D j w Z z q = 0 := by
  simp [coefficientRgRunningCurvatureLog, adaptedInfraredCutoff_zero_of_physicalRadius D j hq]

/-- The support-plus-mesh condition for the physical running-log chart
holds once the reciprocal cells have mesh less than `π - 1/2`.
The result covers each dyadic scale with the same mesh threshold
(§5.4.1 [`sec:infrared-scales`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem coefficientRgRunningCurvatureLog_radius_add_mesh_lt_pi
    (D : AdaptedInfraredCutoffData) (j : ℕ) {δ : ℝ} (hδ : δ < Real.pi - 1 / 2) :
    2 * infraredScale D.shell j * ‖D.A.symm.toContinuousLinearMap‖ + δ < Real.pi := by
  have hs : infraredScale D.shell j ≤ D.shell.dStar.val := by
    apply div_le_self D.shell.dStar.property.le
    exact one_le_pow₀ (by norm_num)
  have hm := D.adapted_chart_margin.trans_le (min_le_left _ _)
  have hr := shellLocalRadius_le_half_for_log D.shell.toShellDispersionData 0
  have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num : 0 ≤ (2 : ℝ)))
    (norm_nonneg D.A.symm.toContinuousLinearMap)
  linarith

end TiltedIsing.Impl.RG
