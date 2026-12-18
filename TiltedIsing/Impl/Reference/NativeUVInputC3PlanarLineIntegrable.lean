-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TorusShell
import all TiltedIsing.Impl.Reference.NativeUVInputC3TorusShell
import TiltedIsing.Impl.RG.ReferenceUVShellMass
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow

/-! # Integrability of the native planar line in the unfolded shell -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The reflected planar native shell is continuous and has finite line mass. -/
theorem nativeUVC3PlanarLine_continuous_integrable (h : ℤ) (ω : Bool) :
    let P x := shellInverseFourierInterpolation (nativeUVC3ShellPropagator h ω) (-x)
    Continuous P ∧ Integrable P := by
  intro P
  let s : ℝ := (2 : ℝ)^h
  have hs : 0 < s := by unfold s; positivity
  have hscale : (2 : ℝ)^(-h) = s⁻¹ := zpow_neg _ _
  have hc₀ : Continuous (nativeUVC3ShellPropagator 0 ω) :=
    (nativeUVC3ShellPropagator_zero_contDiff ω).continuous
  have hc : Continuous (nativeUVC3ShellPropagator h ω) := by
    rw [show nativeUVC3ShellPropagator h ω = fun x =>
        ((s⁻¹ : ℝ) : ℂ) * nativeUVC3ShellPropagator 0 ω (s⁻¹ • x) from
      funext fun x => by rw [nativeUVC3ShellPropagator_rescale h ω x, hscale]]
    have hsmul : Continuous (fun x : ℝ × ℝ => s⁻¹ • x) := by fun_prop
    exact continuous_const.mul (hc₀.comp hsmul)
  have hcs : HasCompactSupport (nativeUVC3ShellPropagator h ω) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2*s)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    have hnorm : 2 ≤ momentumNorm (s⁻¹ • x) := by
      change 2 ≤ momentumNorm (s⁻¹ * x.1, s⁻¹ * x.2)
      rw [momentumNorm_scale x _ (inv_pos.mpr hs), ← div_eq_inv_mul]
      apply (le_div_iff₀ hs).mpr
      exact h.le.trans (momentumProductNorm_le x)
    apply hx
    rw [nativeUVC3ShellPropagator_rescale, hscale, c3Shell_unit_zero_above ω _ hnorm, mul_zero]
  have hP : Continuous P := (continuous_shellInverseFourierInterpolation hc hcs).comp continuous_neg
  refine ⟨hP, ?_⟩
  obtain ⟨C, c, hC, hc, H⟩ := nativeUVC3ShellPropagator_inverse_fourier_decay
  let G (x : ℝ × ℝ) := (1 + ‖x‖)^2 * Real.exp (-(c * √s) * √‖x‖)
  have hG : Integrable G := referenceUV_planar_weight_integrable (c * √s) (by positivity)
  refine (hG.const_mul (C*s)).mono' hP.aestronglyMeasurable (.of_forall fun x => ?_)
  refine (H h ω (-x)).trans ?_
  have hnorm : ‖x‖ ≤ momentumNorm (-x) := by simpa only [norm_neg] using momentumProductNorm_le (-x)
  have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hnorm hs.le)
  rw [Real.sqrt_mul hs.le] at hsqrt
  have he : Real.exp (-c * √(s * momentumNorm (-x))) ≤ Real.exp (-(c * √s) * √‖x‖) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hsqrt hc.le]
  have hm : 1 ≤ (1 + ‖x‖)^2 := one_le_pow₀ (by linarith [norm_nonneg x])
  change C*s*Real.exp (-c * √(s * momentumNorm (-x))) ≤ C*s*G x
  have heg : Real.exp (-(c * √s) * √‖x‖) ≤ G x := by
    unfold G
    exact le_mul_of_one_le_left (Real.exp_nonneg _) hm
  exact mul_le_mul_of_nonneg_left (he.trans heg) (mul_nonneg hC.le hs.le)

end TiltedIsing.Impl.Reference
