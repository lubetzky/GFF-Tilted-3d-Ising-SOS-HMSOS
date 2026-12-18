-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PlanarLineIntegrable
public import TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellMass

/-! # Weighted planar Haar mass of a native selected line -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The native planar line has inverse-scale mass with a uniform spatial
reserve. The bound integrates over the entire unfolded tree coordinate. -/
theorem nativeUVC3PlanarLine_weightedMass :
    ∃ κ₀ B : ℝ, 0 < κ₀ ∧ 0 < B ∧ ∀ h : ℤ, 0 ≤ h → ∀ ω κ, κ ≤ κ₀ →
      let P (x : ℝ × ℝ) :=
        referenceUV_steinerEdgeWeight κ x 0 *
          ‖shellInverseFourierInterpolation (nativeUVC3ShellPropagator h ω) (-x)‖
      Integrable P ∧ (∫⁻ x, ENNReal.ofReal (P x)) ≤ ENNReal.ofReal (B * (2 : ℝ)^(-h)) := by
  obtain ⟨C, a, hC, ha, hdec⟩ := nativeUVC3ShellPropagator_inverse_fourier_decay
  let G (x : ℝ × ℝ) := (1 + ‖x‖)^2 * Real.exp (-(a / 2) * Real.sqrt ‖x‖)
  let I := ∫ x, G x
  have hG : Integrable G := referenceUV_planar_weight_integrable (a / 2) (by positivity)
  have hI : 0 ≤ I := integral_nonneg (fun _ => by unfold G; positivity)
  refine ⟨a/4, C*(I+1), by positivity, by positivity, ?_⟩
  intro h hh ω κ hκ P
  let s : ℝ := (2 : ℝ)^h
  have hs : 0 < s := by unfold s; positivity
  have hs₁ : 1 ≤ s := one_le_zpow₀ (by norm_num) hh
  have hM : Integrable (fun x : ℝ × ℝ => (C*s) * G (s • x)) :=
    (hG.comp_smul hs.ne').const_mul _
  have hP (x : ℝ × ℝ) : 0 ≤ P x := by unfold P referenceUV_steinerEdgeWeight; positivity
  have hdom (x : ℝ × ℝ) : P x ≤ (C*s) * G (s • x) := by
    have hn : ‖x‖ ≤ momentumNorm (-x) := by simpa only [norm_neg] using momentumProductNorm_le (-x)
    have hd := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hn hs.le)
    have hdec' : ‖shellInverseFourierInterpolation (nativeUVC3ShellPropagator h ω) (-x)‖ ≤
        (C*s) * Real.exp (-a * √(s * ‖x‖)) :=
      (hdec h ω (-x)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hd (by linarith))) (by positivity))
    have hsx : ‖x‖ ≤ s * ‖x‖ := le_mul_of_one_le_left (norm_nonneg _) hs₁
    have hw : referenceUV_steinerEdgeWeight κ x (0 : ℝ × ℝ) ≤
        (1+s*‖x‖)^2 * Real.exp ((a/2) * √(s*‖x‖)) := by
      unfold referenceUV_steinerEdgeWeight
      rw [dist_zero_right]
      refine mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [hsx]) _)
        ?_ (Real.exp_nonneg _) (by positivity)
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (a/2) * √‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsx) (by positivity)
    calc
      _ ≤ ((1+s*‖x‖)^2 * Real.exp ((a/2) * √(s*‖x‖))) *
          ((C*s) * Real.exp (-a * √(s*‖x‖))) :=
        mul_le_mul hw hdec' (norm_nonneg _) (by positivity)
      _ = (C*s) * G (s • x) := by
        unfold G
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        rw [show -((a / 2)) * √(s * ‖x‖) =
          -a * √(s * ‖x‖) + (a / 2) * √(s * ‖x‖) by ring, Real.exp_add]
        ring
  have hPm : Continuous P := by
    unfold P referenceUV_steinerEdgeWeight
    exact (by fun_prop : Continuous (fun x : ℝ × ℝ => (1+dist x 0)^2 * Real.exp (2*κ*√(dist x 0)))).mul
      (nativeUVC3PlanarLine_continuous_integrable h ω).1.norm
  have hPI : Integrable P := hM.mono' hPm.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_of_nonneg (hP x)]; exact hdom x)
  refine ⟨hPI, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hPI (.of_forall hP)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∫ x, (C*s) * G (s • x) := integral_mono hPI hM hdom
    _ = (C*I)*s⁻¹ := by
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hs.le)]
      rw [show Module.finrank ℝ (ℝ × ℝ) = 2 by simp, smul_eq_mul]
      change C*s*((s^2)⁻¹*I) = _
      field_simp
    _ ≤ _ := by
      rw [zpow_neg]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (inv_nonneg.mpr hs.le)

end TiltedIsing.Impl.Reference
