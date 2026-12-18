-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeCutoffDensity
public import TiltedIsing.Impl.Reference.GMT17NativeCutoffs
public import TiltedIsing.Impl.Reference.GMT20FiniteModelParameters
import TiltedIsing.Impl.RG.InfraredShellInstanceTransition
import Mathlib.Tactic

/-! # Scalar Gevrey bounds and the radius-one chart for Appendix C -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open GMT17NativeShell TiltedIsing.Impl.RG
open scoped ContDiff

theorem cdf_affine_smooth (a b : ℝ) :
    ContDiff ℝ ∞ (fun x => cdf (a * x + b)) := by
  apply cdf_smooth.comp
  fun_prop

private theorem cdf_affine_bound {A B : ℝ}
    (h : ∀ n x, ‖iteratedDeriv n cdf x‖ ≤ A * B ^ n * (n.factorial : ℝ) ^ 2)
    (a b : ℝ) (n : ℕ) (x : ℝ) :
    ‖iteratedDeriv n (fun y => cdf (a * y + b)) x‖ ≤
      A * (|a| * B) ^ n * (n.factorial : ℝ) ^ 2 := by
  have hsm : ContDiff ℝ n (fun y => cdf (y + b)) := by
    apply cdf_smooth.of_le (by simp) |>.comp
    fun_prop
  rw [iteratedDeriv_comp_const_mul hsm, iteratedDeriv_comp_add_const, norm_mul, norm_pow,
    Real.norm_eq_abs a, mul_pow]
  calc
    _ ≤ |a| ^ n * (A * B ^ n * (n.factorial : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (h n _) (by positivity)
    _ = _ := by ring

private theorem topFactor_eq_product (x : ℝ) :
    topFactor x = cdf (width⁻¹ * x + Real.pi / 2 / width) *
      cdf (-width⁻¹ * x + Real.pi / 2 / width) := by
  unfold topFactor theta
  rw [add_div, add_div]
  simp only [div_eq_mul_inv, neg_mul]
  rw [mul_comm x]

theorem topFactor_smooth : ContDiff ℝ ∞ topFactor := by
  rw [show topFactor = _ from funext topFactor_eq_product]
  exact (cdf_affine_smooth ..).mul (cdf_affine_smooth ..)

/-- The one-coordinate top lift satisfies the scalar (C.1) bound. -/
theorem topFactor_gevrey :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ n x,
      ‖iteratedDeriv n topFactor x‖ ≤ A * B ^ n * (n.factorial : ℝ) ^ 2 := by
  obtain ⟨A, B, hA, hB, h⟩ := cdf_gevrey
  let R := |width⁻¹| * B
  have hR : 0 < R := mul_pos (abs_pos.mpr (inv_ne_zero width_pos.ne')) (by linarith)
  refine ⟨A * A, 2 * R, mul_pos (by linarith) (by linarith), by positivity, ?_⟩
  have hp := shellScalar_product_gevrey_bound
    (fun x => cdf (width⁻¹ * x + Real.pi / 2 / width))
    (fun x => cdf (-width⁻¹ * x + Real.pi / 2 / width))
    (cdf_affine_smooth ..) (cdf_affine_smooth ..) A R A R
    (by linarith) hR (by linarith) hR
    (by intro n x; exact cdf_affine_bound h ..)
    (by intro n x; simpa [R] using cdf_affine_bound h (-width⁻¹) _ n x)
  intro n x
  have he : topFactor = _ := funext topFactor_eq_product
  rw [he]
  simpa only [Pi.mul_def, max_self] using hp n x

/-- Appendix C's central radius profile in the chart with plateau radius one.
The affine argument is obtained from the fixed width π/6. -/
noncomputable def chartProfile : GMT20AdmissibleProfile where
  toFun r := cdf (-2 * r + 3)
  smooth := cdf_affine_smooth (-2) 3
  nonneg r := (cdf_range _).1
  le_one r := (cdf_range _).2
  eq_one r hr := cdf_one (by linarith)
  eq_zero r hr := cdf_zero (by linarith)
  antitone := fun _ _ hab => cdf_mono (by linarith)
  gevrey := by
    obtain ⟨A, B, hA, hB, h⟩ := cdf_gevrey
    let C := max A (2 * B)
    have hC : 0 < C := (show 0 < A by linarith).trans_le (le_max_left _ _)
    refine ⟨C, hC, fun n r => ?_⟩
    have hh := cdf_affine_bound h (-2) 3 n r
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
    apply hh.trans
    have hR : 0 ≤ 2 * B := by positivity
    have hp : (2 * B) ^ n ≤ C ^ n := pow_le_pow_left₀ hR (le_max_right _ _) n
    have hbase : A * (2 * B) ^ n ≤ C * C ^ n :=
      mul_le_mul (le_max_left _ _) hp (pow_nonneg hR _) hC.le
    exact mul_le_mul_of_nonneg_right (hbase.trans_eq (pow_succ' C n).symm) (by positivity)

theorem chartProfile_eq_theta {r : ℝ} (hr : 0 ≤ r) :
    chartProfile r = theta width (Real.pi / 3 * r) := by
  rw [theta_of_nonneg width_pos width_le_half_pi (by positivity)]
  change cdf (-2 * r + 3) = cdf ((Real.pi / 2 - Real.pi / 3 * r) / (Real.pi / 6))
  congr 1
  field_simp [Real.pi_ne_zero]
  ring

end TiltedIsing.Impl.Reference.GMT17Native
