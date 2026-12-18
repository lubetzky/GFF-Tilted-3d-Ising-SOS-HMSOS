-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVShellMass
public import TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import TiltedIsing.Impl.RG.ReferenceUVShellDecay
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # Weighted planar shell masses outside the central chart -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Uniform weighted shell mass away from a ball of radius `R`.
Taking `R = L/2` bounds the noncentral planar displacements in the
square-torus comparison. Taking `R = 0` also bounds the full line mass. -/
theorem referencePlanar_shell_weightedTailMass :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (h : ℤ) (ω : Bool) (κ t R : ℝ),
      0 ≤ κ → κ ≤ κ₀ → 0 ≤ t → t ≤ (2 : ℝ)^h →
      (∫⁻ x : ℝ × ℝ in {x | R ≤ ‖x‖},
        ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) *
          ‖shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h ω) (-x)‖ₑ) ≤
        ENNReal.ofReal (C * (2 : ℝ)^(-h) * Real.exp (-c * √((2 : ℝ)^h * R))) := by
  obtain ⟨B, a, hB, ha, hdecay⟩ := referenceDensityShellProfilePropagator_inverse_fourier_decay
  let G (x : ℝ × ℝ) := (1 + ‖x‖)^2 * Real.exp (-(a/2) * √‖x‖)
  let I := ∫ x, G x
  have hG : Integrable G := referenceUV_planar_weight_integrable (a/2) (by positivity)
  have hI : 0 ≤ I := integral_nonneg (fun _ => by unfold G; positivity)
  refine ⟨B * (I+1), a/4, a/8, by positivity, by positivity, by positivity, ?_⟩
  intro h ω κ t R hκ hκ₀ ht hts
  let s := (2 : ℝ)^h
  have hs : 0 < s := by unfold s; positivity
  let H (x : ℝ × ℝ) := (B*s*Real.exp (-(a/4)*√(s*R))) * G (s • x)
  have hH : Integrable H := (hG.comp_smul hs.ne').const_mul _
  have hH₀ : ∀ x, 0 ≤ H x := fun _ => by unfold H G; positivity
  calc
    _ ≤ ∫⁻ x in {x : ℝ × ℝ | R ≤ ‖x‖}, ENNReal.ofReal (H x) := by
      apply setLIntegral_mono' (measurableSet_le measurable_const continuous_norm.measurable)
      intro x hx
      have hx' : R ≤ ‖x‖ := hx
      have hn : ‖t • x‖ ≤ s * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_right hts (norm_nonneg _)
      have he : 2*κ*√‖t • x‖ ≤ (a/4)*√(s*‖x‖) :=
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
      have hR : √(s*R) ≤ √(s*‖x‖) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hx' hs.le)
      have hP := hdecay h ω (-x)
      have hnorm : ‖x‖ ≤ momentumNorm (-x) := by
        rw [← norm_neg x]
        exact momentumProductNorm_le _
      have hP' : ‖shellInverseFourierInterpolation
          (referenceDensityShellProfilePropagator h ω) (-x)‖ ≤
          B*s*Real.exp (-a*√(s*‖x‖)) := by
        apply hP.trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hnorm hs.le)) (neg_nonpos.mpr ha.le))
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by unfold referenceUV_steinerEdgeWeight; positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [referenceUV_steinerEdgeWeight, dist_zero_right]
      calc
        _ ≤ ((1+s*‖x‖)^2 * Real.exp ((a/4)*√(s*‖x‖))) *
              (B*s * Real.exp (-a * √(s*‖x‖))) := by
          apply mul_le_mul _ hP' (norm_nonneg _) (by positivity)
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
            (Real.exp_le_exp.mpr he) (Real.exp_nonneg _) (by positivity)
        _ = B*s*(1+s*‖x‖)^2 * Real.exp (-(3*a/4)*√(s*‖x‖)) := by
          rw [show -(3*a/4)*√(s*‖x‖) = a/4*√(s*‖x‖) + -a*√(s*‖x‖) by ring,
            Real.exp_add]
          ring
        _ ≤ H x := by
          unfold H G
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
          rw [show B*s*Real.exp (-(a/4)*√(s*R)) *
            ((1+s*‖x‖)^2 * Real.exp (-(a/2)*√(s*‖x‖))) =
            B*s*(1+s*‖x‖)^2 * Real.exp (-(a/4)*√(s*R) - (a/2)*√(s*‖x‖)) by
              rw [sub_eq_add_neg, Real.exp_add]; ring_nf]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hR)]
    _ ≤ ∫⁻ x, ENNReal.ofReal (H x) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (B * I * s⁻¹ * Real.exp (-(a/4)*√(s*R))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hH (ae_of_all _ hH₀)]
      unfold H
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hs.le),
        show Module.finrank ℝ (ℝ × ℝ) = 2 by simp, smul_eq_mul]
      change ENNReal.ofReal (B*s*Real.exp (-(a/4)*√(s*R))*((s^2)⁻¹*I)) = _
      congr 1
      field_simp
    _ ≤ _ := by
      rw [zpow_neg]
      apply ENNReal.ofReal_le_ofReal
      gcongr
      linarith

end TiltedIsing.Impl.RG
