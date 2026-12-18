-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarMarkedShellMass
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # Weighted Haar shell mass down to the infrared stopping scale -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- With the two-moment weight at scale `t ≤ 2^h`, an unmarked
finite Fourier shell pays `C * 2^(-h)` in Haar mass. In particular the
bound holds for negative `h`, with constants uniform down to the
stopping condition `cstar ≤ L * 2^h`. -/
theorem referencePlanar_finiteShell_scaledHaarMass
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (ω : Bool) (κ t : ℝ),
        h ≤ M → cstar ≤ L * (2 : ℝ)^h → 0 ≤ κ → κ ≤ κ₀ →
        0 ≤ t → t ≤ (2 : ℝ)^h →
        (∫⁻ z : ReferenceUVSquareTorus L,
          let x := referenceUV_squareCellLift L z
          ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) *
            ‖referenceDensityFiniteTorusShellKernel L hL M h ω x‖ₑ)
        ≤ ENNReal.ofReal (C * (2 : ℝ)^(-h)) := by
  obtain ⟨B, a, hB, ha, hdecay⟩ := referenceUV_finiteShell_decay cstar hcstar
  let G (x : ℝ × ℝ) := (1 + ‖x‖)^2 * Real.exp (-(a/2) * √‖x‖)
  let I := ∫ x, G x
  have hG := referenceUV_planar_weight_integrable (a/2) (by positivity)
  have hI : 0 ≤ I := integral_nonneg (fun _ => by unfold G; positivity)
  refine ⟨B * (I+1), a/4, by positivity, by positivity, ?_⟩
  intro L _ hL M h ω κ t hh hstop hκ hκ₀ ht hts
  let s := (2 : ℝ)^h
  have hs : 0 < s := by unfold s; positivity
  let F (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) *
    ‖referenceDensityFiniteTorusShellKernel L hL M h ω x‖ₑ
  let H (x : ℝ × ℝ) := B*s*G (s • x)
  have hH : Integrable H := (hG.comp_smul hs.ne').const_mul _
  have hH₀ : ∀ x, 0 ≤ H x := fun _ => by unfold H G; positivity
  have hW : Continuous (fun x : ℝ × ℝ => referenceUV_steinerEdgeWeight κ (t • x) 0) := by
    simp only [referenceUV_steinerEdgeWeight, dist_zero_right]
    fun_prop
  have hT : Continuous (referenceDensityFiniteTorusShellKernel L hL M h ω) := by
    unfold referenceDensityFiniteTorusShellKernel referenceDensityTorusRawFourierPhase
    fun_prop
  have hF : Measurable F := hW.measurable.ennreal_ofReal.mul hT.measurable.enorm
  change (∫⁻ z, F (referenceUV_squareCellLift L z)) ≤ _
  rw [(referenceUV_squareCellLift_preserving L).lintegral_comp hF]
  calc
    _ ≤ ∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (L / 2), ENNReal.ofReal (H x) := by
      apply setLIntegral_mono' measurableSet_closedBall
      intro x hx
      have hx' : ‖x‖ ≤ L/2 := by simpa [dist_zero_right] using hx
      have hn : ‖t • x‖ ≤ s * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_right hts (norm_nonneg _)
      have he : 2*κ*√‖t • x‖ ≤ (a/2)*√(s*‖x‖) :=
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
      unfold F
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by unfold referenceUV_steinerEdgeWeight; positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [referenceUV_steinerEdgeWeight, dist_zero_right]
      calc
        _ ≤ ((1+s*‖x‖)^2 * Real.exp ((a/2)*√(s*‖x‖))) *
              (B*s * Real.exp (-a * √(s*‖x‖))) := by
          apply mul_le_mul _ (hdecay L hL M h ω x hh hstop hx') (norm_nonneg _) (by positivity)
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
            (Real.exp_le_exp.mpr he) (Real.exp_nonneg _) (by positivity)
        _ = H x := by
          unfold H G
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs,
            show -(a/2)*√(s*‖x‖) = a/2*√(s*‖x‖) + -a*√(s*‖x‖) by ring,
            Real.exp_add]
          ring
    _ ≤ ∫⁻ x, ENNReal.ofReal (H x) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (B * I * s⁻¹) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hH (ae_of_all _ hH₀)]
      unfold H
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hs.le),
        show Module.finrank ℝ (ℝ × ℝ) = 2 by simp, smul_eq_mul]
      change ENNReal.ofReal (B*s*((s^2)⁻¹*I)) = _
      congr 1
      field_simp
    _ ≤ _ := by
      rw [zpow_neg]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

end TiltedIsing.Impl.RG
