-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInputRevised
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Positivity

/-! # Weighted variation controls the finite-period retained Fourier tests -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The weighted variation controls the unweighted variation on the same period cell. -/
theorem one_le_weightV2 (D : AdaptedInfraredCutoffData) {c : ℝ} (hc : 0 ≤ c)
    (L : ℝ) {k : ℕ} (x : RelV2 k) : 1 ≤ weightV2 D c L x := by
  classical
  unfold weightV2
  dsimp only
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply one_le_mul_of_one_le_of_one_le
  · exact one_le_pow₀ (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  · apply Real.one_le_exp
    apply mul_nonneg hc
    apply Real.sInf_nonneg
    rintro _ ⟨p, parent, _, rfl⟩
    exact Finset.sum_nonneg fun i _ => by split <;> positivity

/-- In the exact Fourier projection, both real tests have modulus at most one.
The coefficient in front of the variation bound keeps the original Haar and field factors. -/
theorem enorm_projectionV2_le_weightedVariation (D : AdaptedInfraredCutoffData)
    {c : ℝ} (hc : 0 ≤ c) (L : ℝ) {f m : ℕ} (q : Fin f → ℝ × ℝ) (p : Fin m → ℝ × ℝ)
    (μ : MeasuresV2 (f + m)) :
    ‖projectionV2 L q p μ‖ₑ ≤
      ‖(f.factorial : ℂ) * (L : ℂ)^2 / (L : ℂ)^(2*f)‖ₑ *
        (2 * tvV2 D c L univ μ) := by
  classical
  unfold projectionV2
  dsimp only
  split
  · rw [enorm_mul]
    apply mul_le_mul' le_rfl
    let V := tvV2 D c L univ μ
    have hTest (F : RelV2 (f + m) → ℝ) (hF : ∀ x, |F x| ≤ 1) :
        ‖∫ᵛ x, F x ∂•μ‖ₑ ≤ V := by
      refine VectorMeasure.enorm_integral_le_lintegral_enorm.trans ?_
      simp only [ContinuousLinearMap.opENorm_lsmul, one_mul]
      rw [show V = ∫⁻ x, weightV2 D c L x ∂μ.variation from setLIntegral_univ _]
      apply lintegral_mono
      intro x
      refine le_trans ?_ (one_le_weightV2 D hc L x)
      change ‖F x‖ₑ ≤ 1
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hF x)
    refine (enorm_add_le _ _).trans ?_
    have hI : ‖Complex.I‖ₑ = 1 := by rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one]
    rw [enorm_mul, hI, one_mul, two_mul]
    apply add_le_add <;> apply hTest
    · intro x
      exact (Complex.abs_re_le_norm _).trans (by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
    · intro x
      exact (Complex.abs_im_le_norm _).trans (by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
  · simp

end TiltedIsing.Impl.RG.Weak51
