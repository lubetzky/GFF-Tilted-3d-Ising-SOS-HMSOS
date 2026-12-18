-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSamplingBounds
public import TiltedIsing.Impl.RG.JetKernelTrimGeometry
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Tactic

/-!
# Absolute sampling rows in the actual trimming convention
 The Gevrey bound is transported from translated
lattice points to `z-y`, and from the Euclidean weight to the product
norm used by the diameter. This is a uniform real-offset bound.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- The continuous inverse transform of an integrable symbol is
continuous, with the manuscript's angular normalization. -/
theorem jetInverseFourier_continuous {f : ℝ × ℝ → ℂ}
    (hf : Integrable f) : Continuous (shellInverseFourierInterpolation f) := by
  have hc := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (L := momentumPairingCLM.toLinearMap₁₂) (by fun_prop) hf
  have he : shellInverseFourierInterpolation f = fun x : ℝ × ℝ =>
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
        VectorFourier.fourierIntegral Real.fourierChar volume
          momentumPairingCLM.toLinearMap₁₂ f
          (-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi)) :=
    funext (shellInverseFourierInterpolation_eq_scaledFourierIntegral f)
  rw [he]
  have hscale : Continuous (fun x : ℝ × ℝ =>
      (-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi))) := by fun_prop
  exact (hc.comp hscale).const_smul (((2 * Real.pi) ^ 2 : ℝ)⁻¹)

/-- The sampling kernel is continuous at every real interpolation
point; no Taylor-parameter measurability premise is needed. -/
theorem jetSampling_continuous (D : InfraredShellData) (k : ℕ) :
    Continuous (shellInverseFourierInterpolation (renormalizedExternalCutoff D k)) :=
  jetInverseFourier_continuous
    ((renormalizedExternalCutoff_contDiff D k).continuous.integrable_of_hasCompactSupport
      ((isCompact_closedBall (0 : ℝ × ℝ) (4 * infraredScale D k)).of_isClosed_subset
        isClosed_closure (closure_minimal (renormalizedExternalCutoff_support D k)
          Metric.isClosed_closedBall)))

/-- The actual sampling rows `z-y`, weighted in the diameter's product
norm and at the actual shell scale, have a uniform extended mass. -/
theorem jetSampling_row_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (D : InfraredShellData) (k : ℕ),
      2 * infraredScale D k ≤ 1 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ c → ∀ z : ℝ × ℝ,
      (∑' y : ℤ × ℤ,
        ‖shellInverseFourierInterpolation (renormalizedExternalCutoff D k)
          (z - rgIntegerDisplacement y)‖ₑ *
          ENNReal.ofReal (Real.exp (κ * Real.sqrt
            (infraredScale D k * ‖z - rgIntegerDisplacement y‖)))) ≤
        ENNReal.ofReal C := by
  obtain ⟨C, c, hC, hc, hb⟩ := jetSampling_realOffset_bound
  refine ⟨C, c, hC, hc, ?_⟩
  intro D k hd κ hκ hκc z
  let row := fun y : ℤ × ℤ =>
    ‖shellInverseFourierInterpolation (renormalizedExternalCutoff D k)
      (rgIntegerDisplacement y + z)‖ *
      Real.exp (κ * Real.sqrt (2 * infraredScale D k *
        momentumNorm (rgIntegerDisplacement y + z)))
  have hr := hb D k hd κ hκc z
  have he (y : ℤ × ℤ) : z - rgIntegerDisplacement (-y) =
      rgIntegerDisplacement y + z := by
    ext <;> simp [rgIntegerDisplacement] <;> ring
  rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
  calc
    _ ≤ ∑' y : ℤ × ℤ, ENNReal.ofReal (row y) := by
      apply ENNReal.tsum_le_tsum
      intro y
      simp only [show (Equiv.neg (ℤ × ℤ)) y = -y from rfl, he]
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      dsimp only [row]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hκ
      apply Real.sqrt_le_sqrt
      have hs : 0 ≤ infraredScale D k :=
        (div_pos D.dStar.property (by positivity : (0 : ℝ) < 2 ^ k)).le
      calc
        _ ≤ infraredScale D k * momentumNorm (rgIntegerDisplacement y + z) :=
          mul_le_mul_of_nonneg_left (momentumProductNorm_le _) hs
        _ ≤ _ := by
          have hn := (norm_nonneg (rgIntegerDisplacement y + z)).trans
            (momentumProductNorm_le (rgIntegerDisplacement y + z))
          nlinarith
    _ = ENNReal.ofReal (∑' y, row y) :=
      (ENNReal.ofReal_tsum_of_nonneg
        (fun y => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hr.1).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hr.2

end TiltedIsing.Impl.RG
