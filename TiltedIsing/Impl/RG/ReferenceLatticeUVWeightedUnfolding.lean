-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVWeightedPlanar
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import TiltedIsing.Impl.RG.ReferenceLatticeShellProductTrace

/-! # Weighted unfolding on a period cell -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory
open scoped ENNReal

/-- A nonnegative weight on a period cell that is bounded by the planar
weight at every reflected image can be unfolded against an image sum. -/
theorem referenceLatticePeriod_lintegral_weighted_reflected_images_le
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (f w : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) (hw : Measurable w)
    (v : ℝ × ℝ → ℝ≥0∞)
    (hv : ∀ x n, v x ≤ w (-x + referenceLatticePeriodHom B n)) :
    (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
      v x * ∑' n : ℤ × ℤ, f (-x + referenceLatticePeriodHom B n)) ≤
      ∫⁻ x, w x * f x := by
  calc
    _ ≤ ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
        ∑' n : ℤ × ℤ, (w (-x + referenceLatticePeriodHom B n) *
          f (-x + referenceLatticePeriodHom B n)) := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro n
      gcongr
      exact hv x n
    _ = _ := referenceLatticePeriod_lintegral_reflected_images B hB _ (hw.mul hf)

/-- A cell weight dominated by every planar image transfers a weighted
planar shell bound to the periodized shell kernel. -/
theorem referenceLatticeTorusShellImageKernel_weighted_lintegral_le
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (h : ℤ) (ω : Bool) (w : ℝ × ℝ → ℝ≥0∞) (hw : Measurable w)
    (v : ℝ × ℝ → ℝ≥0∞)
    (hv : ∀ x n, v x ≤ w (-x + referenceLatticePeriodHom B n)) :
    (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
      v x * ‖referenceLatticeTorusShellImageKernel χ B h ω x‖ₑ) ≤
      ∫⁻ x, w x * ‖shellInverseFourierInterpolation
        (referenceLatticeShellProfilePropagator χ h ω) x‖ₑ := by
  let F := shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h ω)
  have hm : Measurable (fun x => ‖F x‖ₑ) :=
    (TiltedIsing.Impl.Reference.continuous_shellInverseFourierInterpolation
      (referenceLatticeShellProfilePropagator_contDiff χ h ω).continuous
      (referenceLatticeShellProfilePropagator_hasCompactSupport χ h ω)).enorm.measurable
  calc
    _ ≤ ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
        v x * ∑' n : ℤ × ℤ, ‖F (-x + referenceLatticePeriodHom B n)‖ₑ := by
      apply lintegral_mono
      intro x
      dsimp only
      gcongr
      change ‖∑' n : ℤ × ℤ, referenceDensityTorusImageSign n *
        F (-x + referenceLatticePeriodHom B n)‖ₑ ≤ _
      refine enorm_tsum_le_tsum_enorm.trans ?_
      apply ENNReal.tsum_le_tsum
      intro n
      have hs : ‖referenceDensityTorusImageSign n‖ = 1 := by
        by_cases hn : Even (n.1 + n.2) <;> simp [referenceDensityTorusImageSign, hn]
      simp [enorm_mul, ← ofReal_norm, hs]
    _ ≤ _ := referenceLatticePeriod_lintegral_weighted_reflected_images_le B hB _ w hm hw v hv

end TiltedIsing.Impl.RG
