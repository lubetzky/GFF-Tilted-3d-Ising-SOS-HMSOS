-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure
import Mathlib.Tactic

/-! # Scaling the central square by an arbitrary positive width

This change of variables is used to transport the Gaussian potential bounds
from unit width to a fixed positive width.
-/

public section
open MeasureTheory Set
open scoped ENNReal Pointwise
namespace TiltedIsing.Impl.RG

/-- Lebesgue measure on a central square under positive scalar dilation. -/
theorem referencePlanar_closedBall_map_width (L w : ℝ) (hw : 0 < w) :
    (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L / 2))).map (fun y => w • y) =
      ENNReal.ofReal ((w⁻¹)^2) •
        volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (w * L / 2)) := by
  ext S hS
  rw [Measure.map_apply (measurable_const_smul _) hS, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hS.preimage (measurable_const_smul _)), Measure.restrict_apply hS]
  have hset : (fun y : ℝ × ℝ => w • y) ⁻¹' S ∩ Metric.closedBall 0 (L / 2) =
      w⁻¹ • (S ∩ Metric.closedBall 0 (w * L / 2)) := by
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hw.ne'), inv_inv]
    simp only [mem_inter_iff, mem_preimage, Metric.mem_closedBall, dist_zero_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos hw]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨h₁, ?_⟩
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h₂ hw.le
    · rintro ⟨h₁, h₂⟩
      refine ⟨h₁, ?_⟩
      rw [mul_div_assoc] at h₂
      exact le_of_mul_le_mul_left h₂ hw
  rw [hset, Measure.addHaar_smul]
  congr 2
  simp

/-- Change variables in a nonnegative integral over the central square. -/
theorem referencePlanar_closedBall_lintegral_width (L w : ℝ) (hw : 0 < w)
    (G : ℝ × ℝ → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ y in Metric.closedBall (0 : ℝ × ℝ) (w * L / 2), G (w⁻¹ • y)) =
      ENNReal.ofReal (w^2) * ∫⁻ y in Metric.closedBall (0 : ℝ × ℝ) (L / 2), G y := by
  have hg : Measurable (fun y : ℝ × ℝ => G (w⁻¹ • y)) :=
    hG.comp (measurable_const_smul _)
  have hm := lintegral_map hg (measurable_const_smul w)
    (μ := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L / 2)))
  rw [referencePlanar_closedBall_map_width L w hw, lintegral_smul_measure, smul_eq_mul] at hm
  simp only [inv_smul_smul₀ hw.ne'] at hm
  rw [← hm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have : w^2 * (w⁻¹)^2 = 1 := by field_simp
  rw [this, ENNReal.ofReal_one, one_mul]

end TiltedIsing.Impl.RG
