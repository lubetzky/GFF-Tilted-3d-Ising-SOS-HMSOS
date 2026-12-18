-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthVariation
import Mathlib.Tactic

/-! # Uniform bounds for fixed-width periodized Gaussians -/

public section
open MeasureTheory
open scoped ENNReal ContDiff
namespace TiltedIsing.Impl.RG

/-- The quotient potential lifts to the width-scaled periodic Gaussian. -/
theorem referencePlanar_widthTorusPotential_lift (T w : ℝ) (hT : 0 < T) (hw : 0 < w) :
    referencePlanar_widthTorusPotential T w hT hw ∘ referenceUV_toSquareTorus (w * T) =
      referencePlanar_widthPeriodicLift w (w * T) := by
  funext x
  simp only [Function.comp_apply, referencePlanar_widthTorusPotential,
    referencePlanar_widthTorusBack_toSquareTorus, referencePlanar_widthPeriodicLift]
  have heq : w * T / w = T := by field_simp
  rw [heq]
  simp

/-- At each fixed positive width the full potential bounds are uniform in the
side, once the side is at least the width. -/
theorem referencePlanar_widthTorusPotential_bounds (w κ : ℝ)
    (hw : 0 < w) (hκ : 0 ≤ κ) :
    ∃ vInf v₁ v₂ : ℝ, 0 ≤ vInf ∧ 0 ≤ v₁ ∧ 0 ≤ v₂ ∧
      ∀ (T : ℝ) [Fact (0 < T)] [Fact (0 < w * T)] (hT : 0 < T), 1 ≤ T →
        ReferenceUVTorusPotentialBounds (w * T) κ vInf v₁ v₂
          (referencePlanar_widthTorusPotential T w hT hw) := by
  obtain ⟨B, hB, hvar⟩ := referencePlanar_widthTorusPotential_variation w κ hw hκ
  obtain ⟨H, hH, hhess⟩ := referencePlanar_widthPeriodicLift_hessian_physical w κ hw hκ
  obtain ⟨vInf, v₁, v₂, hInf, _, _, hv⟩ :=
    referenceUV_gaussianTorusPotential_bounds 0 le_rfl
  refine ⟨(w^2)⁻¹ * vInf, B, H, by positivity, hB, hH, ?_⟩
  intro T hTinst hwT hT hside
  have hvT := hv T hside
  let back := referencePlanar_widthTorusBack T w hT hw
  have hback : Continuous back := referencePlanar_widthTorusBack_continuous T w hT hw
  refine ⟨continuous_const.mul (hvT.continuous.comp hback), ?_, ?_, hvar T hT hside, ?_⟩
  · intro z
    have hb : back (-z) = -back z := by
      let x := referenceUV_squareCellLift (w * T) z
      have hz : referenceUV_toSquareTorus (w * T) x = z :=
        referenceUV_squareCellLift_quotient (w * T) z
      rw [← hz]
      have hn (L : ℝ) (y : ℝ × ℝ) : referenceUV_toSquareTorus L (-y) =
          -referenceUV_toSquareTorus L y := by
        simp [referenceUV_toSquareTorus, AddCircle.coe_neg]
      dsimp only [back]
      rw [← hn, referencePlanar_widthTorusBack_toSquareTorus,
        referencePlanar_widthTorusBack_toSquareTorus, smul_neg, hn]
    change ((w^2)⁻¹ : ℂ) * referenceUV_gaussianTorusPotential T (back (-z)) = _
    rw [hb, hvT.even]
    rfl
  · intro z
    simp only [referencePlanar_widthTorusPotential, norm_mul, norm_inv, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (hvT.supNorm (back z)) (by positivity)
  · rw [referencePlanar_widthTorusPotential_lift T w hT hw]
    exact hhess T hside

end TiltedIsing.Impl.RG
