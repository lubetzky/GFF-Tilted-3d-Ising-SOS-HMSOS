-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthTorusMeasure
public import TiltedIsing.Impl.RG.ReferencePlanarWidthHessian
import Mathlib.Tactic

/-! # Weighted torus change of variables at fixed width -/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The edge weight after rescaling is controlled by the unit-frame weight. -/
theorem referencePlanar_widthTorus_edgeWeight_le (L w κ : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < w) [Fact (0 < w * L)] (hκ : 0 ≤ κ)
    (z : ReferenceUVSquareTorus (w * L)) :
    referenceUV_torusScalarEdgeWeight (w * L) κ z ≤
      ENNReal.ofReal ((max 1 w)^2) *
        referenceUV_torusScalarEdgeWeight L (κ * Real.sqrt w)
          (referencePlanar_widthTorusBack L w hL hw z) := by
  unfold referenceUV_torusScalarEdgeWeight
  rw [referencePlanar_widthTorusBack_norm L w hL hw z,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (referencePlanar_edgeWeight_scale w κ _ hw.le hκ (norm_nonneg _))

/-- The weighted mass of a pulled-back function has a width-dependent bound
independent of the torus side. -/
theorem referencePlanar_widthTorus_weighted_lintegral (L w κ : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < w) [Fact (0 < w * L)] (hκ : 0 ≤ κ)
    (G : ReferenceUVSquareTorus L → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ z, referenceUV_torusScalarEdgeWeight (w * L) κ z *
      G (referencePlanar_widthTorusBack L w hL hw z)) ≤
      ENNReal.ofReal ((max 1 w)^2) * (ENNReal.ofReal (w^2) *
        ∫⁻ z, referenceUV_torusScalarEdgeWeight L (κ * Real.sqrt w) z * G z) := by
  let W := referenceUV_torusScalarEdgeWeight L (κ * Real.sqrt w)
  have hm : Measurable (fun z => W z * G z) :=
    (referenceUV_torusScalarEdgeWeight_measurable L _).mul hG
  calc
    (∫⁻ z, referenceUV_torusScalarEdgeWeight (w * L) κ z *
        G (referencePlanar_widthTorusBack L w hL hw z)) ≤
      ∫⁻ z, ENNReal.ofReal ((max 1 w)^2) *
        (W (referencePlanar_widthTorusBack L w hL hw z) *
          G (referencePlanar_widthTorusBack L w hL hw z)) := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [← mul_assoc]
      exact mul_le_mul' (referencePlanar_widthTorus_edgeWeight_le L w κ hL hw hκ z) le_rfl
    _ = ENNReal.ofReal ((max 1 w)^2) *
        ∫⁻ z, (W * G) (referencePlanar_widthTorusBack L w hL hw z) := by
      simpa only [Pi.mul_apply, Function.comp_apply] using
        (lintegral_const_mul (ENNReal.ofReal ((max 1 w)^2))
          (hm.comp (referencePlanar_widthTorusBack_continuous L w hL hw).measurable))
    _ = _ := by
      rw [referencePlanar_widthTorus_lintegral L w hL hw (W * G) hm]
      rfl

end TiltedIsing.Impl.RG
