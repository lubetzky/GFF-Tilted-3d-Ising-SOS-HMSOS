-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthMeasure
public import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
import Mathlib.Tactic

/-! # Arbitrary-width change of variables on square tori -/

public section
open MeasureTheory Set
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The inverse width rescaling from the square torus of side `w * L`. -/
@[expose] noncomputable def referencePlanar_widthTorusBack (L w : ℝ)
    (hL : 0 < L) (hw : 0 < w) :
    ReferenceUVSquareTorus (w * L) → ReferenceUVSquareTorus L :=
  Prod.map (AddCircle.equivAddCircle (w * L) L (mul_pos hw hL).ne' hL.ne')
    (AddCircle.equivAddCircle (w * L) L (mul_pos hw hL).ne' hL.ne')

/-- Width rescaling is continuous. -/
theorem referencePlanar_widthTorusBack_continuous (L w : ℝ) (hL : 0 < L) (hw : 0 < w) :
    Continuous (referencePlanar_widthTorusBack L w hL hw) :=
  (AddCircle.continuous_equivAddCircle _ _ _ _).prodMap
    (AddCircle.continuous_equivAddCircle _ _ _ _)

/-- The quotient map intertwines with inverse width rescaling. -/
theorem referencePlanar_widthTorusBack_toSquareTorus (L w : ℝ) (hL : 0 < L) (hw : 0 < w)
    (y : ℝ × ℝ) :
    referencePlanar_widthTorusBack L w hL hw (referenceUV_toSquareTorus (w * L) y) =
      referenceUV_toSquareTorus L (w⁻¹ • y) := by
  have h : ∀ x : ℝ × ℝ, referencePlanar_widthTorusBack L w hL hw
      (referenceUV_toSquareTorus (w * L) (w • x)) = referenceUV_toSquareTorus L x := by
    intro x
    have hw0 := hw.ne'
    have hL0 := hL.ne'
    simp only [referencePlanar_widthTorusBack, referenceUV_toSquareTorus, Prod.map_apply,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, AddCircle.equivAddCircle_apply_mk]
    refine Prod.ext (congrArg _ ?_) (congrArg _ ?_) <;> field_simp
  simpa only [smul_inv_smul₀ hw.ne'] using h (w⁻¹ • y)

private theorem toSquareTorus_cont (L : ℝ) : Continuous (referenceUV_toSquareTorus L) :=
  ((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' L).comp continuous_snd)

/-- The torus integral scales by the area factor `w²`. -/
theorem referencePlanar_widthTorus_lintegral (L w : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < w) [Fact (0 < w * L)]
    (G : ReferenceUVSquareTorus L → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z, G (referencePlanar_widthTorusBack L w hL hw z) =
      ENNReal.ofReal (w^2) * ∫⁻ z, G z := by
  have hg : Measurable (fun y : ℝ × ℝ => G (referenceUV_toSquareTorus L (w⁻¹ • y))) :=
    hG.comp ((toSquareTorus_cont L).measurable.comp (measurable_const_smul _))
  have h1 : ∫⁻ z, G (referencePlanar_widthTorusBack L w hL hw z) =
      ∫⁻ y in Metric.closedBall (0 : ℝ × ℝ) (w * L / 2),
        G (referenceUV_toSquareTorus L (w⁻¹ • y)) := by
    refine Eq.trans ?_ ((referenceUV_squareCellLift_preserving (w * L)).lintegral_comp hg)
    refine lintegral_congr (fun z => ?_)
    simp only [← referencePlanar_widthTorusBack_toSquareTorus L w hL hw,
      referenceUV_squareCellLift_quotient]
  have h2 : ∫⁻ z, G z = ∫⁻ u in Metric.closedBall (0 : ℝ × ℝ) (L / 2),
      G (referenceUV_toSquareTorus L u) := by
    refine Eq.trans ?_ ((referenceUV_squareCellLift_preserving L).lintegral_comp
      (hG.comp (toSquareTorus_cont L).measurable))
    refine lintegral_congr (fun z => ?_)
    simp only [referenceUV_squareCellLift_quotient]
  rw [h1, h2]
  exact referencePlanar_closedBall_lintegral_width L w hw _
    (hG.comp (toSquareTorus_cont L).measurable)

/-- The torus norm scales exactly under the inverse width map. -/
theorem referencePlanar_widthTorusBack_norm (L w : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < w) [Fact (0 < w * L)]
    (z : ReferenceUVSquareTorus (w * L)) :
    ‖z‖ = w * ‖referencePlanar_widthTorusBack L w hL hw z‖ := by
  let y := referenceUV_squareCellLift (w * L) z
  have hz : referenceUV_toSquareTorus (w * L) y = z :=
    referenceUV_squareCellLift_quotient (w * L) z
  rw [← hz, referencePlanar_widthTorusBack_toSquareTorus]
  have hy : y = w • (w⁻¹ • y) := (smul_inv_smul₀ hw.ne' y).symm
  conv_lhs => rw [hy]
  simp only [referenceUV_toSquareTorus, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.norm_def, AddCircle.norm_coe_mul, abs_of_pos hw]
  exact (mul_max_of_nonneg _ _ hw.le).symm

end TiltedIsing.Impl.RG
