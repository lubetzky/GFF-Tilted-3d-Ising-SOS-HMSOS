-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthImageSum
public import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
import TiltedIsing.Impl.RG.ReferencePlanarGaussianRemainder
import TiltedIsing.Impl.RG.ReferenceUVPeriodizationIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # Folding the bare Gaussian onto the square quotient -/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace TiltedIsing.Impl.RG

/-- Integrating the image sum over a square of side (L) recovers the
whole-plane integral, with the same Jacobian on both sides. -/
private theorem integral_imageSum_square (L : ℝ) (hL : 0 < L)
    (g : ℝ × ℝ → ℂ) (hg : Integrable g) :
    (∫ x in Metric.closedBall 0 (L/2),
      ∑' z : ℤ × ℤ, g (x + referenceUV_imageDisplacement L z)) = ∫ x, g x := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  let F (x : ℝ × ℝ) := ∑' z : ℤ × ℤ, g (x + referenceUV_imageDisplacement L z)
  let cell := Ioc (-(1/2 : ℝ)) (1/2) ×ˢ Ioc (-(1/2 : ℝ)) (1/2)
  have hcell : e ⁻¹' cell = referenceSamplingCell (0,0) := by
    ext x
    simp [e, cell, referenceSamplingCell, MeasurableEquiv.finTwoArrow_apply]
  have hi : Integrable (fun x : Fin 2 → ℝ => g (L • e x)) :=
    (he.integrable_comp_emb e.measurableEmbedding).2 (hg.comp_smul hL.ne')
  have hcomp (x : Fin 2 → ℝ) (z : ℤ × ℤ) :
      L • e (x + ![(z.1 : ℝ), (z.2 : ℝ)]) = L • e x + referenceUV_imageDisplacement L z := by
    apply Prod.ext
    · change L*(x 0+(z.1 : ℝ)) = L*x 0+L*(z.1 : ℝ)
      ring
    · change L*(x 1+(z.2 : ℝ)) = L*x 1+L*(z.2 : ℝ)
      ring
  have hc := referenceUV_integral_tsum_periodization (fun x => g (L • e x)) hi
  simp_rw [hcomp] at hc
  change (∫ x in referenceSamplingCell (0, 0), F (L • e x)) = ∫ x, g (L • e x) at hc
  rw [← hcell, ← setIntegral_map_equiv e (fun x => F (L • x)) cell, he.map_eq,
    he.integral_comp' (fun x => g (L • x))] at hc
  rw [Measure.setIntegral_comp_smul_of_pos _ F cell hL,
    Measure.integral_comp_smul_of_nonneg _ g L (hR := hL.le)] at hc
  have hscale : L • cell = Ioc (-(L/2)) (L/2) ×ˢ Ioc (-(L/2)) (L/2) := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ hL.ne']
    simp only [cell, mem_prod, mem_Ioc, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hb (y : ℝ) : (-(1/2) < L⁻¹*y ∧ L⁻¹*y ≤ 1/2) ↔ -(L/2) < y ∧ y ≤ L/2 := by
      rw [inv_mul_eq_div, lt_div_iff₀ hL, div_le_iff₀ hL]
      ring_nf
    rw [hb, hb]
  have hmeasure : (volume : Measure (ℝ × ℝ)).restrict (L • cell) =
      volume.restrict (Metric.closedBall 0 (L/2)) := by
    rw [hscale, show Metric.closedBall (0 : ℝ × ℝ) (L/2) =
      Metric.closedBall (0 : ℝ) (L/2) ×ˢ Metric.closedBall (0 : ℝ) (L/2) from
        (closedBall_prod_same (0 : ℝ) (0 : ℝ) (L/2)).symm, Real.closedBall_eq_Icc]
    simp only [zero_sub, zero_add]
    change (volume.prod volume).restrict _ = (volume.prod volume).restrict _
    simp only [← Measure.prod_restrict, restrict_Ioc_eq_restrict_Icc]
  rw [hmeasure] at hc
  exact (smul_right_injective ℂ (inv_ne_zero (pow_ne_zero _ hL.ne'))) hc

/-- The normalized Gaussian on the plane and the periodized Gaussian
on the square give identical integrals against any bounded quotient
test. This supplies the spatial folding at the bare quartic order. -/
theorem referencePlanar_p115_bareGaussian_integral_fold
    (w L : ℝ) (hw : 0 < w) (hL : w ≤ L)
    (F : ReferenceUVSquareTorus L → ℂ) (hF : Measurable F)
    (K : ℝ) (hK : ∀ z, ‖F z‖ ≤ K) :
    (∫ x in Metric.closedBall 0 (L/2),
      referencePlanar_widthPeriodicLift w L x * F (referenceUV_toSquareTorus L x)) =
      ∫ x, referencePlanar_widthPotential w x * F (referenceUV_toSquareTorus L x) := by
  let g (x : ℝ × ℝ) := referencePlanar_widthPotential w x * F (referenceUV_toSquareTorus L x)
  have hp : Integrable (referencePlanar_widthPotential w) := by
    unfold referencePlanar_widthPotential referencePlanar_dilatedGaussian
    exact (referencePlanar_gaussianPotential_integrable.comp_smul (inv_ne_zero hw.ne')).const_mul _
  have hg : Integrable g := hp.mul_bdd
    (hF.comp (referenceUV_toSquareTorus_measurable L)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hK (referenceUV_toSquareTorus L x))
  rw [← integral_imageSum_square L (hw.trans_le hL) g hg]
  apply setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
  intro x _
  dsimp only
  rw [referencePlanar_widthPeriodicLift_eq_imageSum w L x hw hL]
  change (∑' z : ℤ × ℤ, referencePlanar_widthPotential w
    (x + referenceUV_imageDisplacement L z)) * F (referenceUV_toSquareTorus L x) = _
  rw [← tsum_mul_right]
  exact tsum_congr (fun z => by simp only [g, referenceUV_toSquareTorus_add_image])

end TiltedIsing.Impl.RG
