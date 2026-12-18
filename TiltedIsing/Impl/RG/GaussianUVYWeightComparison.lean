-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInput
public import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
import all TiltedIsing.Impl.RG.ReferenceUVBubbleSmoothing
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.Tactic

/-! # Weight conversion in the reflected native coordinates -/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference
open GMT20Parameters

/-- The weight is bounded by twice the native weight at the reflected,
scaled position, for the exponent allowed by the Euclidean-to-maximum norm comparison. -/
theorem packet8UVPairWeight_le_nativeEdgeWeight
    (D : AdaptedInfraredCutoffData) (κ c : ℝ) (hc : 0 ≤ c)
    (hcap : c ≤ 2 * κ / Real.sqrt (Real.sqrt 2)) (z : ℝ × ℝ) :
    packet8UVPairWeight D c z ≤
      2 * ENNReal.ofReal (referenceUV_edgeWeight κ ‖(-packet8UVLengthUnit D) • z‖) := by
  let s := packet8UVLengthUnit D
  have hs : 0 < s := div_pos D.shell.dStar.property
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  let y := (-s) • z
  have hnorm : planeNorm y = s * planeNorm z := by
    rw [show y = (-s) • z from rfl, planeNorm_smul, abs_neg, abs_of_pos hs]
  have hplane : planeNorm y ≤ Real.sqrt 2 * ‖y‖ := by
    have h₁ : |y.1| ≤ ‖y‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
    have h₂ : |y.2| ≤ ‖y‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
    have hs₁ := (sq_le_sq₀ (abs_nonneg y.1) (norm_nonneg y)).mpr h₁
    have hs₂ := (sq_le_sq₀ (abs_nonneg y.2) (norm_nonneg y)).mpr h₂
    unfold planeNorm
    calc
      Real.sqrt (y.1^2+y.2^2) ≤ Real.sqrt (2 * ‖y‖^2) :=
        Real.sqrt_le_sqrt (by simpa only [sq_abs, two_mul] using add_le_add hs₁ hs₂)
      _ = Real.sqrt 2 * ‖y‖ := by
        rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hroot : 0 < Real.sqrt (Real.sqrt 2) := by positivity
  have hfactor : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpol : (1 + planeNorm y)^2 ≤ 2 * (1 + ‖y‖)^2 := by
    have hle : 1 + planeNorm y ≤ Real.sqrt 2 * (1 + ‖y‖) := by linarith
    have hsq := pow_le_pow_left₀ (by unfold planeNorm; positivity) hle 2
    rwa [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  have hexp : c * Real.sqrt (planeNorm y) ≤ 2 * κ * Real.sqrt ‖y‖ := by
    have hcoeff := (le_div_iff₀ hroot).mp hcap
    calc
      _ ≤ c * Real.sqrt (Real.sqrt 2 * ‖y‖) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hplane) hc
      _ = (c * Real.sqrt (Real.sqrt 2)) * Real.sqrt ‖y‖ := by
        rw [Real.sqrt_mul (by positivity), mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)
  change ENNReal.ofReal ((1 + s * planeNorm z)^2 * Real.exp
    (c * Real.sqrt (s * planeNorm z))) ≤ 2 * ENNReal.ofReal (referenceUV_edgeWeight κ ‖y‖)
  rw [← hnorm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
  apply ENNReal.ofReal_le_ofReal
  unfold referenceUV_edgeWeight
  rw [← mul_assoc]
  exact mul_le_mul hpol (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity)

private theorem map_reflected_cell (L s : ℝ) (hs : 0 < s) :
    (volume.restrict (Ico (-(L/2)) (L/2) ×ˢ Ico (-(L/2)) (L/2))).map
        (fun z : ℝ × ℝ => (-s) • z) =
      ENNReal.ofReal ((s⁻¹)^2) • volume.restrict (Metric.closedBall 0 (s*L/2)) := by
  have hcell : (volume : Measure (ℝ × ℝ)).restrict
      (Ico (-(L/2)) (L/2) ×ˢ Ico (-(L/2)) (L/2)) =
      volume.restrict (Metric.closedBall 0 (L/2)) := by
    change ((volume : Measure ℝ).prod volume).restrict _ =
      ((volume : Measure ℝ).prod volume).restrict (Metric.closedBall ((0 : ℝ), (0 : ℝ)) (L/2))
    rw [← closedBall_prod_same (x := (0 : ℝ)) (y := (0 : ℝ)), ← Measure.prod_restrict, ← Measure.prod_restrict]
    simp only [Real.closedBall_eq_Icc, zero_sub, zero_add, restrict_Ico_eq_restrict_Icc]
  rw [hcell]
  ext U hU
  have hneg : -s ≠ 0 := neg_ne_zero.mpr hs.ne'
  have hm : Measurable (fun z : ℝ × ℝ => (-s) • z) := measurable_const_smul _
  rw [Measure.map_apply hm hU, Measure.smul_apply, Measure.restrict_apply (hm hU),
    Measure.restrict_apply hU, smul_eq_mul]
  have hset : (fun z : ℝ × ℝ => (-s) • z) ⁻¹' U ∩ Metric.closedBall 0 (L/2) =
      (-s)⁻¹ • (U ∩ Metric.closedBall 0 (s*L/2)) := by
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hneg), inv_inv]
    simp only [mem_preimage, mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs, mul_div_assoc]
    exact and_congr_right fun _ => (mul_le_mul_iff_right₀ hs).symm
  rw [hset, Measure.addHaar_smul]
  congr 2
  simp

/-- Weighted (L^1) transport for the reflected native density formula.
The area factor of the density cancels the area factor in the integral. -/
theorem packet8UVPairNorm_le_of_nativeDensity
    (D : AdaptedInfraredCutoffData) (L κ c : ℝ) (hc : 0 ≤ c)
    (hcap : c ≤ 2 * κ / Real.sqrt (Real.sqrt 2))
    (Y f : ℝ × ℝ → ℂ) (hf : Measurable f) (A : ℂ)
    (hY : let s := packet8UVLengthUnit D
      ∀ᵐ z ∂volume.restrict (Ico (-(L/2)) (L/2) ×ˢ Ico (-(L/2)) (L/2)),
        Y z = A * (s : ℂ)^2 * f ((-s) • z)) :
    packet8UVPairNorm D c L Y ≤
      (2 * ‖A‖ₑ) * ∫⁻ y in Metric.closedBall 0 (packet8UVTorusSize D L / 2),
        ‖f y‖ₑ * ENNReal.ofReal (referenceUV_edgeWeight κ ‖y‖) := by
  let s := packet8UVLengthUnit D
  have hs : 0 < s := div_pos D.shell.dStar.property
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  let U := Ico (-(L/2)) (L/2) ×ˢ Ico (-(L/2)) (L/2)
  let W := fun y : ℝ × ℝ => ‖f y‖ₑ * ENNReal.ofReal (referenceUV_edgeWeight κ ‖y‖)
  have hW : Measurable W := by unfold W referenceUV_edgeWeight; fun_prop
  let a := ENNReal.ofReal (s^2)
  have ha : ‖(s : ℂ)^2‖ₑ = a := by
    rw [← ofReal_norm,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have hWint := lintegral_map hW (measurable_const_smul (-s) :
    Measurable (fun z : ℝ × ℝ => (-s) • z)) (μ := volume.restrict U)
  rw [show (volume.restrict U).map (fun z : ℝ × ℝ => (-s) • z) = _ from
    map_reflected_cell L s hs, lintegral_smul_measure, smul_eq_mul] at hWint
  have hainv : a * ENNReal.ofReal ((s⁻¹)^2) = 1 := by
    rw [← ENNReal.ofReal_mul (sq_nonneg s)]
    simp [hs.ne']
  unfold packet8UVPairNorm
  change _ ≤ (2 * ‖A‖ₑ) * ∫⁻ y in Metric.closedBall 0 (s*L/2), W y
  calc
    _ ≤ ∫⁻ z in U, (2 * ‖A‖ₑ * a) * W ((-s) • z) := by
      apply lintegral_mono_ae
      filter_upwards [hY] with z hz
      rw [hz, enorm_mul, enorm_mul, ha]
      have hb (z : ℝ × ℝ) := packet8UVPairWeight_le_nativeEdgeWeight D κ c hc hcap z
      calc
        _ ≤ ‖A‖ₑ * a * ‖f (-s • z)‖ₑ *
            (2 * ENNReal.ofReal (referenceUV_edgeWeight κ ‖-s • z‖)) := by gcongr; exact hb z
        _ = _ := by unfold W; ac_rfl
    _ = _ := by
      have hm : Measurable (fun z : ℝ × ℝ => W (-s • z)) :=
        hW.comp (measurable_const_smul _)
      rw [lintegral_const_mul _ hm, ← hWint, ← mul_assoc,
        mul_assoc (2 * ‖A‖ₑ), hainv, mul_one]

/-- Use a density identity stated on the native cell, as furnished by Fourier inversion. -/
theorem packet8UVPairNorm_le_of_nativeCellDensity
    (D : AdaptedInfraredCutoffData) (L κ c : ℝ) (hc : 0 ≤ c)
    (hcap : c ≤ 2 * κ / Real.sqrt (Real.sqrt 2))
    (Y f : ℝ × ℝ → ℂ) (hf : Measurable f) (A : ℂ)
    (hY : let s := packet8UVLengthUnit D
      ∀ᵐ y ∂volume.restrict (Metric.closedBall 0 (s*L/2)),
        Y ((-s⁻¹) • y) = A * (s : ℂ)^2 * f y) :
    packet8UVPairNorm D c L Y ≤
      (2 * ‖A‖ₑ) * ∫⁻ y in Metric.closedBall 0 (packet8UVTorusSize D L / 2),
        ‖f y‖ₑ * ENNReal.ofReal (referenceUV_edgeWeight κ ‖y‖) := by
  apply packet8UVPairNorm_le_of_nativeDensity D L κ c hc hcap Y f hf A
  let s := packet8UVLengthUnit D
  have hs : 0 < s := div_pos D.shell.dStar.property
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have ha : ∀ᵐ y ∂(volume.restrict (Ico (-(L/2)) (L/2) ×ˢ Ico (-(L/2)) (L/2))).map
        (fun z : ℝ × ℝ => (-s) • z),
      Y ((-s⁻¹) • y) = A * (s : ℂ)^2 * f y := by
    rw [map_reflected_cell L s hs]
    exact Measure.ae_smul_measure hY _
  filter_upwards [ae_of_ae_map (measurable_const_smul (-s)).aemeasurable ha] with z hz
  simpa [smul_smul, hs.ne'] using hz

/-- Transport the native variation estimate through the finite density identity. -/
theorem packet8UVPairNorm_le_of_nativeCellVariation
    (D : AdaptedInfraredCutoffData) (L κ c : ℝ) (hc : 0 ≤ c)
    (hcap : c ≤ 2 * κ / Real.sqrt (Real.sqrt 2))
    (Y f : ℝ × ℝ → ℂ) (hf : Measurable f) (A : ℂ)
    (hfi : Integrable f (volume.restrict (Metric.closedBall 0 (packet8UVTorusSize D L / 2))))
    (hY : let s := packet8UVLengthUnit D
      ∀ᵐ y ∂volume.restrict (Metric.closedBall 0 (s*L/2)),
        Y ((-s⁻¹) • y) = A * (s : ℂ)^2 * f y) :
    packet8UVPairNorm D c L Y ≤ (2 * ‖A‖ₑ) *
      ∫⁻ y, ENNReal.ofReal (referenceUV_edgeWeight κ ‖y‖)
        ∂((volume.restrict (Metric.closedBall 0 (packet8UVTorusSize D L / 2))).withDensityᵥ f).variation := by
  rw [Measure.variation_withDensityᵥ hfi, lintegral_withDensity_eq_lintegral_mul]
  · exact packet8UVPairNorm_le_of_nativeCellDensity D L κ c hc hcap Y f hf A hY
  · exact hf.enorm
  · unfold referenceUV_edgeWeight
    fun_prop

/-- The centered lift of a torus density is its periodic representative
integrated against Lebesgue measure restricted to the centered cell. -/
theorem packet8UV_liftedTorusDensity_eq_cellDensity
    (T : ℝ) [Fact (0 < T)] (f : ReferenceUVSquareTorus T → ℂ)
    (hf : Measurable f) (hi : Integrable f) :
    (volume.withDensityᵥ f).map (referenceUV_squareCellLift T) =
      (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (T / 2))).withDensityᵥ
        (f ∘ referenceUV_toSquareTorus T) := by
  let e := referenceUV_squareCellLift T
  let q := referenceUV_toSquareTorus T
  let g := f ∘ q
  have he : Measurable e := referenceUV_squareCellLift_measurable T
  have hg : Measurable g := hf.comp (referenceUV_toSquareTorus_continuous T).measurable
  have hp := referenceUV_squareCellLift_preserving T
  have hc : g ∘ e = f := by
    funext x
    simp [g, q, e, referenceUV_squareCellLift_quotient]
  have hgi : Integrable g (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (T / 2))) := by
    rw [← hp.map_eq, integrable_map_measure hg.aestronglyMeasurable he.aemeasurable, hc]
    exact hi
  ext U hU
  rw [VectorMeasure.map_apply _ he hU, withDensityᵥ_apply hi (he hU),
    withDensityᵥ_apply hgi hU, ← hp.map_eq, Measure.restrict_map he hU]
  have hmap := integral_map he.aemeasurable hg.aestronglyMeasurable
    (μ := volume.restrict (e ⁻¹' U))
  change _ = ∫ x in e ⁻¹' U, (g ∘ e) x at hmap
  rw [hc] at hmap
  exact hmap.symm

