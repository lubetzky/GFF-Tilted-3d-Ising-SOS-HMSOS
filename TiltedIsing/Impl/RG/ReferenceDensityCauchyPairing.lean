-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityCauchyMomentumPairing
public import TiltedIsing.Impl.RG.ReferenceDensityCauchySpatialPairing
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! # Fourier pairing for the reference Cauchy kernel (§5.7.3 [`sec:height-gaussianity`]) -/

@[expose] public section

open MeasureTheory Set Filter
open scoped FourierTransform InnerProductSpace RealInnerProductSpace

namespace TiltedIsing.Impl.RG

/-- The ordered coordinates of the Euclidean plane. -/
noncomputable def referenceDensityPlaneCoords :
    ReferenceDensityGreenPlane ≃L[ℝ] ℝ × ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

theorem referenceDensityPlaneCoords_volumePreserving :
    MeasurePreserving referenceDensityPlaneCoords := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

theorem referenceDensityPlaneCoords_inner (q x : ReferenceDensityGreenPlane) :
    momentumPairing (referenceDensityPlaneCoords q) (referenceDensityPlaneCoords x) =
      ⟪q, x⟫_ℝ := by
  simp [referenceDensityPlaneCoords, momentumPairing, PiLp.inner_apply, Fin.sum_univ_two,
    mul_comm]

theorem referenceDensityPlaneCoords_radius (q : ReferenceDensityGreenPlane) :
    momentumNorm (referenceDensityPlaneCoords q) = ‖q‖ := by
  unfold momentumNorm
  calc
    _ = Real.sqrt (‖q‖ ^ 2) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      rfl
    _ = ‖q‖ := by simp

/-- The normalized planar kernel, with its value at the collision set to zero. -/
noncomputable def referenceDensityCauchyKernel (chirality : Bool) (x : ℝ × ℝ) : ℂ :=
  (-Complex.I / (2 * Real.pi : ℝ)) * (referenceDensityShellDispersion chirality x)⁻¹

private noncomputable def heatMoment (s : ℝ) (j : Fin 2) (q : ReferenceDensityGreenPlane) : ℂ :=
  (q j : ℂ) * referenceDensityHeatGaussian s q

private theorem heatMoment_integrable (s : ℝ) (hs : 0 < s) (j : Fin 2) :
    Integrable (heatMoment s j) := by
  refine (referenceDensityHeatGaussian_firstMoment_integrable s hs).mono'
    (by unfold heatMoment referenceDensityHeatGaussian; fun_prop) ?_
  filter_upwards with q
  rw [heatMoment, norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le q j) (norm_nonneg _)

private theorem heatMoment_fourier (s : ℝ) (hs : 0 < s) (j : Fin 2)
    (x : ReferenceDensityGreenPlane) :
    𝓕 (heatMoment s j) ((2 * Real.pi)⁻¹ • x) =
      (-Complex.I * (x j : ℂ) / (2 * (s : ℂ))) * (Real.pi / s : ℂ) *
        Complex.exp (-((‖x‖ ^ 2 / (4 * s) : ℝ) : ℂ)) := by
  let v : ReferenceDensityGreenPlane := EuclideanSpace.single j 1
  let w : ReferenceDensityGreenPlane := (2 * Real.pi)⁻¹ • x
  have hD := referenceDensityHeatGaussian_fderiv_fourier s hs w v
  have hcomp := ContinuousLinearMap.integral_apply (μ := (volume : Measure ReferenceDensityGreenPlane))
    ((referenceDensityHeatGaussian_fderiv_integrable s hs).bdd_smul 1
      (by fun_prop : AEStronglyMeasurable
        (fun q : ReferenceDensityGreenPlane =>
          Complex.exp ((↑(-2 * Real.pi * ⟪q, w⟫_ℝ) * Complex.I))) volume)
      (by filter_upwards with q; simp [Complex.norm_exp])) v
  change (∫ q : ReferenceDensityGreenPlane,
      Complex.exp (↑(-2 * Real.pi * ⟪q, w⟫_ℝ) * Complex.I) •
        fderiv ℝ (referenceDensityHeatGaussian s) q) v =
    ∫ q : ReferenceDensityGreenPlane,
      (Complex.exp (↑(-2 * Real.pi * ⟪q, w⟫_ℝ) * Complex.I) •
        fderiv ℝ (referenceDensityHeatGaussian s) q) v at hcomp
  rw [Real.fourier_eq', hcomp] at hD
  have hderiv (q : ReferenceDensityGreenPlane) :
      fderiv ℝ (referenceDensityHeatGaussian s) q v =
        -(2 : ℂ) * (s : ℂ) * referenceDensityHeatGaussian s q * (q j : ℂ) := by
    simp [referenceDensityHeatGaussian_fderiv, v, innerSL_apply_apply, smul_eq_mul,
      EuclideanSpace.inner_single_right]
  have hvw : ⟪v, w⟫_ℝ = w j := by simp [v, EuclideanSpace.inner_single_left]
  simp only [smul_apply, hderiv, hvw, smul_eq_mul] at hD
  have hfactor :
      (∫ q : ReferenceDensityGreenPlane,
        Complex.exp (↑(-2 * Real.pi * ⟪q, w⟫_ℝ) * Complex.I) *
          (-(2 : ℂ) * (s : ℂ) * referenceDensityHeatGaussian s q * (q j : ℂ))) =
        (-(2 : ℂ) * (s : ℂ)) * 𝓕 (heatMoment s j) w := by
    rw [Real.fourier_eq', ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun q => by
      simp only [heatMoment, smul_eq_mul]
      ring)
  rw [hfactor] at hD
  have hdim : Module.finrank ℝ ReferenceDensityGreenPlane = 2 := by
    simp [ReferenceDensityGreenPlane]
  have hexp : -((Real.pi : ℝ) ^ 2 : ℂ) * (‖w‖ : ℝ) ^ 2 / (s : ℂ) =
      -((‖x‖ ^ 2 / (4 * s) : ℝ) : ℂ) := by
    simp only [w, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity :
      0 < (2 * Real.pi)⁻¹)]
    push_cast
    field_simp [Real.pi_ne_zero]
    ring
  rw [hdim, hexp] at hD
  have hcoord : (w j : ℂ) = ((2 * (Real.pi : ℂ))⁻¹) * (x j : ℂ) := by
    simp [w, PiLp.smul_apply]
  rw [hcoord] at hD
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  change 𝓕 (heatMoment s j) w = _
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : -(2 : ℂ) ≠ 0) hsC)
  rw [hD]
  norm_num
  field_simp [Real.pi_ne_zero, hsC]

/-- Fourier kernel with the physical phase `exp(-i k·x)`. -/
noncomputable def referenceDensityPhysicalFourierForm :
    ReferenceDensityGreenPlane →ₗ[ℝ] ReferenceDensityGreenPlane →ₗ[ℝ] ℝ :=
  (2 * Real.pi)⁻¹ • innerₗ ReferenceDensityGreenPlane

theorem referenceDensityPhysicalFourierForm_apply (q x : ReferenceDensityGreenPlane) :
    referenceDensityPhysicalFourierForm q x = (2 * Real.pi)⁻¹ * ⟪q, x⟫_ℝ := rfl

/-- The Fourier transform in physical momentum units. -/
noncomputable def referenceDensityPhysicalFourier
    (f : ReferenceDensityGreenPlane → ℂ) (q : ReferenceDensityGreenPlane) : ℂ :=
  𝓕 f ((2 * Real.pi)⁻¹ • q)

theorem referenceDensityPhysicalFourier_eq (f : ReferenceDensityGreenPlane → ℂ) :
    referenceDensityPhysicalFourier f =
      VectorFourier.fourierIntegral 𝐞 volume referenceDensityPhysicalFourierForm f := by
  funext q
  simp only [referenceDensityPhysicalFourier, Real.fourier_eq, VectorFourier.fourierIntegral,
    referenceDensityPhysicalFourierForm_apply, real_inner_smul_right]

/-- The physical transform of a Schwartz test is Schwartz, also in the ordered coordinates. -/
noncomputable def referenceDensityPhysicalFourierSchwartz
    (ψ : SchwartzMap ReferenceDensityGreenPlane ℂ) : SchwartzMap (ℝ × ℝ) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (referenceDensityPlaneCoords.symm.trans
      (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ReferenceDensityGreenPlane)
        (Units.mk0 ((2 * Real.pi)⁻¹) (by positivity) : ℝˣ))) (𝓕 ψ)

theorem referenceDensityPhysicalFourierSchwartz_apply
    (ψ : SchwartzMap ReferenceDensityGreenPlane ℂ) (q : ℝ × ℝ) :
    referenceDensityPhysicalFourierSchwartz ψ q =
      referenceDensityPhysicalFourier ψ (referenceDensityPlaneCoords.symm q) := by
  simp only [referenceDensityPhysicalFourierSchwartz, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, SchwartzMap.fourier_coe, referenceDensityPhysicalFourier]
  rfl

private noncomputable def chiralHeatMultiplier (chirality : Bool) (s : ℝ)
    (q : ReferenceDensityGreenPlane) : ℂ :=
  star (referenceDensityShellDispersion chirality (referenceDensityPlaneCoords q)) *
    referenceDensityHeatGaussian s q

private theorem chiralHeatMultiplier_eq (chirality : Bool) (s : ℝ) :
    chiralHeatMultiplier chirality s =
      Complex.I • heatMoment s 0 + (if chirality then (1 : ℂ) else -1) • heatMoment s 1 := by
  funext q
  cases chirality <;>
    simp [chiralHeatMultiplier, referenceDensityShellDispersion,
      referenceDensityDiracDispersion, referenceDensityPlaneCoords, heatMoment,
      add_mul] <;> ring

private theorem chiralHeatMultiplier_fourier (chirality : Bool) (s : ℝ) (hs : 0 < s)
    (x : ReferenceDensityGreenPlane) :
    (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
      referenceDensityPhysicalFourier (chiralHeatMultiplier chirality s) x =
        referenceDensityCauchyHeatProfile chirality (referenceDensityPlaneCoords x) s := by
  have hcont : Continuous (fun p : ReferenceDensityGreenPlane × ReferenceDensityGreenPlane =>
      referenceDensityPhysicalFourierForm p.1 p.2) := by
    simp_rw [referenceDensityPhysicalFourierForm_apply]
    fun_prop
  rw [chiralHeatMultiplier_eq, referenceDensityPhysicalFourier_eq,
    VectorFourier.fourierIntegral_add Real.continuous_fourierChar hcont
      ((heatMoment_integrable s hs 0).smul Complex.I)
      ((heatMoment_integrable s hs 1).smul (if chirality then (1 : ℂ) else -1))]
  simp only [VectorFourier.fourierIntegral_const_smul, Pi.add_apply, Pi.smul_apply,
    ← referenceDensityPhysicalFourier_eq, referenceDensityPhysicalFourier,
    heatMoment_fourier s hs, referenceDensityCauchyHeatProfile, referenceDensityPlaneCoords_radius,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_exp, smul_eq_mul,
    RCLike.real_smul_eq_coe_mul]
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hpC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  cases chirality <;>
    simp [referenceDensityPlaneCoords] <;>
    field_simp [hsC, hpC] <;>
    ring_nf <;>
    simp [Complex.I_sq]

private theorem cauchyHeatPairing (chirality : Bool) (s : ℝ) (hs : 0 < s)
    (ψ : SchwartzMap ReferenceDensityGreenPlane ℂ) :
    (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
      (∫ q : ℝ × ℝ, referenceDensityPhysicalFourierSchwartz ψ q *
        (star (referenceDensityShellDispersion chirality q) *
          Complex.exp (-(s : ℂ) * (momentumNorm q : ℂ) ^ 2))) =
      ∫ y : ℝ × ℝ, ψ (referenceDensityPlaneCoords.symm y) *
        referenceDensityCauchyHeatProfile chirality y s := by
  rw [← referenceDensityPlaneCoords_volumePreserving.integral_comp
    referenceDensityPlaneCoords.toHomeomorph.measurableEmbedding,
    ← referenceDensityPlaneCoords_volumePreserving.integral_comp
      referenceDensityPlaneCoords.toHomeomorph.measurableEmbedding]
  simp only [referenceDensityPhysicalFourierSchwartz_apply,
    ContinuousLinearEquiv.symm_apply_apply, referenceDensityPlaneCoords_radius]
  change (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
    (∫ q, referenceDensityPhysicalFourier ψ q * chiralHeatMultiplier chirality s q) = _
  have hcont : Continuous (fun p : ReferenceDensityGreenPlane × ReferenceDensityGreenPlane =>
      referenceDensityPhysicalFourierForm p.1 p.2) := by
    simp_rw [referenceDensityPhysicalFourierForm_apply]
    fun_prop
  have hflip : referenceDensityPhysicalFourierForm.flip = referenceDensityPhysicalFourierForm := by
    ext q x
    simp [LinearMap.flip_apply, referenceDensityPhysicalFourierForm_apply, real_inner_comm]
  have hint : Integrable (chiralHeatMultiplier chirality s) := by
    rw [chiralHeatMultiplier_eq]
    exact ((heatMoment_integrable s hs 0).smul _).add ((heatMoment_integrable s hs 1).smul _)
  have hpair := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := volume) (ν := volume) (L := referenceDensityPhysicalFourierForm)
    Real.continuous_fourierChar hcont ψ.integrable hint
  rw [hflip] at hpair
  simp only [← referenceDensityPhysicalFourier_eq, smul_eq_mul] at hpair
  rw [hpair, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [← chiralHeatMultiplier_fourier chirality s hs]
  simp [RCLike.real_smul_eq_coe_mul, mul_left_comm]

/-- The momentum and spatial Cauchy pairings agree for every Schwartz test
(§5.7.3 [`sec:height-gaussianity`]). The prefactor implements the physical inverse-transform normalization. -/
theorem referenceDensityCauchy_fourierPairing (chirality : Bool)
    (ψ : SchwartzMap ReferenceDensityGreenPlane ℂ) :
    (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
      (∫ q : ℝ × ℝ, referenceDensityPhysicalFourierSchwartz ψ q *
        (referenceDensityShellDispersion chirality q)⁻¹) =
      ∫ y : ℝ × ℝ, ψ (referenceDensityPlaneCoords.symm y) *
        referenceDensityCauchyKernel chirality y := by
  rw [← referenceDensityCauchy_momentumHeatPairing, ← integral_smul]
  let φ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ referenceDensityPlaneCoords.symm ψ
  change _ = ∫ y : ℝ × ℝ, φ y * _
  unfold referenceDensityCauchyKernel
  rw [← referenceDensityCauchy_spatialHeatPairing]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
  exact cauchyHeatPairing chirality s hs ψ

/-! ### Schwartz pairing

```lean
theorem referenceDensityCauchy_fourierPairing (chirality : Bool)
    (ψ : SchwartzMap ReferenceDensityGreenPlane ℂ) :
    (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
      (∫ q : ℝ × ℝ, referenceDensityPhysicalFourierSchwartz ψ q *
        (referenceDensityShellDispersion chirality q)⁻¹) =
      ∫ y : ℝ × ℝ, ψ (referenceDensityPlaneCoords.symm y) *
        referenceDensityCauchyKernel chirality y
```

- `chirality` selects the reciprocal Dirac symbol, and `ψ` is an arbitrary Schwartz test.
- The left side is the physical Fourier pairing with its `(2π)⁻²` normalization.
- The right side is the spatial pairing with the normalized Cauchy kernel.
-/

end TiltedIsing.Impl.RG
