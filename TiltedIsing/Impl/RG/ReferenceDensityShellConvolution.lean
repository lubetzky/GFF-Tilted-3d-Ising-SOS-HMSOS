-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityCauchyPairing
public import TiltedIsing.Impl.RG.ReferenceDensityFiniteShellSpatialIdentity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # Spatial convolution for finite reference shell windows (§5.7.3 [`sec:height-gaussianity`]) -/

public section

open MeasureTheory Set Filter FourierTransform
open scoped FourierTransform InnerProductSpace RealInnerProductSpace ContDiff Topology

namespace TiltedIsing.Impl.RG

private noncomputable def cutoffMultiplier (h : ℤ) (q : ReferenceDensityGreenPlane) : ℂ :=
  (referenceDensityPlanarCumulativeCutoff h (referenceDensityPlaneCoords ((2 * Real.pi) • q)) : ℂ)

private theorem cutoffMultiplier_contDiff (h : ℤ) : ContDiff ℝ ∞ (cutoffMultiplier h) := by
  have harg : ContDiff ℝ ∞ (fun q : ReferenceDensityGreenPlane =>
      (2 : ℝ) ^ (-h) • referenceDensityPlaneCoords ((2 * Real.pi) • q)) := by
    have hmap : ContDiff ℝ ∞ (fun q : ReferenceDensityGreenPlane =>
        referenceDensityPlaneCoords ((2 * Real.pi) • q)) := by
      exact referenceDensityPlaneCoords.contDiff.comp (contDiff_id.const_smul (2 * Real.pi))
    exact hmap.const_smul ((2 : ℝ) ^ (-h))
  exact Complex.ofRealCLM.contDiff.comp (honeycombShellCutoff_contDiff.comp harg)

private theorem cutoffMultiplier_hasCompactSupport (h : ℤ) :
    HasCompactSupport (cutoffMultiplier h) := by
  let s : ℝ := (2 : ℝ) ^ (-h) * (2 * Real.pi)
  have hs : 0 < s := by dsimp [s]; positivity
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ReferenceDensityGreenPlane) (2 / s))
  apply Function.support_subset_iff'.mpr
  intro q hq
  have hrad : 2 / s < ‖q‖ := by simpa [Metric.mem_closedBall, dist_zero] using hq
  unfold cutoffMultiplier referenceDensityPlanarCumulativeCutoff
  rw [← map_smul, smul_smul, honeycombShellCutoff_zero]
  · simp
  · change 2 ≤ momentumNorm (referenceDensityPlaneCoords (s • q))
    rw [referenceDensityPlaneCoords_radius, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    linarith [(div_lt_iff₀ hs).mp hrad]

private noncomputable def cutoffSchwartz (h : ℤ) : SchwartzMap ReferenceDensityGreenPlane ℂ :=
  (cutoffMultiplier_hasCompactSupport h).toSchwartzMap (cutoffMultiplier_contDiff h)

/-- The normalized inverse transform of the cumulative cutoff as a Schwartz function. -/
noncomputable def referenceDensityPlanarCutoffSchwartz (h : ℤ) :
    SchwartzMap ReferenceDensityGreenPlane ℂ :=
  𝓕⁻ (cutoffSchwartz h)

private theorem cutoffSchwartz_apply (h : ℤ) (q : ReferenceDensityGreenPlane) :
    cutoffSchwartz h q = cutoffMultiplier h q := rfl

/-- In ordinary Fourier coordinates the cutoff multiplier uses physical momentum `2π q`. -/
theorem referenceDensityPlanarCutoffSchwartz_fourier (h : ℤ) (q : ReferenceDensityGreenPlane) :
    𝓕 (referenceDensityPlanarCutoffSchwartz h) q =
      (referenceDensityPlanarCumulativeCutoff h
        (referenceDensityPlaneCoords ((2 * Real.pi) • q)) : ℂ) := by
  rw [referenceDensityPlanarCutoffSchwartz, fourier_fourierInv_eq]
  rfl

/-- The inverse transform agrees with the profile used in the shell telescope. -/
theorem referenceDensityPlanarCutoffSchwartz_apply (h : ℤ) (x : ReferenceDensityGreenPlane) :
    referenceDensityPlanarCutoffSchwartz h x =
      referenceDensityPlanarCutoffProfile h (referenceDensityPlaneCoords x) := by
  have hd : Module.finrank ℝ ReferenceDensityGreenPlane = 2 := by simp [ReferenceDensityGreenPlane]
  let f (q : ReferenceDensityGreenPlane) :=
    (referenceDensityPlanarCumulativeCutoff h (referenceDensityPlaneCoords q) : ℂ) *
      Complex.exp (Complex.I * (⟪q, x⟫_ℝ : ℂ))
  have hchange := Measure.integral_comp_smul_of_nonneg
    (volume : Measure ReferenceDensityGreenPlane) f (2 * Real.pi) (hR := by positivity)
  rw [hd] at hchange
  unfold referenceDensityPlanarCutoffSchwartz referenceDensityPlanarCutoffProfile
    shellInverseFourierInterpolation
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← Measure.volume_eq_prod ℝ ℝ,
    ← referenceDensityPlaneCoords_volumePreserving.integral_comp
      referenceDensityPlaneCoords.toHomeomorph.measurableEmbedding]
  simp only [referenceDensityPlaneCoords_inner]
  change _ = ((2 * Real.pi) ^ 2)⁻¹ • ∫ q, f q
  rw [← hchange]
  apply integral_congr_ae
  filter_upwards with q
  simp only [cutoffSchwartz_apply, cutoffMultiplier, f, real_inner_smul_left,
    smul_eq_mul]
  push_cast
  ring_nf

/-- Radiality makes the cutoff profile even. -/
theorem referenceDensityPlanarCutoffProfile_even (h : ℤ) (x : ℝ × ℝ) :
    referenceDensityPlanarCutoffProfile h (-x) = referenceDensityPlanarCutoffProfile h x := by
  rw [referenceDensityPlanarCutoffProfile, referenceDensityPlanarCutoffProfile]
  unfold shellInverseFourierInterpolation
  rw [← Measure.volume_eq_prod ℝ ℝ,
    ← integral_neg_eq_self (fun q : ℝ × ℝ =>
      (referenceDensityPlanarCumulativeCutoff h q : ℂ) *
        Complex.exp (Complex.I * (momentumPairing q x : ℂ)))]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  simp only [referenceDensityPlanarCumulativeCutoff, smul_neg, honeycombShellCutoff_even]
  congr 2
  simp [momentumPairing, Prod.fst_neg, Prod.snd_neg]

/-- The pairing is a convolution against the normalized Cauchy kernel. -/
@[expose] noncomputable def referenceDensityCauchyCutoffConvolution
    (chirality : Bool) (h : ℤ) (x : ℝ × ℝ) : ℂ :=
  ∫ y : ℝ × ℝ, referenceDensityPlanarCutoffProfile h (x - y) *
    referenceDensityCauchyKernel chirality y

private noncomputable def translatedProfile (h : ℤ) (x : ℝ × ℝ) :
    SchwartzMap ReferenceDensityGreenPlane ℂ :=
  SchwartzMap.compSubConstCLM ℂ (referenceDensityPlaneCoords.symm x)
    (referenceDensityPlanarCutoffSchwartz h)

private theorem translatedProfile_apply (h : ℤ) (x y : ℝ × ℝ) :
    translatedProfile h x (referenceDensityPlaneCoords.symm y) =
      referenceDensityPlanarCutoffProfile h (x - y) := by
  rw [translatedProfile, SchwartzMap.compSubConstCLM_apply,
    referenceDensityPlanarCutoffSchwartz_apply, map_sub]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rw [← referenceDensityPlanarCutoffProfile_even h (x - y), neg_sub]

private theorem translatedProfile_fourier (h : ℤ) (x k : ℝ × ℝ) :
    referenceDensityPhysicalFourierSchwartz (translatedProfile h x) k =
      Complex.exp (-Complex.I * (momentumPairing k x : ℂ)) *
        (referenceDensityPlanarCumulativeCutoff h k : ℂ) := by
  let X := referenceDensityPlaneCoords.symm x
  let K := referenceDensityPlaneCoords.symm k
  let w : ReferenceDensityGreenPlane := (2 * Real.pi)⁻¹ • K
  have heq : (translatedProfile h x : ReferenceDensityGreenPlane → ℂ) =
      (referenceDensityPlanarCutoffSchwartz h : ReferenceDensityGreenPlane → ℂ) ∘
        (fun z => z + -X) := by
    funext z
    simp [translatedProfile, sub_eq_add_neg, X]
  rw [referenceDensityPhysicalFourierSchwartz_apply, referenceDensityPhysicalFourier, heq]
  change VectorFourier.fourierIntegral 𝐞 volume (innerₗ ReferenceDensityGreenPlane)
    ((referenceDensityPlanarCutoffSchwartz h : ReferenceDensityGreenPlane → ℂ) ∘
      (fun z => z + -X)) w = _
  rw [VectorFourier.fourierIntegral_comp_add_right]
  change 𝐞 (⟪-X, w⟫_ℝ) •
    𝓕 (referenceDensityPlanarCutoffSchwartz h : ReferenceDensityGreenPlane → ℂ) w = _
  rw [← SchwartzMap.fourier_coe, referenceDensityPlanarCutoffSchwartz_fourier]
  have hkw : (2 * Real.pi) • w = K := by
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), one_smul]
  have hinner : ⟪K, X⟫_ℝ = momentumPairing k x := by
    rw [← referenceDensityPlaneCoords_inner]
    simp [K, X]
  have hphase : 2 * Real.pi * ⟪-X, w⟫_ℝ = -momentumPairing k x := by
    rw [inner_neg_left, show w = (2 * Real.pi)⁻¹ • K by rfl, real_inner_smul_right,
      ← real_inner_comm X K, hinner]
    field_simp [Real.pi_ne_zero]
  rw [hkw]
  simp only [K, ContinuousLinearEquiv.apply_symm_apply, Circle.smul_def,
    Real.fourierChar_apply, hphase, Complex.ofReal_neg]
  congr 2
  ring

/-- In physical coordinates the inverse transform of the cutoff quotient at `-x`
is the Cauchy kernel convolved with the cutoff profile at `x`. -/
theorem referenceDensityCauchyCutoffConvolution_eq_inverseFourier
    (chirality : Bool) (h : ℤ) (x : ℝ × ℝ) :
    referenceDensityCauchyCutoffConvolution chirality h x =
      shellInverseFourierInterpolation
        (fun q => (referenceDensityPlanarCumulativeCutoff h q : ℂ) /
          referenceDensityShellDispersion chirality q) (-x) := by
  have hp := referenceDensityCauchy_fourierPairing chirality (translatedProfile h x)
  simp_rw [translatedProfile_apply, translatedProfile_fourier] at hp
  rw [referenceDensityCauchyCutoffConvolution, ← hp, shellInverseFourierInterpolation,
    ← Measure.volume_eq_prod ℝ ℝ]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  simp [momentumPairing, div_eq_mul_inv]
  ring_nf

theorem referenceDensityCauchyCutoffConvolution_integrable (chirality : Bool)
    (h : ℤ) (x : ℝ × ℝ) :
    Integrable (fun y : ℝ × ℝ => referenceDensityPlanarCutoffProfile h (x - y) *
      referenceDensityCauchyKernel chirality y) := by
  let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ referenceDensityPlaneCoords.symm
    (translatedProfile h x)
  let c : ℝ := ‖-Complex.I / (2 * Real.pi : ℝ)‖
  have hψ (y : ℝ × ℝ) : ψ y = referenceDensityPlanarCutoffProfile h (x - y) :=
    translatedProfile_apply h x y
  have hi := (referenceDensityProductSchwartz_reciprocalMomentumNorm_integrable ψ).const_mul c
  simp_rw [← hψ]
  refine hi.mono' ((by fun_prop [referenceDensityCauchyKernel, referenceDensityShellDispersion,
    referenceDensityDiracDispersion] :
      Measurable (fun y : ℝ × ℝ => ψ y * referenceDensityCauchyKernel chirality y)).aestronglyMeasurable) ?_
  filter_upwards with y
  simp only [referenceDensityCauchyKernel, norm_mul, norm_inv,
    referenceDensityShellDispersion_norm, div_eq_mul_inv, c]
  exact le_of_eq (by ring)

/-- The unit cutoff convolution is bounded uniformly on the plane. -/
theorem referenceDensityCauchyCutoffConvolution_zero_bounded (chirality : Bool) :
    ∃ M : ℝ, ∀ x, ‖referenceDensityCauchyCutoffConvolution chirality 0 x‖ ≤ M := by
  let f (q : ℝ × ℝ) :=
    (referenceDensityPlanarCumulativeCutoff 0 q : ℂ) /
      referenceDensityShellDispersion chirality q
  let c : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  refine ⟨c * (∫ q, ‖f q‖ ∂(volume.prod volume)), fun x => ?_⟩
  rw [referenceDensityCauchyCutoffConvolution_eq_inverseFourier]
  unfold shellInverseFourierInterpolation
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with q
  simp [f, Complex.norm_exp]

/-- A finite spatial shell window is the convolution of the planar Cauchy kernel
with the difference of the two endpoint cutoff profiles (§5.7.3 [`sec:height-gaussianity`]). -/
theorem referenceDensityContinuumShellKernel_sum_range_eq_convolution
    (x : ℝ × ℝ) (h₀ : ℤ) (n : ℕ) (chirality : Bool) :
    (∑ i ∈ Finset.range n,
      referenceDensityContinuumShellKernel (h₀ + (i : ℤ)) chirality x) =
      referenceDensityCauchyCutoffConvolution chirality (h₀ + (n : ℤ) - 1) x -
        referenceDensityCauchyCutoffConvolution chirality (h₀ - 1) x := by
  let a := h₀ - 1
  let b := h₀ + (n : ℤ) - 1
  have hp := referenceDensityCauchy_fourierPairing chirality
    (translatedProfile b x - translatedProfile a x)
  have hfourier (q : ℝ × ℝ) :
      referenceDensityPhysicalFourierSchwartz
        (translatedProfile b x - translatedProfile a x) q =
        referenceDensityPhysicalFourierSchwartz (translatedProfile b x) q -
          referenceDensityPhysicalFourierSchwartz (translatedProfile a x) q := by
    let A := translatedProfile b x
    let B := translatedProfile a x
    have hsub : (𝓕 (A - B) : SchwartzMap ReferenceDensityGreenPlane ℂ) = 𝓕 A - 𝓕 B :=
      (SchwartzMap.fourierTransformCLM ℂ).map_sub A B
    unfold referenceDensityPhysicalFourierSchwartz
    change SchwartzMap.compCLMOfContinuousLinearEquiv ℂ _ (𝓕 (A - B)) q =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ _ (𝓕 A) q -
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ _ (𝓕 B) q
    rw [hsub, map_sub, sub_apply]
  simp only [hfourier, translatedProfile_fourier, sub_apply,
    translatedProfile_apply, sub_mul] at hp
  rw [integral_sub (referenceDensityCauchyCutoffConvolution_integrable chirality b x)
    (referenceDensityCauchyCutoffConvolution_integrable chirality a x)] at hp
  rw [referenceDensityContinuumShellKernel_sum_range_eq_inverseFourier]
  change _ = referenceDensityCauchyCutoffConvolution chirality b x -
    referenceDensityCauchyCutoffConvolution chirality a x
  rw [referenceDensityCauchyCutoffConvolution, referenceDensityCauchyCutoffConvolution,
    ← hp, shellInverseFourierInterpolation, ← Measure.volume_eq_prod ℝ ℝ]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  simp [momentumPairing, div_eq_mul_inv, a, b]
  ring_nf

/-! ### Finite shell window

```lean
theorem referenceDensityContinuumShellKernel_sum_range_eq_convolution
    (x : ℝ × ℝ) (h₀ : ℤ) (n : ℕ) (chirality : Bool) :
    (∑ i ∈ Finset.range n,
      referenceDensityContinuumShellKernel (h₀ + (i : ℤ)) chirality x) =
      referenceDensityCauchyCutoffConvolution chirality (h₀ + (n : ℤ) - 1) x -
        referenceDensityCauchyCutoffConvolution chirality (h₀ - 1) x
```

- `h₀` and `n` enumerate the consecutive window with endpoints `h₀` and `h₀+n-1`.
- `x` is arbitrary and `chirality` selects the kernel.
- The right side is the difference of the cumulative cutoff convolutions at `h₀+n-1` and `h₀-1`.
-/

end TiltedIsing.Impl.RG
