-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopFreeScalarReadout
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopProjectedDifference
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarSmoothing
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import Mathlib.Tactic

/-! # Smoothed free coefficient and its signed upper-cutoff difference -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The bare interaction order zero of the smoothed scalar is exactly
the free bubble smoothed against the potential, with the labeled
factor (1/2) in the equal-color case. -/
theorem nativeUVC3TopSmoothedScalarCoefficient_free_eq
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (t : NativeUVC3TopDilation) (h M : ℕ) (hh : h ≤ M+1)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (χ : Fin 2 → Bool) (j : Fin 0 ⊕ Fin 2) :
    let v := nativeUVTorusPotential L width hL hw
    letI := referenceUV_torusContinuousDensity_finiteVariation L v hv
    let S := referenceUV_torusScalarSmoothDisplacement L (volume.withDensityᵥ v)
    let U := nativeUVC3TopCoefficient L width hL hw t h M 0 χ
      (Fin.elim0 : Fin 0 → Bool × Bool) j
    S U = volume.withDensityᵥ (fun z => if χ 0 = χ 1 then (2 : ℂ)⁻¹ *
        referenceUV_smoothBubble L v (nativeUVC3TopBubble L hL t h M (χ 0)) z else 0) := by
  intro v S U
  let α : Fin 0 → Bool × Bool := Fin.elim0
  let C := U.map (referenceUV_torusScalarDisplacement L)
  let ρ := (volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ v
  haveI : IsFiniteMeasure ρ.variation := referenceUV_torusContinuousDensity_finiteVariation L v hv
  haveI : IsFiniteMeasure U.variation := topCoefficient_finiteVariation L hL width hw hv t h M χ α j
  have hconv : S U =
      referenceUV_torusScalarConvolution L C ρ :=
    referenceUV_torusScalarSmoothDisplacement_apply L ρ U
  rw [hconv]
  change referenceUV_torusScalarConvolution L C (volume.withDensityᵥ v) = _
  rw [referenceUV_torusScalarConvolution_eq_smoothDensity]
  · apply congrArg (fun g : ReferenceUVSquareTorus L → ℂ => volume.withDensityᵥ g)
    funext z
    have hz : Continuous (fun u : ReferenceUVSquareTorus L => v (z-u)) :=
      hv.comp (continuous_const.sub continuous_id)
    have H := nativeUVC3TopBareScalar_displacement_pair L hL t h M hh width hw hv hev χ α j _ hz
    dsimp only at H
    change (∫ᵛ x, v (z-x) ∂[ContinuousLinearMap.mul ℝ ℂ; C]) = _
    rw [H]
    split_ifs
    · apply congrArg ((2 : ℂ)⁻¹ * ·)
      unfold referenceUV_smoothBubble
      apply integral_congr_ae
      filter_upwards [] with x
      exact mul_comm _ _
    · rfl
  · exact hv

/-- The difference of the actual smoothed free coefficients is
estimated by the two-moment cutoff difference of the signed bubbles. -/
theorem nativeUVC3TopSmoothedScalarCoefficient_free_difference_le
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (t t' : NativeUVC3TopDilation) (h M M' : ℕ) (hh : h ≤ M+1) (hh' : h ≤ M'+1)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (κ : ℝ) (χ : Fin 2 → Bool) (j : Fin 0 ⊕ Fin 2) :
    let v := nativeUVTorusPotential L width hL hw
    let U t M := nativeUVC3TopCoefficient L width hL hw t h M 0 χ
      (Fin.elim0 : Fin 0 → Bool × Bool) j
    let B t M := referenceUV_smoothBubble L v (nativeUVC3TopBubble L hL t h M (χ 0))
    nativeUVC3TopSmoothedScalarMass L κ v hv (U t M - U t' M') ≤
      ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z * ‖B t M z - B t' M' z‖ₑ := by
  intro v U B
  let α : Fin 0 → Bool × Bool := Fin.elim0
  letI := referenceUV_torusContinuousDensity_finiteVariation L v hv
  let S := referenceUV_torusScalarSmoothDisplacement L (volume.withDensityᵥ v)
  let D t M := (U t M).map (referenceUV_torusScalarDisplacement L)
  let F t M := referenceUV_torusSmoothScalarMeasure L v (D t M)
  have hF t M : Integrable (F t M) (volume : Measure (ReferenceUVSquareTorus L)) := by
    have : IsFiniteMeasure (U t M).variation :=
      topCoefficient_finiteVariation L hL width hw hv t h M χ α j
    exact referenceUV_torusSmoothScalarMeasure_integrable L v hv (D t M)
  have hY t M : S (U t M) = volume.withDensityᵥ (F t M) := by
    have : IsFiniteMeasure (U t M).variation :=
      topCoefficient_finiteVariation L hL width hw hv t h M χ α j
    exact (referenceUV_torusScalarSmoothDisplacement_apply L (volume.withDensityᵥ v) (U t M)).trans
      (referenceUV_torusScalarConvolution_eq_smoothDensity L v hv (D t M))
  have hF_eq t M (hM : h ≤ M+1) (z : ReferenceUVSquareTorus L) :
      F t M z = if χ 0 = χ 1 then (2 : ℂ)⁻¹ * B t M z else 0 := by
    have hz : Continuous (fun u : ReferenceUVSquareTorus L => v (z-u)) :=
      hv.comp (continuous_const.sub continuous_id)
    have H := nativeUVC3TopBareScalar_displacement_pair L hL t h M hM width hw hv hev χ α j _ hz
    change F t M z = _ at H
    rw [H]
    split_ifs
    · apply congrArg ((2 : ℂ)⁻¹ * ·)
      unfold B referenceUV_smoothBubble
      apply integral_congr_ae
      filter_upwards [] with x
      exact mul_comm _ _
    · rfl
  change (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(S (U t M - U t' M')).variation) ≤ _
  rw [map_sub, hY, hY, ← withDensityᵥ_sub (hF t M) (hF t' M'),
    Measure.variation_withDensityᵥ ((hF t M).sub (hF t' M'))]
  rw [lintegral_withDensity_eq_lintegral_mul₀ ((hF t M).sub (hF t' M')).aestronglyMeasurable.enorm
    (referenceUV_torusScalarEdgeWeight_measurable L κ).aemeasurable]
  apply lintegral_mono
  intro z
  simp only [Pi.sub_apply, hF_eq t M hh, hF_eq t' M' hh']
  change ‖(if χ 0 = χ 1 then (2 : ℂ)⁻¹ * B t M z else 0) -
    (if χ 0 = χ 1 then (2 : ℂ)⁻¹ * B t' M' z else 0)‖ₑ * referenceUV_torusScalarEdgeWeight L κ z ≤ _
  rw [mul_comm _ (referenceUV_torusScalarEdgeWeight L κ z)]
  apply mul_le_mul' le_rfl
  split_ifs with hc
  · rw [← mul_sub, enorm_mul]
    have hs : ‖((2 : ℂ)⁻¹)‖ₑ ≤ 1 := by
      rw [← ofReal_norm, norm_inv, Complex.norm_two, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    exact mul_le_of_le_one_left' hs
  · simp

end TiltedIsing.Impl.Reference
