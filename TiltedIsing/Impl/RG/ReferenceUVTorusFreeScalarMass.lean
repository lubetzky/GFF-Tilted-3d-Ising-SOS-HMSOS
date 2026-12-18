-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBareScalarReadout
public import TiltedIsing.Impl.RG.ReferenceUVTorusSmoothedScalarMass
import Mathlib.Tactic

/-! # Cutoff estimates for the smoothed free scalar coefficient -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The bare interaction order zero of the smoothed scalar is exactly
the free bubble smoothed against the potential, with the labeled
factor (1/2) in the equal-color case. -/
theorem referenceUV_torusSmoothedScalarCoefficient_free_eq
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin 2 → Bool) (j : Fin 0 ⊕ Fin 2) :
    referenceUV_torusSmoothedScalarCoefficient 0 L hL M h n v hv χ j =
      volume.withDensityᵥ (fun z => if χ 0 = χ 1 then (2 : ℂ)⁻¹ *
        referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h n (χ 0)) z else 0) := by
  let α : Fin 0 → Bool × Bool := Fin.elim0
  let U := referenceUV_torusCoefficient (r := 0) L hL v χ α M h n j
  let C := U.map (referenceUV_torusScalarDisplacement L)
  let ρ := (volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ v
  haveI : IsFiniteMeasure ρ.variation := referenceUV_torusContinuousDensity_finiteVariation L v hv
  haveI : IsFiniteMeasure U.variation := referenceUV_torusCoefficient_finiteVariation (r := 0) L hL v χ α M h n j
  have hconv : referenceUV_torusSmoothedScalarCoefficient 0 L hL M h n v hv χ j =
      referenceUV_torusScalarConvolution L C ρ :=
    referenceUV_torusScalarSmoothDisplacement_apply L ρ U
  rw [hconv]
  change referenceUV_torusScalarConvolution L C (volume.withDensityᵥ v) = _
  rw [referenceUV_torusScalarConvolution_eq_smoothDensity]
  · apply congrArg (fun g : ReferenceUVSquareTorus L → ℂ => volume.withDensityᵥ g)
    funext z
    have hz : Continuous (fun u : ReferenceUVSquareTorus L => v (z-u)) :=
      hv.comp (continuous_const.sub continuous_id)
    have H := referenceUV_torusBareScalar_displacement_pair L hL M h n v hv hev χ α j _ hz
    dsimp only at H
    change (∫ᵛ x, v (z-x) ∂[ContinuousLinearMap.mul ℝ ℂ; C]) = _
    rw [H]
    split_ifs
    · apply congrArg ((2 : ℂ)⁻¹ * ·)
      unfold referenceUV_spatialBubblePairing referenceUV_smoothBubble
      apply integral_congr_ae
      filter_upwards [] with x
      exact mul_comm _ _
    · rfl
  · exact hv

/-- The difference of the actual smoothed free coefficients is
estimated by the two-moment cutoff difference of the signed bubbles. -/
theorem referenceUV_torusSmoothedScalarCoefficient_free_difference_le
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (κ : ℝ) (χ : Fin 2 → Bool) (j : Fin 0 ⊕ Fin 2) :
    let Y (k : ℕ) := referenceUV_torusSmoothedScalarCoefficient 0 L hL M h k v hv χ j
    let B (k : ℕ) := referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h k (χ 0))
    (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(Y (n+p) - Y n).variation) ≤
      ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z * ‖B (n+p) z - B n z‖ₑ := by
  intro Y B
  let U (k : ℕ) := referenceUV_torusCoefficient (r := 0) L hL v χ
    (Fin.elim0 : Fin 0 → Bool × Bool) M h k j
  let C (k : ℕ) := (U k).map (referenceUV_torusScalarDisplacement L)
  let F (k : ℕ) := referenceUV_torusSmoothScalarMeasure L v (C k)
  have hF (k : ℕ) : Integrable (F k) (volume : Measure (ReferenceUVSquareTorus L)) := by
    have : IsFiniteMeasure (U k).variation := referenceUV_torusCoefficient_finiteVariation (r := 0)
      L hL v χ _ M h k j
    exact referenceUV_torusSmoothScalarMeasure_integrable L v hv (C k)
  have hF_eq (k : ℕ) (z : ReferenceUVSquareTorus L) :
      F k z = if χ 0 = χ 1 then (2 : ℂ)⁻¹ * B k z else 0 := by
    have hz : Continuous (fun u : ReferenceUVSquareTorus L => v (z-u)) :=
      hv.comp (continuous_const.sub continuous_id)
    have H := referenceUV_torusBareScalar_displacement_pair L hL M h k v hv hev χ
      (Fin.elim0 : Fin 0 → Bool × Bool) j _ hz
    change F k z = _ at H
    rw [H]
    split_ifs
    · apply congrArg ((2 : ℂ)⁻¹ * ·)
      unfold referenceUV_spatialBubblePairing B referenceUV_smoothBubble
      apply integral_congr_ae
      filter_upwards [] with x
      exact mul_comm _ _
    · rfl
  have hY (k : ℕ) : Y k = volume.withDensityᵥ (F k) := by
    let ρ := (volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ v
    haveI : IsFiniteMeasure ρ.variation := referenceUV_torusContinuousDensity_finiteVariation L v hv
    haveI : IsFiniteMeasure (U k).variation := referenceUV_torusCoefficient_finiteVariation (r := 0)
      L hL v χ _ M h k j
    exact (referenceUV_torusScalarSmoothDisplacement_apply L ρ (U k)).trans
      (referenceUV_torusScalarConvolution_eq_smoothDensity L v hv (C k))
  rw [hY, hY, ← withDensityᵥ_sub (hF (n+p)) (hF n), Measure.variation_withDensityᵥ ((hF (n+p)).sub (hF n))]
  rw [lintegral_withDensity_eq_lintegral_mul₀ ((hF (n+p)).sub (hF n)).aestronglyMeasurable.enorm
    (referenceUV_torusScalarEdgeWeight_measurable L κ).aemeasurable]
  apply lintegral_mono
  intro z
  simp only [Pi.sub_apply, hF_eq]
  change ‖(if χ 0 = χ 1 then (2 : ℂ)⁻¹ * B (n+p) z else 0) -
    (if χ 0 = χ 1 then (2 : ℂ)⁻¹ * B n z else 0)‖ₑ * referenceUV_torusScalarEdgeWeight L κ z ≤ _
  rw [mul_comm _ (referenceUV_torusScalarEdgeWeight L κ z)]
  apply mul_le_mul' le_rfl
  split_ifs with hc
  · rw [← mul_sub, enorm_mul]
    have hs : ‖((2 : ℂ)⁻¹)‖ₑ ≤ 1 := by
      rw [← ofReal_norm, norm_inv, Complex.norm_two, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    exact mul_le_of_le_one_left' hs
  · simp

end TiltedIsing.Impl.RG
