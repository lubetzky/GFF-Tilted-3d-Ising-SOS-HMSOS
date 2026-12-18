-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarLimitTransfer
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusLocalReadout
import Mathlib.Tactic

/-! # Weighted variation of lifted density differences

This is the weighted form of the density-to-variation estimate used in the
torus-to-plane comparison. It retains collision mass under the pushforward.
-/

public section
open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The weighted variation of two pushed-forward densities is bounded by their
weighted pointwise difference before pushforward. -/
theorem referencePlanar_weightedVariation_map_sub_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) {F G : X → ℂ} (hF : Integrable F ν) (hG : Integrable G ν)
    {π : X → Y} (hπ : Measurable π) (W : Y → ℝ≥0∞) (hW : Measurable W) :
    ∫⁻ y, W y ∂((ν.withDensityᵥ F).map π - (ν.withDensityᵥ G).map π).variation ≤
      ∫⁻ x, ‖F x - G x‖ₑ * W (π x) ∂ν := by
  have hsub : (ν.withDensityᵥ F).map π - (ν.withDensityᵥ G).map π =
      (ν.withDensityᵥ (F - G)).map π := by
    rw [withDensityᵥ_sub hF hG]
    exact ((VectorMeasure.mapGm (M := ℂ) π).map_sub _ _).symm
  rw [hsub]
  calc
    (∫⁻ y, W y ∂((ν.withDensityᵥ (F - G)).map π).variation) ≤
        ∫⁻ y, W y ∂((ν.withDensityᵥ (F - G)).variation.map π) :=
      lintegral_mono' (fun s => VectorMeasure.variation_map_le s) le_rfl
    _ = ∫⁻ x, W (π x) ∂(ν.withDensityᵥ (F - G)).variation := by
      rw [lintegral_map hW hπ]
    _ ≤ ∫⁻ x, W (π x) ∂ν.withDensity (fun x => ‖(F - G) x‖ₑ) :=
      lintegral_mono' (referencePlanar_variation_withDensityᵥ_le ν (F - G)) le_rfl
    _ = ∫⁻ x, ‖F x - G x‖ₑ * W (π x) ∂ν := by
      simpa only [Pi.sub_apply, Function.comp_apply, Pi.mul_apply] using
        (lintegral_withDensity_eq_lintegral_mul₀
          (hF.sub hG).aestronglyMeasurable.enorm (hW.comp hπ).aemeasurable)

/-- A weighted density estimate bounds the difference of local readouts of the
corresponding pushed-forward measures. -/
theorem referencePlanar_localMoment_map_sub_le_of_density
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) {F G : X → ℂ} (hF : Integrable F ν) (hG : Integrable G ν)
    {π : X → Y} (hπ : Measurable π) (f w : Y → ℝ) (hw : Measurable w)
    (B : ℝ) (hB : 0 ≤ B)
    (hFf : ((ν.withDensityᵥ F).map π).Integrable f)
    (hGf : ((ν.withDensityᵥ G).map π).Integrable f)
    (hf : ∀ y, ‖f y‖ ≤ w y)
    (hbound : ∫⁻ x, ‖F x - G x‖ₑ * ENNReal.ofReal (w (π x)) ∂ν ≤
      ENNReal.ofReal B) :
    ‖referenceTorus_localMoment ((ν.withDensityᵥ F).map π) f -
      referenceTorus_localMoment ((ν.withDensityᵥ G).map π) f‖ ≤ B := by
  apply referenceTorus_localMoment_sub_le_of_weightedVariation _ _ f w B hB hFf hGf hf
  exact (referencePlanar_weightedVariation_map_sub_le ν hF hG hπ
    (fun y => ENNReal.ofReal (w y)) hw.ennreal_ofReal).trans hbound

end TiltedIsing.Impl.RG
