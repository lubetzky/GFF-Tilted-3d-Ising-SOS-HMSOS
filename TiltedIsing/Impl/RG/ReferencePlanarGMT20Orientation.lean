-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarGMT20Determinant
import Mathlib.Tactic

/-! # Orientation reversal in the GMT20 Gaussian

For a negatively oriented adapted map, reflecting the second coordinate gives
positive GMT20 discriminant. This verifies the Gaussian multiplier only; the
flavor exchange of the interacting endpoint remains to be identified.
-/

public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Reference

/-- GMT20 parameters after reflecting the second adapted coordinate. -/
@[expose] noncomputable def referencePlanar_gmt20ReflectedParameters
    (A : AdaptedInfraredCutoffData) (h : referencePlanar_coordinateDet A < 0)
    (χ : GMT20AdmissibleProfile) : GMT20Parameters where
  alpha1 := -(A.A (1, 0)).2
  alpha2 := -(A.A (1, 0)).1
  beta1 := -(A.A (0, 1)).2
  beta2 := -(A.A (0, 1)).1
  discriminant_pos := by
    dsimp [referencePlanar_coordinateDet] at h
    nlinarith
  Z := 1
  Z_pos := by norm_num
  chi := χ

/-- The reflected discriminant is the absolute transport determinant. -/
theorem referencePlanar_gmt20Reflected_discriminant
    (A : AdaptedInfraredCutoffData) (h : referencePlanar_coordinateDet A < 0)
    (χ : GMT20AdmissibleProfile) :
    (referencePlanar_gmt20ReflectedParameters A h χ).discriminant =
      |LinearMap.det A.A.toLinearEquiv.toLinearMap| := by
  rw [← referencePlanar_coordinateDet_eq_det, abs_of_neg h]
  dsimp [GMT20Parameters.discriminant, referencePlanar_gmt20ReflectedParameters,
    referencePlanar_coordinateDet]
  ring

/-- Reflection leaves the adapted momentum norm unchanged. -/
theorem referencePlanar_gmt20Reflected_norm
    (A : AdaptedInfraredCutoffData) (h : referencePlanar_coordinateDet A < 0)
    (χ : GMT20AdmissibleProfile) (q : ℝ × ℝ) :
    let P := referencePlanar_gmt20ReflectedParameters A h χ
    momentumNorm (-P.alpha2 * q.1 - P.beta2 * q.2,
      P.alpha1 * q.1 + P.beta1 * q.2) = momentumNorm (A.A q) := by
  rw [referencePlanar_adapted_columns]
  simp only [referencePlanar_gmt20ReflectedParameters, momentumNorm]
  congr 1 <;> ring

/-- The negative-orientation Gaussian has the same transported width. -/
theorem referencePlanar_gmt20Reflected_multiplier
    (A : AdaptedInfraredCutoffData) (h : referencePlanar_coordinateDet A < 0)
    (χ : GMT20AdmissibleProfile) (s : ℝ) (hs : 0 < s) (q : ℝ × ℝ) :
    let P := referencePlanar_gmt20ReflectedParameters A h χ
    Real.exp (-(GMT20Parameters.planeNorm (P.chartInv q))^2 / 4) =
      Real.exp (-((s / Real.sqrt |LinearMap.det A.A.toLinearEquiv.toLinearMap|)^2 *
        (momentumNorm (A.A q) / s)^2) / 4) := by
  dsimp only
  rw [referencePlanar_gmt20_chartInv_norm, referencePlanar_gmt20Reflected_norm,
    referencePlanar_gmt20Reflected_discriminant]
  exact referencePlanar_adaptedGaussian_multiplier s _ _ hs
    (abs_pos.mpr (LinearEquiv.isUnit_det' _).ne_zero)

/-- Every dressed adapted map admits a positively oriented GMT20 parameter
choice with the physical Gaussian multiplier at the transported width. -/
theorem referencePlanar_dressed_gmt20_multiplier_any_orientation
    (y : DressedSourceParameter honeycombDressedDispersionFastFamily.toSmall.s₀.1
      honeycombDressedDispersionFastFamily.toSmall.bStar)
    (χ : GMT20AdmissibleProfile) :
    let A := honeycombDressedDispersionFastFamily.toSmall.adaptedShellData y
    let s := infraredScale A.shell 0
    ∃ P : GMT20Parameters,
      P.discriminant = |LinearMap.det A.A.toLinearEquiv.toLinearMap| ∧
      ∀ q : ℝ × ℝ,
        Real.exp (-(GMT20Parameters.planeNorm (P.chartInv q))^2 / 4) =
          Real.exp (-((s / Real.sqrt |LinearMap.det A.A.toLinearEquiv.toLinearMap|)^2 *
            (momentumNorm (A.A q) / s)^2) / 4) := by
  dsimp only
  let A := honeycombDressedDispersionFastFamily.toSmall.adaptedShellData y
  have hn : referencePlanar_coordinateDet A ≠ 0 := referencePlanar_coordinateDet_ne_zero A
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · refine ⟨referencePlanar_gmt20ReflectedParameters A hneg χ,
      referencePlanar_gmt20Reflected_discriminant A hneg χ, ?_⟩
    intro q
    exact referencePlanar_gmt20Reflected_multiplier A hneg χ _
      (referencePlanar_dressed_scale_det_pos y).1 q
  · refine ⟨referencePlanar_gmt20Parameters A hpos χ, ?_, ?_⟩
    · rw [referencePlanar_gmt20Parameters_discriminant,
        ← referencePlanar_coordinateDet_eq_det, abs_of_pos hpos]
    · intro q
      have hm := referencePlanar_gmt20Parameters_multiplier_det A hpos χ _
        (referencePlanar_dressed_scale_det_pos y).1 q
      dsimp only [A] at hpos hm
      simpa only [← referencePlanar_coordinateDet_eq_det, abs_of_pos hpos] using hm

end TiltedIsing.Impl.RG
