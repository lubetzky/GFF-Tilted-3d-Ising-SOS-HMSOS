-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedFourierJacobian
import Mathlib.Tactic

/-! # Fourier-integral change of frame

The Jacobian and chiral multiplier identities combine here at the level of
Fourier integrals. Transport of the interacting Grassmann measure and its
endpoint coefficients remains a separate obligation.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- Integrating a measurable Fourier integrand after the adapted unit-frame
map produces the two-dimensional Jacobian. -/
theorem referencePlanar_adapted_fourierIntegral
    (D : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s)
    (f : (ℝ × ℝ) → ℂ) (hf : StronglyMeasurable f) :
    (∫ q, f (D.A (s⁻¹ • q))) =
      (s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) • ∫ k, f k := by
  have hm : Measurable (fun q : ℝ × ℝ => D.A (s⁻¹ • q)) :=
    D.A.continuous.measurable.comp (measurable_const_smul _)
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,
    referencePlanar_adapted_fourierJacobian_explicit D s hs, integral_smul_measure]
  rw [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (abs_nonneg _))]

/-- Fourier-integrated positive-chirality shell, including the chiral phase
and the change-of-variables Jacobian. The test is expressed in the unit frame. -/
theorem referencePlanar_adapted_fourierShell_plus
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (f : (ℝ × ℝ) → ℂ)
    (hf : StronglyMeasurable (fun k => f k * referenceDensityShellProfilePropagator 0 true k)) :
    (∫ q, f (D.A ((infraredScale D.shell 0)⁻¹ • q)) *
      ((adaptedInfraredShellCutoff D 0 q : ℂ) / linearDispersion D.shell 0 q)) =
      ((infraredScale D.shell 0 : ℂ) * Complex.I)⁻¹ *
        ((infraredScale D.shell 0)^2 /
          |LinearMap.det D.A.toLinearEquiv.toLinearMap|) •
            ∫ k, f k * referenceDensityShellProfilePropagator 0 true k := by
  have hs : 0 < infraredScale D.shell 0 := by
    simp [infraredScale, D.shell.dStar.property]
  calc
    _ = ∫ q, ((infraredScale D.shell 0 : ℂ) * Complex.I)⁻¹ *
        (f (D.A ((infraredScale D.shell 0)⁻¹ • q)) *
          referenceDensityShellProfilePropagator 0 true
            (D.A ((infraredScale D.shell 0)⁻¹ • q))) := by
      apply integral_congr_ae
      filter_upwards with q
      rw [referencePlanar_adapted_linearShell_plus D hχ q]
      ring
    _ = _ := by
      rw [integral_const_mul, referencePlanar_adapted_fourierIntegral D _ hs _ hf]

/-- Fourier-integrated negative-chirality shell, including the chiral phase
and the change-of-variables Jacobian. The test is expressed in the unit frame. -/
theorem referencePlanar_adapted_fourierShell_minus
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (f : (ℝ × ℝ) → ℂ)
    (hf : StronglyMeasurable (fun k => f k * referenceDensityShellProfilePropagator 0 false k)) :
    (∫ q, f (D.A ((infraredScale D.shell 0)⁻¹ • q)) *
      ((adaptedInfraredShellCutoff D 0 q : ℂ) / linearDispersion D.shell 1 q)) =
      ((infraredScale D.shell 0 : ℂ) * (-Complex.I))⁻¹ *
        ((infraredScale D.shell 0)^2 /
          |LinearMap.det D.A.toLinearEquiv.toLinearMap|) •
            ∫ k, f k * referenceDensityShellProfilePropagator 0 false k := by
  have hs : 0 < infraredScale D.shell 0 := by
    simp [infraredScale, D.shell.dStar.property]
  calc
    _ = ∫ q, ((infraredScale D.shell 0 : ℂ) * (-Complex.I))⁻¹ *
        (f (D.A ((infraredScale D.shell 0)⁻¹ • q)) *
          referenceDensityShellProfilePropagator 0 false
            (D.A ((infraredScale D.shell 0)⁻¹ • q))) := by
      apply integral_congr_ae
      filter_upwards with q
      rw [referencePlanar_adapted_linearShell_minus D hχ q]
      ring
    _ = _ := by
      rw [integral_const_mul, referencePlanar_adapted_fourierIntegral D _ hs _ hf]

end TiltedIsing.Impl.RG
