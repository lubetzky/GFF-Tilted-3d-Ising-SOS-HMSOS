-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedLinearCovariance
import Mathlib.Tactic

/-! # Linearized shell multipliers in the adapted unit frame

The identities here include the shell numerator, the initial scale, and the
chirality phases. They are momentum-symbol identities; transport of the
Fourier measure and interaction is a separate step.
-/

public section

namespace TiltedIsing.Impl.RG

/-- The initial adapted linearized shell multiplier is the unit-frame
reference multiplier with its scale and positive-chirality phase. -/
theorem referencePlanar_adapted_linearShell_plus
    (D : AdaptedInfraredCutoffData)
    (hχ : D.shell.chi = honeycombShellCutoff) (q : ℝ × ℝ) :
    (adaptedInfraredShellCutoff D 0 q : ℂ) / linearDispersion D.shell 0 q =
      ((infraredScale D.shell 0 : ℂ) * Complex.I)⁻¹ *
        referenceDensityShellProfilePropagator 0 true
          (D.A ((infraredScale D.shell 0)⁻¹ • q)) := by
  let s := infraredScale D.shell 0
  have hs : s ≠ 0 := ne_of_gt (by simp [s, infraredScale, D.shell.dStar.property])
  have hA : D.A q = s • D.A (s⁻¹ • q) := by
    rw [← map_smul, smul_smul, mul_inv_cancel₀ hs, one_smul]
  rw [referencePlanar_initialShellCutoff_adapted D hχ q,
    (referencePlanar_adapted_linearDispersion D q).1, hA]
  simp only [referenceDensityShellProfilePropagator]
  have hd : referenceDensityShellDispersion true (s • D.A (s⁻¹ • q)) =
      (s : ℂ) * referenceDensityShellDispersion true (D.A (s⁻¹ • q)) := by
    simp [referenceDensityShellDispersion, referenceDensityDiracDispersion]
    ring
  rw [hd]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The corresponding negative-chirality identity, including its opposite
phase, holds even at zeros of the totalized dispersion. -/
theorem referencePlanar_adapted_linearShell_minus
    (D : AdaptedInfraredCutoffData)
    (hχ : D.shell.chi = honeycombShellCutoff) (q : ℝ × ℝ) :
    (adaptedInfraredShellCutoff D 0 q : ℂ) / linearDispersion D.shell 1 q =
      ((infraredScale D.shell 0 : ℂ) * (-Complex.I))⁻¹ *
        referenceDensityShellProfilePropagator 0 false
          (D.A ((infraredScale D.shell 0)⁻¹ • q)) := by
  let s := infraredScale D.shell 0
  have hs : s ≠ 0 := ne_of_gt (by simp [s, infraredScale, D.shell.dStar.property])
  have hA : D.A q = s • D.A (s⁻¹ • q) := by
    rw [← map_smul, smul_smul, mul_inv_cancel₀ hs, one_smul]
  rw [referencePlanar_initialShellCutoff_adapted D hχ q,
    (referencePlanar_adapted_linearDispersion D q).2, hA]
  simp only [referenceDensityShellProfilePropagator]
  have hd : referenceDensityShellDispersion false (s • D.A (s⁻¹ • q)) =
      (s : ℂ) * referenceDensityShellDispersion false (D.A (s⁻¹ • q)) := by
    simp [referenceDensityShellDispersion, referenceDensityDiracDispersion]
    ring
  rw [hd]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end TiltedIsing.Impl.RG
