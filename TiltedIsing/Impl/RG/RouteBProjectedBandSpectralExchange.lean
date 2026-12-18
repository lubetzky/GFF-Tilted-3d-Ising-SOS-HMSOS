-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedBandMixedMomentum
public import TiltedIsing.Impl.RG.JetKernelFormPairing

/-! # Absolute spectral exchange for a smeared mixed contact -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

open Weak51

/-- A joint spectral integral of low mixed-flavour momenta vanishes after
the absolutely summable anchor profile is exchanged with the integral. -/
theorem routeBBandProfile_mixedLocal_spectral_hasSum_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : AdaptedInfraredCutoffData) (j : ℕ) {v u : Fin 2} (hvu : v ≠ u)
    (r : ℝ) (A : ℤ × ℤ → ℂ) (hA : RouteBBandProfile r A)
    (hr : r ≤ momentumTorusDistance (D.shell.p 0) (D.shell.p 1) / 8)
    (qB qW : Ω → ℝ × ℝ) (g : Ω → ℂ) (hg : Integrable g μ)
    (hm : ∀ z, AEStronglyMeasurable (fun t =>
      renormalizedLatticeCharacter ((D.shell.p v - D.shell.p u) + (qB t - qW t))
        (selectedPatchFourierCoord z) * g t) μ)
    (hB : ∀ᵐ t ∂μ, momentumNorm ((movingNativeChart D).A (qB t)) ≤
      2 * infraredScale (movingNativeChart D).shell j)
    (hW : ∀ᵐ t ∂μ, momentumNorm ((movingNativeChart D).A (qW t)) ≤
      2 * infraredScale (movingNativeChart D).shell j) :
    HasSum (fun z => A z * ∫ t,
      renormalizedLatticeCharacter ((D.shell.p v - D.shell.p u) + (qB t - qW t))
        (selectedPatchFourierCoord z) * g t ∂μ) 0 := by
  have h := jetKernel_relative_integral A hA.1 μ
    (fun z t => renormalizedLatticeCharacter
      ((D.shell.p v - D.shell.p u) + (qB t - qW t))
      (selectedPatchFourierCoord z) * g t)
    hm (fun t => ‖g t‖) hg.norm (fun z => by
      filter_upwards with t
      simp only [norm_mul, renormalizedLatticeCharacter_norm, one_mul, le_refl])
  have hz : (∫ t, ∑' z, A z *
      (renormalizedLatticeCharacter ((D.shell.p v - D.shell.p u) + (qB t - qW t))
        (selectedPatchFourierCoord z) * g t) ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hB, hW] with t htB htW
    change (∑' z, A z * (renormalizedLatticeCharacter
      ((D.shell.p v - D.shell.p u) + (qB t - qW t))
      (selectedPatchFourierCoord z) * g t)) = (0 : ℂ)
    simp only [← mul_assoc, tsum_mul_right,
      routeBBandProfile_mixedLocal_fourier_eq_zero D j hvu r A hA hr _ _ htB htW,
      zero_mul]
  simpa only [hz] using h

end TiltedIsing.Impl.RG
