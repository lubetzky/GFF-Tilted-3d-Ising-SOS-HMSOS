-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PlaneShellCard
public import TiltedIsing.Impl.Reference.C3WardProfileInsertion
import TiltedIsing.Impl.Reference.C3WardCalibration

/-! # Label calibration for the two-source UV plane comparison -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference
open scoped FourierTransform SchwartzMap

/-- A single chirality in the list uses the same insertion as the
periodized Ward profile with its real-coupling initial density. -/
theorem packet9UV_labelledProfileInsertion_eq_wardTestedDensity
    (D : AdaptedInfraredCutoffData) (g : ℝ) {L : ℝ} (hL : 0 < L) (N : ℤ)
    (w : ℤˣ) (J : 𝓢(ReferenceSamplingPlane, ℂ)) :
    let Jhat (k : ℝ × ℝ) := 𝓕 (J : ReferenceSamplingPlane → ℂ)
      ((2 * Real.pi)⁻¹ • (WithLp.toLp 2 ![k.1, k.2] : ReferenceSamplingPlane))
    let source (_ : Fin 1) (a : Bool) := if a = decide (w = 1) then J else 0
    gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N
      (packet9BareProfileFourier source (packet9InitialDensity D g) 0) =
    packet7C3WardTestedDensity D (g : ℂ) L N w (packet7C3WardPeriodizedFourier D L Jhat) := by
  classical
  intro Jhat source
  rw [packet7C3WardTestedDensity_eq_normalizedProfileInsertion D (g : ℂ) L hL N w Jhat,
    packet7C3WardInitialDensity_real]
  have hZero (q : ReferenceSamplingPlane) :
      𝓕 (0 : ReferenceSamplingPlane → ℂ) q = 0 := by
    simp [Real.fourier_eq, VectorFourier.fourierIntegral]
  have hFourier : packet9BareProfileFourier source (packet9InitialDensity D g) 0 =
      fun w' q => (packet7C3OutgoingDensity D g 0 w)⁻¹ * (if w' = w then Jhat q else 0) := by
    funext w' q
    rcases Int.units_eq_one_or w with hw | hw <;>
      rcases Int.units_eq_one_or w' with hw' | hw' <;>
      simp [packet9BareProfileFourier, packet9InitialDensity, source, Jhat, hw, hw', hZero]
  rw [hFourier]
  unfold gmt20NativeProfileInsertion
  simp_rw [Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro u hu
  congr 1
  ring

end TiltedIsing.Impl.RG.Weak51
