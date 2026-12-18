-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceTerminalTailDefs
public import TiltedIsing.Impl.RG.GaussianUVInput
import TiltedIsing.Impl.RG.PlaneShellCard
import TiltedIsing.Impl.RG.ReferenceDensitySchwartzPotential
import TiltedIsing.Impl.RG.SharpTwoEdgeWardReferenceBridge
import Mathlib.Tactic.Ring

/-! # The fixed-period Fourier budget for the source profiles -/

public section

open FourierTransform
open scoped FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- The Gaussian UV input expresses the same admissibility condition at scale zero. -/
theorem packet9TorusSize_zero_eq_uvTorusSize (D : AdaptedInfraredCutoffData) (L : ℝ) :
    packet9TorusSize D L 0 = packet8UVTorusSize D L := by
  unfold packet9TorusSize packet8UVTorusSize packet8UVLengthUnit
  rw [packet9_infraredScale_zero]
  ring

/-- Each calibrated profile has a finite sum of absolute Fourier amplitudes at fixed
positive period. The bound includes the area factor of the finite plane-wave expansion. -/
theorem packet9BareProfileFourier_sample_norm_summable
    (D : AdaptedInfraredCutoffData) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (d : ℤˣ → ℂ)
    {L : ℝ} (hL : 0 < L) (i : Fin m) (w : ℤˣ) :
    Summable (fun n : ℤ × ℤ =>
      ‖packet9BareProfileFourier J d i w (packet8UVTransfer D L n) / (L : ℂ)^2‖) := by
  let P := packet7C3Parameters D
  let E : (ℝ × ℝ) ≃ₗ[ℝ] ReferenceSamplingPlane :=
    (LinearEquiv.finTwoArrow ℝ ℝ).symm.trans (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
  let chart := (E.symm.trans (P.chartLinearEquiv.trans E)).toContinuousLinearEquiv
  let F : 𝓢(ReferenceSamplingPlane, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ chart (𝓕 (J i (decide (w = 1))))
  have hfreq (n : ℤ × ℤ) :
      (2 * Real.pi)⁻¹ • E (packet8UVTransfer D L n) =
        chart (E ((n.1 : ℝ) / L, (n.2 : ℝ) / L)) := by
    have hscale : (2 * Real.pi)⁻¹ • (2 * Real.pi / L * (n.1 : ℝ),
        2 * Real.pi / L * (n.2 : ℝ)) = ((n.1 : ℝ) / L, (n.2 : ℝ) / L) := by
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [Real.pi_ne_zero, hL.ne']
    change _ = E (P.chartLinearEquiv ((n.1 : ℝ) / L, (n.2 : ℝ) / L))
    rw [← hscale, map_smul, map_smul]
    rfl
  have hsample (n : ℤ × ℤ) :
      packet9BareProfileFourier J d i w (packet8UVTransfer D L n) =
        (d w)⁻¹ * referenceDensitySourceFourierSample L (𝓕⁻ F) n := by
    unfold packet9BareProfileFourier referenceDensitySourceFourierSample
    simp only [← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
    simp only [F, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
    rw [← show E (packet8UVTransfer D L n) = WithLp.toLp 2
      ![(packet8UVTransfer D L n).1, (packet8UVTransfer D L n).2] from rfl,
      ← show E ((n.1 : ℝ) / L, (n.2 : ℝ) / L) = WithLp.toLp 2
        ![(n.1 : ℝ) / L, (n.2 : ℝ) / L] from rfl, hfreq]
  simpa only [hsample, norm_div, norm_inv, norm_mul, div_eq_mul_inv, mul_right_comm] using
    ((referenceDensitySourceFourierSample_norm_summable L hL (𝓕⁻ F)).mul_left
      (‖(d w)⁻¹‖ * ‖(L : ℂ)^2‖⁻¹))

end TiltedIsing.Impl.RG.Weak51
