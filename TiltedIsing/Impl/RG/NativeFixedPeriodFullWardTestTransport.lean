-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.NativeFixedPeriodFullWardQuantifiers
public import TiltedIsing.Impl.RG.ReferenceLatticeHigherAnnularSource
import Mathlib.Tactic

/-! # Fourier test transport at the native period -/

@[expose] public section

open scoped FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference GMT20Parameters

/-- The sampling frequency of the honeycomb reference lattice is carried by
the matched Ward chart to the original native momentum in length units. -/
theorem packet9FullWardReferenceChart_fourierFrequency
    (D : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0)
    (k : ℤ × ℤ) :
    packet9FullWardReferenceChart D
        (referenceLatticeFourierFrequency (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) hB k) =
      (2 * Real.pi)⁻¹ • (WithLp.toLp 2
        ![(packet7C3Parameters D).chart (packet7C3WardPeriodicMode L k) |>.1,
          (packet7C3Parameters D).chart (packet7C3WardPeriodicMode L k) |>.2] :
          ReferenceSamplingPlane) := by
  let E : (ℝ × ℝ) ≃ₗ[ℝ] ReferenceSamplingPlane :=
    (LinearEquiv.finTwoArrow ℝ ℝ).symm.trans
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
  let ξ := referenceLatticeFourierFrequency
    (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) hB k
  have hfreq := referenceLatticeFourierFrequency_periodicMomentum
    (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) hB k
  have hperiod : referenceLatticePeriodicMomentum
      (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) k = packet7C3WardPeriodicMode L k := by
    rw [referenceLatticePeriodicMomentum_smul_one_eq hL.ne']
    ext <;> simp [packet7C3WardPeriodicMode, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring
  rw [hperiod] at hfreq
  have hcoord : E.symm ξ = (2 * Real.pi)⁻¹ • packet7C3WardPeriodicMode L k := by
    have hE : E.symm ξ = (ξ.ofLp 0, ξ.ofLp 1) := by
      apply Prod.ext <;> simp [E]
    rw [hE]
    apply Prod.ext
    · have hf := congrArg Prod.fst hfreq
      change (2 * Real.pi) * ξ.ofLp 0 = _ at hf
      calc
        ξ.ofLp 0 = (2 * Real.pi)⁻¹ * ((2 * Real.pi) * ξ.ofLp 0) := by
          field_simp [show (2 * Real.pi : ℝ) ≠ 0 by positivity]
        _ = (2 * Real.pi)⁻¹ * (packet7C3WardPeriodicMode L k).1 := by rw [hf]
        _ = ((2 * Real.pi)⁻¹ • packet7C3WardPeriodicMode L k).1 := by simp
    · have hf := congrArg Prod.snd hfreq
      change (2 * Real.pi) * ξ.ofLp 1 = _ at hf
      calc
        ξ.ofLp 1 = (2 * Real.pi)⁻¹ * ((2 * Real.pi) * ξ.ofLp 1) := by
          field_simp [show (2 * Real.pi : ℝ) ≠ 0 by positivity]
        _ = (2 * Real.pi)⁻¹ * (packet7C3WardPeriodicMode L k).2 := by rw [hf]
        _ = ((2 * Real.pi)⁻¹ • packet7C3WardPeriodicMode L k).2 := by simp
  change E ((packet7C3Parameters D).chartLinearEquiv (E.symm ξ)) = _
  rw [hcoord]
  simp only [map_smul]
  rfl

/-- At every honeycomb reference-lattice frequency, the calibrated test has
the native transported Fourier coefficient, with the field-order sign. -/
theorem packet9FullWardReferenceTest_fourier_at_honeycombFrequency
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (a : EdgeSourceProfiles) (k : ℕ+) (ω : Bool) (L : ℝ) (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0)
    (p : ℤ × ℤ) :
    𝓕 (packet9FullWardReferenceTest D u c a k ω : ReferenceSamplingPlane → ℂ)
        (referenceLatticeFourierFrequency (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) hB p) =
      (-packet7C3WardLabelCalibration D (u : ℂ) (packet9WardUnit ω)) *
        𝓕 (packet9TransportedSourceR c a k ω : ReferenceSamplingPlane → ℂ)
          ((2 * Real.pi)⁻¹ • (WithLp.toLp 2
            ![(packet7C3Parameters D).chart (packet7C3WardPeriodicMode L p) |>.1,
              (packet7C3Parameters D).chart (packet7C3WardPeriodicMode L p) |>.2] :
            ReferenceSamplingPlane)) := by
  rw [packet9FullWardReferenceTest_fourier,
    packet9FullWardReferenceChart_fourierFrequency D L hL hB p]

/-- The calibration carries each native chiral insertion to the same calibrated source
coefficient sampled by the honeycomb reference test at every retained transfer. -/
theorem packet9_chiralInsertion_eq_honeycombWardTest_transferSum
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (L : ℝ) (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0)
    (N : ℕ) (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (a : EdgeSourceProfiles) (k : ℕ+) (ω : Bool) :
    let P := packet7C3Parameters G
    let D := referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N
    let F := (ExteriorAlgebra.map (packet7C3WardCarrierFieldMap G L hB N)).comp
      (gmt20NativeUVBareColourMap (irDim (gmt20NativeUVRadius N) L))
    F (gmt20NativeProfileInsertion P packet7C3UVProfile L N
      (fun w q => if w = packet9WardUnit ω then
        packet9BareProfileFourier
          (fun (_ : Fin 1) ω' => packet9TransportedSourceR c a k ω')
          (packet9InitialDensity G u) 0 w q else 0)) =
      ∑ p ∈ packet7C3WardTransferSet L N,
        𝓕 (packet9FullWardReferenceTest G u c a k ω : ReferenceSamplingPlane → ℂ)
          (referenceLatticeFourierFrequency (L • 1) hB p) •
          referenceLatticeCarrierDensityFourier D ω p := by
  intro P D F
  let J₀ : Fin 1 → Bool → 𝓢(ReferenceSamplingPlane, ℂ) :=
    fun _ ω' => packet9TransportedSourceR c a k ω'
  have h := TiltedIsing.Impl.Reference.packet9_chiralInsertion_eq_fullWard_of_profile
    G hχ L hL hB N (J := J₀) (i := 0) u (packet9WardUnit ω)
  have hbool : decide (packet9WardUnit ω = 1) = ω := by
    cases ω <;> simp [packet9WardUnit]
  rw [h, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [packet9FullWardReferenceTest_fourier_at_honeycombFrequency
    G u c a k ω L hL hB p]
  simp [J₀, hbool, packet9WardUnit, smul_smul, D]

end TiltedIsing.Impl.RG.Weak51
