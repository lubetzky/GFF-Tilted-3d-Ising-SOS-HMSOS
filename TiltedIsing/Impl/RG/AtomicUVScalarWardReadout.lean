-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicUVScalarChiralitySplit
public import TiltedIsing.Impl.Reference.C3WardZeroStopLimit
import TiltedIsing.Impl.RG.UVWardLabelCalibration
import all TiltedIsing.Impl.RG.WardInputs
import all TiltedIsing.Impl.RG.PlaneShellCard
import all TiltedIsing.Impl.RG.GaussianUVModeConservation
import all TiltedIsing.Impl.Reference.GMT20UVRealVacuum
import all TiltedIsing.Impl.Reference.GMT20UVConnectedLog

/-! # Finite Ward readout of the derivative-first UV scalar -/

public section

namespace TiltedIsing.Impl.RG.Weak51.UVPairDraft

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock
open scoped FourierTransform

private theorem uvWardMoment (D : AdaptedInfraredCutoffData) (u : ℂ) (L : ℝ) (N : ℤ)
    (Y : Alg (dimUV L N)) :
    let b := gmt20NativeUVRadius N
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian u L N
    scalarPart (gmt20NativeRestrictModes b c L
      (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
        (expTrunc (substitute V) * substitute Y))) =
      momentsUV D u L N (gmt20NativeUVBareColourMap (dimUV L N) Y) := by
  intro b c P V
  let H := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
  have hV : V = u • H := by
    simp [V, H, gmt20NativeUVVertex, div_eq_mul_inv, smul_smul, mul_assoc]
  have hOne (X : Alg (dimUV L N)) :
      scalarPart (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
        (substitute X)) =
        gaussianCovarianceFunctional
          (Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N))
          (gmt20NativeUVBareColourMap (dimUV L N) X) := by
    simpa only [pow_one] using
      partialWick_vacuum_moment (gmt20NativeUVCovariance P packet7C3UVProfile c L N) X 1
  have hZero : scalarPart (substitute H) = 0 :=
    scalarPart_nativeUVExponent P packet7C3UVProfile packet7Gaussian 1 L N
  have hExp : expTrunc (substitute V) =
      ∑ k ∈ Finset.range (4 * dimUV L N + 1),
        ((k.factorial : ℂ)⁻¹ * u ^ k) • (substitute H)^k := by
    rw [hV, map_smul, expTrunc, Finset.sum_range_succ, smul_pow,
      pow_eq_zero_of_scalarPart_eq_zero hZero, smul_zero, smul_zero, add_zero]
    simp only [smul_pow, smul_smul]
  rw [scalarPart_restrictModes, hExp, Finset.sum_mul, map_sum, map_sum]
  simp only [momentsUV, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.comp_apply, LinearMap.mul_apply']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, map_smul, map_smul, ← map_pow substitute, ← map_mul substitute,
    hOne, map_mul, map_pow]
  rfl

/-- On the guarded finite UV carrier the derivative for one ordered
chirality pair is the scalar of the corresponding Ward mixed logarithm. -/
theorem derivativeFirstFinite_eq_wardMixedLog (D : AdaptedInfraredCutoffData)
    (g : ℝ) {L : ℝ} (hL : 0 < L) (N : ℤ) (a b : Bool) (J₁ J₂ : Profile)
    (hVac : scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian (g : ℂ) L N) ≠ 0) :
    let A := packet8ChiralitySign a
    let B := packet8ChiralitySign b
    let F₁ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
    let F₂ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
    packet9UVScalarDFAt D g (labels a b J₁ J₂) L N =
      scalarPart (packet7C3WardUVWeight D (g : ℂ) L N A B F₁ F₂).mixedLog := by
  intro A B F₁ F₂
  let W := packet7C3WardUVWeight D (g : ℂ) L N A B F₁ F₂
  let H₁ := packet7C3WardTestedDensity D (g : ℂ) L N A F₁
  let H₂ := packet7C3WardTestedDensity D (g : ℂ) L N B F₂
  let J := packet9BareProfileFourier (labels a b J₁ J₂) (packet9InitialDensity D g)
  let Q := gmt20NativeUVBareColourMap (dimUV L N)
  have hA : decide (A = 1) = a := by cases a <;> decide
  have hB : decide (B = 1) = b := by cases b <;> decide
  have h₁ : sourceUV D L N (J 0) = Q H₁ := by
    apply congrArg Q
    have h := packet9UV_labelledProfileInsertion_eq_wardTestedDensity D g hL N A J₁
    dsimp only at h
    rw [hA] at h
    have hF : J 0 = packet9BareProfileFourier
        (fun (_ : Fin 1) ω => if ω = a then J₁ else 0) (packet9InitialDensity D g) 0 := by
      funext w k
      unfold J packet9BareProfileFourier
      simp only [labels, packet8CoupledProfiles, Matrix.cons_val_zero, Pi.single_apply,
        ite_smul, one_smul, zero_smul]
    rw [hF]
    exact h
  have h₂ : sourceUV D L N (J 1) = Q H₂ := by
    apply congrArg Q
    have h := packet9UV_labelledProfileInsertion_eq_wardTestedDensity D g hL N B J₂
    dsimp only at h
    rw [hB] at h
    have hF : J 1 = packet9BareProfileFourier
        (fun (_ : Fin 1) ω => if ω = b then J₂ else 0) (packet9InitialDensity D g) 0 := by
      funext w k
      unfold J packet9BareProfileFourier
      simp only [labels, packet8CoupledProfiles, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.single_apply, ite_smul, one_smul, zero_smul]
    rw [hF]
    exact h
  have h0 : scalarPart W.ordinary = momentsUV D g L N 1 := by
    simpa only [W, packet7C3WardUVWeight, gmt20NativeUVWeight, map_one, mul_one] using
      uvWardMoment D (g : ℂ) L N 1
  have hLeft : scalarPart W.left = momentsUV D g L N (Q H₁) :=
    uvWardMoment D (g : ℂ) L N H₁
  have hRight : scalarPart W.right = momentsUV D g L N (Q H₂) :=
    uvWardMoment D (g : ℂ) L N H₂
  have hMixed : scalarPart W.mixed = momentsUV D g L N (Q H₁ * Q H₂) := by
    simpa only [W, packet7C3WardUVWeight, H₁, H₂, Q, map_mul, mul_assoc] using
      uvWardMoment D (g : ℂ) L N (H₁ * H₂)
  change finite D g (labels a b J₁ J₂) L N = scalarPart W.mixedLog
  rw [W.scalarPart_mixedLog hVac, h0, hLeft, hRight, hMixed]
  change gmt20MixedDerivative (packet8UVScalarN D (g : ℂ) J L N) = _
  rw [mixedUV, connectedUV_apply, h₁, h₂]
  ring

end TiltedIsing.Impl.RG.Weak51.UVPairDraft
