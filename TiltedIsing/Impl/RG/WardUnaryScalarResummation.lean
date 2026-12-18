-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRowFamily
import all TiltedIsing.Impl.Reference.ReceivingSeries
import Mathlib.Tactic

public section

open PowerSeries

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem scalarMoment_tsum {m n : ℕ} (F : Alg m →ₗ[ℂ] Alg n)
    {X : Alg m} (hX : scalarPart X = 0) :
    (∑' r, scalarPart (coeff r (firstSourceExternalMomentSeries F X))) =
      scalarPart (F (expTrunc X)) := by
  rw [tsum_eq_sum (s := Finset.range (4*m + 2))]
  · simp [firstSourceExternalMomentSeries, expTrunc, map_sum]
  · intro r hr
    have h : 4*m + 1 ≤ r := by simp only [Finset.mem_range, not_lt] at hr; omega
    simp [firstSourceExternalMomentSeries, pow_eq_zero_of_scalarPart_eq_zero_of_le hX h]

private theorem markedStepLog_scalar_hasSum_of_scalarSummable
    {m n : ℕ} (F : Alg m →ₗ[ℂ] Alg n) (hF : F 1 = 1) {X : Alg m}
    (hX : scalarPart X = 0) (J : Alg m) (hW : scalarPart (F (expTrunc X)) ≠ 0)
    (hs : Summable fun r => ‖scalarPart (coeff r (markedStepLogSeries F X J))‖) :
    HasSum (fun r => scalarPart (coeff r (markedStepLogSeries F X J)))
      (scalarPart (F (expTrunc X * J)) / scalarPart (F (expTrunc X))) := by
  let a := (ExteriorAlgebra.algebraMapInv : Alg n →ₐ[ℂ] ℂ).toRingHom
  let M := PowerSeries.map a (firstSourceExternalMomentSeries F X)
  let R := PowerSeries.map a (markedStepLogSeries F X J)
  have hR (r : ℕ) : coeff r R = scalarPart (coeff r (markedStepLogSeries F X J)) := by
    rw [PowerSeries.coeff_map]
    exact (scalarPart_apply _).symm
  have hM (r : ℕ) : coeff r M = scalarPart (coeff r (firstSourceExternalMomentSeries F X)) := by
    rw [PowerSeries.coeff_map]
    exact (scalarPart_apply _).symm
  have hMs : Summable fun r => ‖coeff r M‖ := by
    apply summable_of_ne_finset_zero (s := Finset.range (4*m + 1))
    intro r hr
    have h : 4*m + 1 ≤ r := by simpa only [Finset.mem_range, not_lt] using hr
    rw [hM]
    simp [firstSourceExternalMomentSeries, pow_eq_zero_of_scalarPart_eq_zero_of_le hX h]
  have hRs : Summable fun r => ‖coeff r R‖ := by simpa only [hR] using hs
  have hm : (∑' r, coeff r M) = scalarPart (F (expTrunc X)) := by
    simp only [hM, scalarMoment_tsum F hX]
  have hP : M*R = PowerSeries.map a (markedStepMomentSeries F X J) := by
    dsimp only [M, R]
    rw [← map_mul, momentSeries_mul_markedStepLogSeries F hF]
  have hObs : (∑' r, coeff r (M*R)) = scalarPart (F (expTrunc X * J)) := by
    rw [hP]
    have hc (r : ℕ) : coeff r (PowerSeries.map a (markedStepMomentSeries F X J)) =
        scalarPart (coeff r (firstSourceExternalMomentSeries (F.comp (LinearMap.mulRight ℂ J)) X)) := by
      rw [PowerSeries.coeff_map]
      exact (scalarPart_apply _).symm
    simp only [hc, scalarMoment_tsum _ hX, LinearMap.comp_apply, LinearMap.mulRight_apply]
  have hh := tsum_coeff_mul M R hMs hRs
  rw [hm, hObs, mul_comm] at hh
  have he := (eq_div_iff hW).mpr hh
  have h := hRs.of_norm.hasSum
  rw [he] at h
  simpa only [hR] using h

/-- Summability of the scalar coefficients suffices to read the actual
unary shell emission. The moment resummation takes place after the
augmentation, on the same native receiving vacuum. -/
theorem wardUnaryScalar_hasSum_coeff_of_scalarSummable
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (j : ℕ) (z : Field D L)
    (hW : nativeReceivingVacuum D (g : ℂ) L j ≠ 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D (g : ℂ) j)
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian (g : ℂ) j L))
    let J := substitute (rescaleEven (nativeDivisor D (g : ℂ) j)⁻¹ z)
    let F := partialWick (nativeReceivingCovariance D (g : ℂ) L j)
    let b (r : ℕ) := scalarPart (coeff r (markedStepLogSeries F X J))
    scalarPart X = 0 → Summable (fun r => ‖b r‖) →
      HasSum b (scalarPart (read D g L false j 0 0 z)) := by
  intro c P X J F b hX hs
  have h₀ : scalarPart (F (expTrunc X)) ≠ 0 := hW
  have hRead :
      scalarPart (read D g L false j 0 0 z) =
        scalarPart (F (expTrunc X * J)) / scalarPart (F (expTrunc X)) := by
    let W := packet7C3WardAbsorbedWeight D (g : ℂ) L j (0,0,z)
    change scalarPart W.mixedLog = _
    have hOrd : W.ordinary = F (expTrunc X) := rfl
    have hLeft : W.left = 0 := by
      change F (expTrunc X * substitute (rescaleEven (nativeDivisor D (g : ℂ) j)⁻¹ 0)) = 0
      simp only [map_zero, mul_zero]
    have hMixed : W.mixed = F (expTrunc X * J) := by
      change F (expTrunc X * (J + substitute (rescaleEven (nativeDivisor D (g : ℂ) j)⁻¹ 0) *
        substitute (rescaleEven (nativeDivisor D (g : ℂ) j)⁻¹ 0))) = _
      simp only [map_zero, zero_mul, add_zero]
    have hWN : scalarPart W.ordinary ≠ 0 := hOrd.symm ▸ h₀
    rw [W.scalarPart_mixedLog hWN, hOrd, hLeft, hMixed, map_zero, zero_div, zero_mul, sub_zero]
  rw [hRead]
  exact markedStepLog_scalar_hasSum_of_scalarSummable F
    (partialWick_one (nativeReceivingCovariance D (g : ℂ) L j)) hX J h₀ hs

end TiltedIsing.Impl.RG.Weak51.WardMerger
