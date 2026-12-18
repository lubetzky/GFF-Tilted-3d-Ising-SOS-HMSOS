-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityNativeBirthOrders
import all TiltedIsing.Impl.Reference.FreeInsertion
import TiltedIsing.Impl.Reference.ReceivingParity

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock PowerSeries

private theorem nativeOutgoingProbe_logInsertion_one (D : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) (L : ℝ) (j : ℕ) (V : Alg (irDim (packet7InitialRadius D) L)) :
    nativeOutgoingProbe D g w L j (gmt20NativeLogInsertion 1 V) =
      nativeOutgoingProbe D g w L j V := by
  classical
  rw [logInsertion_one, map_sub]
  suffices h : nativeOutgoingProbe D g w L j
      (algebraMap ℂ (Alg (irDim (packet7InitialRadius D) L)) (scalarPart V)) = 0 by rw [h, sub_zero]
  unfold nativeOutgoingProbe nativeSourceProbe
  split
  · simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [coord_algebraMap_of_nonempty (by simp)]
    simp
  · simp

/-- At the actual native unit contact the order with no ordinary endpoint
is exactly the outgoing carry. The carry-subtracted column is therefore a
sum over positive ordinary orders on the interacting run. -/
theorem nativeBirthColumn_self_hasSum_positiveOrders_of_vacuumLog
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (j : ℕ)
    (hL : 0 < L) (hm : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hdiv : nativeDivisor D g j ≠ 0) (hnext : nativeDivisor D g (j + 1) ≠ 0)
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L))
    let C := nativeReceivingCovariance D g L j
    let U := nativeSourceUnit D g w L j
    let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ U)
    let read := nativeOutgoingProbe D g w L (j + 1)
    Summable (fun n => ‖scalarPart (stepLogCoefficient C X n)‖) →
    HasSum (fun n : ℕ => read
      (phiEmbed (((n + 1).factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (Fin.cons (splitAlg J) (fun _ : Fin (n + 1) => splitAlg X)))))
      (nativeBirthColumn D g w L j j) := by
  intro c P V X C U J read hVac
  let F (n : ℕ) := read
    (phiEmbed ((n.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (Fin.cons (splitAlg J) (fun _ : Fin n => splitAlg X))))
  have hsum : HasSum (fun n : ℕ => F n - if n = 0 then nativeCarry D j g else 0)
      (nativeBirthColumn D g w L j j) := by
    simpa only [ite_eq_left rfl, ite_true] using nativeBirthColumn_hasSum_rootedOrders_of_vacuumLog D g w L j j hUV hIR hVac
  have hzero : F 0 = nativeCarry D j g := by
    have hCoeff := coeff_nativeReceiving_markedStepLogSeries_eq_rootedCumulant D g L j U 0
      (parityMap_nativeSourceUnit D g w L j)
    change coeff 0 (markedStepLogSeries (partialWick C) X J) = _ at hCoeff
    unfold F
    rw [← hCoeff, coeff_zero_markedStepLogSeries]
    change nativeOutgoingProbe D g w L (j + 1) (partialWick C J) = _
    rw [← nativeOutgoingProbe_logInsertion_one, show gmt20NativeLogInsertion 1 (partialWick C J) =
      nativeCarry D j g • nativeSourceUnit D g w L (j + 1) from
        freeWick_nativeSourceUnit D g w L j hdiv hnext C,
      map_smul, nativeOutgoingProbe_unit w hL hm (j + 1) hnext, smul_eq_mul, mul_one]
  change HasSum (fun n : ℕ => F (n + 1)) (nativeBirthColumn D g w L j j)
  simpa only [Finset.sum_range_one, hzero, ite_true, ite_eq_left rfl, sub_self,
    ite_eq_right (Nat.succ_ne_zero _), sub_zero] using (hasSum_nat_add_iff' 1).mpr hsum

end TiltedIsing.Impl.Reference.Packet7R1
