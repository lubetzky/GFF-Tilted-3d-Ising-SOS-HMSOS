-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeRootOrders
public import TiltedIsing.Impl.Reference.ReceivingContractions
public import TiltedIsing.Impl.Reference.NativeLagRows
import TiltedIsing.Impl.Reference.ReceivingParity

/-! # The signed diagonal series in outgoing field units -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter PowerSeries
open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- In outgoing field units, the actual native diagonal probe is the
sum of the zeroth ordinary order and the positive marked orders.
The zeroth order is the Wick transfer of the divided source input. -/
theorem routeB_nativeOutgoingDiagonal_hasSum_positive_of_vacuumLog
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L))
    let C := nativeReceivingCovariance D g L j
    let S := gmt20NativeSourcePotential P packet7C3UVProfile c packet7Gaussian g w w
    let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ (S j L))
    let read := nativeOutgoingProbe D g w L (j+1)
    Summable (fun n => ‖scalarPart (stepLogCoefficient C X n)‖) →
    HasSum (fun n : ℕ => read (coeff (n+1) (markedStepLogSeries (partialWick C) X J)))
      (read (S (j+1) L) - read (partialWick C J)) := by
  intro c P V X C S J read hVac
  have h := routeB_nativeDiagonalProbe_hasSum_rootedOrders_of_vacuumLog
    D g w L j (nativeDivisor D g (j+1))⁻¹ hUV hIR hVac
  have hFull : HasSum (fun n : ℕ => read (coeff n (markedStepLogSeries (partialWick C) X J)))
      (read (S (j+1) L)) := by
    refine h.congr_fun fun n => ?_
    have hCoeff := coeff_nativeReceiving_markedStepLogSeries_eq_rootedCumulant
      D g L j (S j L) n
      (parityMap_gmt20NativeSourcePotential P packet7C3UVProfile c packet7Gaussian g w w j L)
    exact congrArg read hCoeff
  simpa only [Finset.sum_range_one, coeff_zero_markedStepLogSeries] using
    (hasSum_nat_add_iff' 1).mpr hFull

/-- The native diagonal at ordinary order zero keeps the carry and the
signed self-contraction. The probe removes the scalar normalization in
the free insertion. -/
theorem routeB_nativeOutgoingDiagonal_zero_eq_carry_add_self
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (S : Alg (irDim (packet7InitialRadius D) L)) :
    let U := rescaleEven (nativeDivisor D g j)⁻¹ S
    let C := nativeReceivingCovariance D g L j
    let read := nativeOutgoingProbe D g w L (j+1)
    read (partialWick C (substitute U)) =
      nativeCarry D j g * nativeOutgoingProbe D g w L j S +
        read (nativeSelfContraction D g L j S) := by
  classical
  intro U C read
  let c := packet7InitialRadius D
  have hScalar (x : ℂ) : read (algebraMap ℂ _ x) = 0 := by
    unfold read nativeOutgoingProbe
    rw [LinearMap.smul_apply]
    by_cases hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L
    · obtain ⟨hu, _, h⟩ := routeB_nativeDiagonalProbe_eq_neutralCoord c L (c/2*L) (0,0) w hn
      rw [h, LinearMap.smul_apply, coord_algebraMap_of_nonempty hu, smul_zero, smul_zero]
    · rw [nativeSourceProbe, dite_eq_right hn, LinearMap.zero_apply, smul_zero]
  have hFree := logInsertion_mul_of_vacuum (W := (1 : Alg (irDim c L)))
    (by rw [scalarPart_one]; exact one_ne_zero) (partialWick C (substitute U))
  rw [one_mul] at hFree
  have hSelf : nativeSelfContraction D g L j S =
      gmt20NativeLogInsertion 1 (partialWick C (substitute U)) - U := rfl
  rw [hSelf, hFree, map_sub, map_sub, hScalar, sub_zero]
  rw [← nativeOutgoingProbe_rescale D g w L j S]
  change _ = read U + (read (partialWick C (substitute U)) - read U)
  abel

/-- The calibrated finite density is the sum of the tested zeroth and
positive ordinary orders with the common initial density normalization. -/
theorem routeB_nativeFiniteDensity_eq_zero_add_positive_of_vacuumLog
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L))
    let C := nativeReceivingCovariance D g L j
    let S := gmt20NativeSourcePotential P packet7C3UVProfile c packet7Gaussian g w w
    let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ (S j L))
    let read := nativeOutgoingProbe D g w L (j+1)
    Summable (fun n => ‖scalarPart (stepLogCoefficient C X n)‖) →
    nativeFiniteDensity D g w L (j+1) = (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ *
      ((nativeCarry D j g * nativeOutgoingProbe D g w L j (S j L) +
        read (nativeSelfContraction D g L j (S j L))) +
        ∑' n : ℕ, read (coeff (n+1) (markedStepLogSeries (partialWick C) X J))) := by
  intro c P V X C S J read hVac
  have hTail := (routeB_nativeOutgoingDiagonal_hasSum_positive_of_vacuumLog D g w L j hUV hIR hVac).tsum_eq
  have hZero := routeB_nativeOutgoingDiagonal_zero_eq_carry_add_self D g w L j (S j L)
  change read (partialWick C J) = _ at hZero
  change (∑' n : ℕ, read (coeff (n+1) (markedStepLogSeries (partialWick C) X J))) =
    read (S (j+1) L) - read (partialWick C J) at hTail
  rw [← hZero, hTail, add_comm (read (partialWick C J)), sub_add_cancel]
  simp only [nativeFiniteDensity, nativeCalibratedInsertion, read, map_smul, smul_eq_mul, S, P, c]

end TiltedIsing.Impl.Reference.Packet7R1
