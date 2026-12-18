-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeSeries

/-! # Native source series with an independently tested chirality -/

public section

open Filter PowerSeries

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A fixed outgoing chirality reads the full native logarithm of either
incoming unit source. The signed zero order includes its direct carry. -/
theorem routeB_nativeOutgoingProbe_eq_carry_add_self_add_positive_of_vacuumLog
    (D : AdaptedInfraredCutoffData) (g : ℂ) (wIn wOut : ℤˣ) (L : ℝ) (j : ℕ)
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L))
    let C := nativeReceivingCovariance D g L j
    let S := gmt20NativeSourcePotential P packet7C3UVProfile c packet7Gaussian g wIn wIn
    let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ (S j L))
    let read := nativeOutgoingProbe D g wOut L (j+1)
    Summable (fun n => ‖scalarPart (stepLogCoefficient C X n)‖) →
    HasSum (fun n : ℕ => read (coeff (n+1) (markedStepLogSeries (partialWick C) X J)))
      (read (S (j+1) L) -
        (nativeCarry D j g * nativeOutgoingProbe D g wOut L j (S j L) +
          read (nativeSelfContraction D g L j (S j L)))) := by
  intro c P V X C S J read hVac
  let B := markedStepLogSeries (partialWick C) X J
  have hFull : HasSum (fun n => read (coeff n B)) (read (S (j+1) L)) := by
    have hProbe := routeB_nativeDiagonalProbe_hasSum_of_neutralRows c L (c/2*L)
      (0, 0) wOut (fun n => coeff n B) (S (j+1) L)
    have hRows (u : Finset (Fin (4 * irDim c L))) (hu : u.Nonempty) :=
      nativeSourceSuccessor_coord_hasSum_of_vacuumLog D g wIn L j hUV hIR hVac u hu
    simpa only [read, nativeOutgoingProbe, LinearMap.smul_apply, smul_eq_mul] using
      (hProbe (fun u hu _ => hRows u hu)).mul_left ((nativeDivisor D g (j+1))⁻¹)
  have hZero := routeB_nativeOutgoingDiagonal_zero_eq_carry_add_self D g wOut L j (S j L)
  change read (partialWick C J) = _ at hZero
  have hTail := (hasSum_nat_add_iff' 1).mpr hFull
  simpa only [Finset.sum_range_one, B, coeff_zero_markedStepLogSeries, hZero] using hTail

end TiltedIsing.Impl.Reference.Packet7R1
