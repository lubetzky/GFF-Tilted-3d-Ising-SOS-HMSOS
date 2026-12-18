-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeTransferRepresentation
public import TiltedIsing.Impl.Reference.NativeSourceSymmetry
import TiltedIsing.Impl.Reference.ReceivingParity

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock PowerSeries

private theorem nativeBirthOrder_iterate_even
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (t j : ℕ) :
    parityMap _ (nativeBirthIterate D g w L j t) = nativeBirthIterate D g w L j t := by
  let R := nativeReceivingRemainder D g w L
  let U := R t (nativeSourceUnit D g w L t)
  have hU : parityMap _ U = U :=
    parityMap_nativeReceivingRemainder D g w L t (parityMap_nativeSourceUnit D g w L t)
  change parityMap _ (sourceRemainderEvolution R (t + 1) j U) =
    sourceRemainderEvolution R (t + 1) j U
  induction j with
  | zero => exact hU
  | succ j ih =>
    by_cases h : t + 1 ≤ j
    · simpa only [sourceRemainderEvolution, ite_eq_left h, LinearMap.comp_apply] using
        (parityMap_nativeReceivingRemainder D g w L j ih)
    · simpa only [sourceRemainderEvolution, ite_eq_right h, LinearMap.id_apply] using hU

/-- The native unit column sums the signed receiving cumulants by the
number of ordinary slots. The insertion is the actual native unit or
its propagated trimmed remainder. At zero lag the zeroth order carries
the direct field term, which is subtracted in outgoing units. -/
theorem nativeBirthColumn_hasSum_rootedOrders_of_vacuumLog
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j t : ℕ)
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L))
    let C := nativeReceivingCovariance D g L j
    let U := if t = j then nativeSourceUnit D g w L j else nativeBirthIterate D g w L j t
    let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ U)
    let read := nativeOutgoingProbe D g w L (j + 1)
    Summable (fun n => ‖scalarPart (stepLogCoefficient C X n)‖) →
    HasSum (fun n : ℕ => read
        (phiEmbed ((n.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (Fin.cons (splitAlg J) (fun _ : Fin n => splitAlg X)))) -
      if n = 0 then (if t = j then nativeCarry D j g else 0) else 0)
      (nativeBirthColumn D g w L j t) := by
  classical
  intro c P V X C U J read hVac
  have hU : parityMap _ U = U := by
    by_cases ht : t = j
    · simpa only [U, ite_eq_left ht] using parityMap_nativeSourceUnit D g w L j
    · simpa only [U, ite_eq_right ht] using nativeBirthOrder_iterate_even D g w L t j
  let B := markedStepLogSeries (partialWick C) X J
  let carry := if t = j then nativeCarry D j g else 0
  have hsum : HasSum (fun n => read (coeff n B)) (read (nativeReceivingTransfer D g L j U)) := by
    let p : ℤ × ℤ := (0, 0)
    by_cases hp : p ∈ irModes c L
    · let i := phiIdx (irEquiv c L (⟨p, hp⟩, w)) true
      let k := phiIdx (irEquiv c L (⟨p, hp⟩, w)) false
      let S : Finset (Fin (4 * irDim c L)) := {i, k}
      let a : ℂ := (L : ℂ)^2 * (if i < k then 1 else -1)
      have hRead : read = (nativeDivisor D g (j + 1))⁻¹ • (a • (basis _).coord S) := by
        simp only [read, nativeOutgoingProbe, nativeSourceProbe, show (0, 0) = p from rfl,
          show packet7InitialRadius D = c from rfl, dif_pos hp]
        rfl
      rw [hRead]
      have h := nativeTransfer_coord_hasSum_of_vacuumLog D g L j U hUV hIR hVac S (by simp [S])
      simpa only [LinearMap.smul_apply, smul_eq_mul] using
        ((h.mul_left a).mul_left (nativeDivisor D g (j + 1))⁻¹)
    · have hRead : read = 0 := by
        simp only [read, nativeOutgoingProbe, nativeSourceProbe, show (0, 0) = p from rfl,
          show packet7InitialRadius D = c from rfl, dif_neg hp, smul_zero]
      simp only [hRead, LinearMap.zero_apply]
      exact hasSum_zero
  have hbirth : read (nativeReceivingTransfer D g L j U) - carry =
      nativeBirthColumn D g w L j t := by
    by_cases ht : t = j
    · simp only [read, U, carry, nativeBirthColumn, if_pos ht]
    · rw [nativeBirthColumn_eq_read_iterate D g w L ht]
      simp [read, U, carry, ht]
  rw [← hbirth]
  refine (hsum.sub (hasSum_ite_eq 0 carry)).congr_fun fun n => ?_
  have h := coeff_nativeReceiving_markedStepLogSeries_eq_rootedCumulant D g L j U n hU
  exact congrArg (fun Z => read Z - if n = 0 then carry else 0) h.symm

end TiltedIsing.Impl.Reference.Packet7R1
