-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeRows
public import TiltedIsing.Impl.Reference.NativeSuccessorOrders
public import TiltedIsing.Impl.Reference.ReceivingLabelledSeries
import TiltedIsing.Impl.Reference.ReceivingParity

/-! # Rooted connected orders for the finite native source probe -/

public section

open Filter PowerSeries

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The calibrated diagonal probe sums the actual native rooted cumulants.
The source occupies slot zero at each order, and its input is in the
incoming field units. The scalar log bound supplies convergence of the
tested orders. -/
theorem routeB_nativeDiagonalProbe_hasSum_rootedOrders_of_vacuumLog
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ) (a : ℂ)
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
    let read := nativeSourceProbe c L (0, 0) w w
    Summable (fun n => ‖scalarPart (stepLogCoefficient C X n)‖) →
    HasSum (fun n : ℕ => a * read
      (phiEmbed ((n.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (Fin.cons (splitAlg J) (fun _ : Fin n => splitAlg X))))) (a * read (S (j+1) L)) := by
  intro c P V X C S J read hVac
  let B := markedStepLogSeries (partialWick C) X J
  have hs : HasSum (fun n => read (coeff n B)) (read (S (j+1) L)) := by
    apply routeB_nativeDiagonalProbe_hasSum_of_neutralRows c L (c/2*L) (0, 0) w
    intro u hu _
    exact nativeSourceSuccessor_coord_hasSum_of_vacuumLog D g w L j hUV hIR hVac u hu
  refine (hs.mul_left a).congr_fun fun n => ?_
  have hCoeff := coeff_nativeReceiving_markedStepLogSeries_eq_rootedCumulant D g L j (S j L) n
    (parityMap_gmt20NativeSourcePotential P packet7C3UVProfile c packet7Gaussian g w w j L)
  exact congrArg (fun Y => a * read Y) hCoeff.symm

end TiltedIsing.Impl.Reference.Packet7R1
