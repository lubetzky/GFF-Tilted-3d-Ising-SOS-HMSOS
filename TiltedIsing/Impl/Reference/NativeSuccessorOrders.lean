-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinarySuccessor
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedResummation
import all TiltedIsing.Impl.Reference.ReceivingScalar
public import TiltedIsing.Impl.Reference.ReceivingSeries
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import Mathlib.Tactic

/-! # All-order signed coefficients of the selected native successor -/

public section

open Filter PowerSeries

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

attribute [local instance] receivingNormedRing

/-- On the actual one-source run, the order-zero carry and self-contractions
precede the positive ordinary orders. The same scalar connected logarithm
that gives the ordinary vacuum also guarantees convergence of the marked
series, with no separate marked summability hypothesis. -/
theorem nativeSourceSuccessor_coord_hasSum_of_vacuumLog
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
    let B := markedStepLogSeries (partialWick C) X J
    Summable (fun n => ‖scalarPart (stepLogCoefficient C X n)‖) →
    ∀ u : Finset (Fin (4 * irDim c L)), u.Nonempty →
      HasSum (fun n => (basis _).coord u (coeff n B)) ((basis _).coord u (S (j + 1) L)) := by
  intro c P V X C S J B hVac u hu
  have hW := (nativeOrdinarySuccessor_coord_hasSum_of_vacuumLog D g L j hUV hIR hVac).1
  have hX : scalarPart X = 0 :=
    scalarPart_nativeReceivingExponent_eq_zero_of_vacua D g L j hUV hIR
  have hB : Summable (fun n => ‖coeff n B‖) :=
    summable_norm_markedStepLogSeries_of_vacuumLog (partialWick C) (partialWick_one C) hX J
      (by simpa only [vacuumLogCoefficient_eq_cumulant, stepLogCoefficient_eq_cumulant,
        scalarPart_phiEmbed, map_smul, smul_eq_mul] using hVac)
  have hs := markedStepLog_hasSum_of_summable (partialWick C) (partialWick_one C)
    hX J hW hB u
  have hsucc : S (j + 1) L =
      gmt20NativeLogInsertion (partialWick C (expTrunc X))
        (partialWick C (expTrunc X * J)) := by
    simp only [S, gmt20NativeSourcePotential, C, X, J, V, P, c,
      nativeReceivingCovariance, nativeDivisor, nativeStepRatio]
  rw [hsucc]
  refine hs.congr_fun fun n => ?_
  change (basis (irDim c L)).coord u (coeff n B) =
    (basis (irDim c L)).coord u (coeff n B -
      algebraMap ℂ (Alg (irDim c L)) (scalarPart (coeff n B)))
  rw [map_sub, coord_algebraMap_of_nonempty hu, sub_zero]

end TiltedIsing.Impl.Reference.Packet7R1
