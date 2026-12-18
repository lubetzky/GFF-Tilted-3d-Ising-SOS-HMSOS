-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthContactSymbol
public import TiltedIsing.Impl.Reference.PlaneBirthTrack
import all TiltedIsing.Impl.Reference.W4PositiveNativeProbeUnits
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter TiltedIsing.Impl.RG
open scoped Topology

/-- The native volume limit reads the signed untrimmed birth symbol
in outgoing field units, with the direct carry subtracted at birth. -/
theorem shortLag_birth_tendsto_of_untrimmedSymbol
    (D : AdaptedInfraredCutoffData) (g : ℂ) (i : Fin 2) (k n : ℕ)
    (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (K : JetKernel D.shell.p) (hdiv : nativeDivisor D g (k+n+1) ≠ 0) :
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let L := (nativePositionPlaneBirthLabels (decide (w = 1)) k n).2
    let U := nativePositionPlaneBirthTrack D g w k seed n
    let deg := nativePositionMarkedUntrimmedDegree L
    let M := nativePositionMarkedUntrimmedRows L D g (k+n) U
    let carry := if n = 0 then nativeCarry D k g else 0
    PlaneLeafSymbolInv D deg (nativePositionMarkedUntrimmedColors L)
      (nativePositionMarkedUntrimmedDirections L) (markedPush deg M) (k+n)
      (fun m => (packet7C3SeedPhysicalFactor D m : ℂ)) K →
    Tendsto (fun L : ℝ => nativeBirthColumn D g w L (k+n) k) atTop
      (𝓝 (nativePositionPlaneMarkedTaylorContact L D g (k+n) U
          (nativePositionLocalPairColors (decide (w = 1))) /
        nativeSourceUnitAtomAmplitude D g (k+n+1) - carry)) →
    Tendsto (fun L : ℝ => nativeBirthColumn D g w L (k+n) k) atTop
      (𝓝 (-(K.symbol 1 (jetQuadraticLabels i) 0) / nativeDivisor D g (k+n+1) - carry)) := by
  intro w L U deg M carry hInv hLimit
  have hSymbol := shortLag_untrimmedSymbol_diagonal_eq_markedTaylorContact L D g (k+n) U K i hInv
  let c := nativePositionPlaneMarkedTaylorContact L D g (k+n) U
    (nativePositionLocalPairColors (decide (w = 1)))
  have hUnits := nativeSourceUnitAtomAmplitude_mul_seedPhysicalFactor D g (k+n+1)
  have hAtom : nativeSourceUnitAtomAmplitude D g (k+n+1) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hUnits
    exact hdiv hUnits.symm
  have hScale : (packet7C3SeedPhysicalFactor D 2 : ℂ) / nativeDivisor D g (k+n+1) =
      (nativeSourceUnitAtomAmplitude D g (k+n+1))⁻¹ := by
    apply (div_eq_iff hdiv).mpr
    rw [← hUnits, ← mul_assoc, inv_mul_cancel₀ hAtom, one_mul]
  have hRead : -(K.symbol 1 (jetQuadraticLabels i) 0) / nativeDivisor D g (k+n+1) =
      c / nativeSourceUnitAtomAmplitude D g (k+n+1) := by
    change K.symbol 1 (jetQuadraticLabels i) 0 =
      -(packet7C3SeedPhysicalFactor D 2 : ℂ) * c at hSymbol
    rw [hSymbol, neg_mul, neg_neg]
    calc
      _ = ((packet7C3SeedPhysicalFactor D 2 : ℂ) / nativeDivisor D g (k+n+1)) * c := by ring
      _ = _ := by rw [hScale, div_eq_mul_inv, mul_comm]
  rwa [hRead]

end TiltedIsing.Impl.Reference.Packet7R1
