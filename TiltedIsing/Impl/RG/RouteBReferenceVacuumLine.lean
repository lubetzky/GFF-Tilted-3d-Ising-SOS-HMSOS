-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
public import TiltedIsing.Impl.Reference.PlaneLatticeDictionary
import all TiltedIsing.Impl.Reference.C3QuarticSampledShell

/-! # Line spectra on the native vacuum comparison chart -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- On the native chart the plane shell line and the sampled shell
multiplier use the same oriented flavour and the same absorbed ratio. -/
theorem vacuumPlaneLine_eq_sampled (A : AdaptedInfraredCutoffData)
    (z : ℕ → ℂ) (j : ℕ) (w : Fin 2) (p : ℝ × ℝ) :
    let D := physicalNativeShellChart A
    let P := packet7C3Parameters D
    let χ := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D w) = 1)
    P.shellMultiplier (packet7InitialRadius D) j (z j) (if χ then 1 else -1) (P.chartInv p) =
      criticalComplexShells D z true j w p := by
  intro D P χ
  have hχ (p : ℝ × ℝ) : D.shell.chi p = GMT17Native.chartProfile (momentumNorm p) := by
    change GMT17NativeShell.unitProfile p = _
    exact (GMT17Native.chartProfile_eq_theta (momentumNorm_nonneg p)).symm
  have hCut (i : ℕ) : P.irCutoff (packet7InitialRadius D) i (P.chartInv p) =
      adaptedInfraredCutoff D i p :=
    nativeCutoff_eq_sampled D hχ i p
  rw [show (if χ then (1 : ℤˣ) else -1) =
      packet7C3Chirality (referenceLatticeOrientedFlavor D w) from chirality_of_orientedFlavor D w]
  rw [GMT20Parameters.shellMultiplier, GMT20Parameters.chart_chartInv,
    nativeDispersion_eq_sampled, GMT20Parameters.absorbedShell, GMT20Parameters.irShell,
    hCut, hCut]
  simp only [criticalComplexShells, jetWickAdaptedRunningMultiplier, ite_true,
    adaptedInfraredShellCutoff, div_eq_mul_inv, mul_inv_rev, Complex.ofReal_sub]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
