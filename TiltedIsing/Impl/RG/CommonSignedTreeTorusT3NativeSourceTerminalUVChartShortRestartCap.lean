-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVGridDoublePrice
import Mathlib.Tactic

/-! # Spend the shell-zero slot reserve at the selected restart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Transfer Weak51

/-- On the selected member, reserve half the projected patch slot
allowance for the doubled receiving price and half for the emitter
diameter. The grid row keeps its original per-flavour bound. -/
theorem physicalT3_uvShortSmooth_restartCaps_of_supportBound
    {W : CoefficientRgCompactLiquidWeightSet} {support extBound ρ p : ℝ}
    (hSupport : 0 < support) (hExt : 0 < extBound) (hρ : 0 < ρ) (hp : 0 < p) :
    ∃ cap L a : ℝ, 0 < cap ∧ 0 < L ∧ 0 < a ∧
      ∀ {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b),
        s.val ≤ cap → P.C.externalMass ≤ extBound →
        (∀ κ : ℝ, κ * Real.sqrt s.val ≤ p/128 →
          (4 * L * P.C.externalMass * ρ * Real.sqrt s.val) * (4 * Real.exp 4) +
            2 * κ * Real.sqrt s.val ≤ p/32) ∧
        ∀ (i : W.weights) (z : DressedSourceParameter s.val b) flavor (T : RGTorusShape) y a',
          0 ≤ a' → a' ≤ a * Real.sqrt s.val →
          firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) a'
            (torusFirstStepMovingPeriodicRow T y (fun k =>
              let q := physicalTorusChartDifference k ((P.O i z).shell.p flavor)
              (adaptedInfraredCutoff (P.O i z) 0 q : ℂ) /
                (1 + physicalT3NativeUVJetCorrection (P.O i z)
                  (sourceFastSetup (P.fast i) z) flavor q))) ≤ L := by
  obtain ⟨cap, L, a, hcap, hL, ha, hBounds⟩ :=
    physicalT3_terminalUVSmooth_gridRow_doublePriceRestart_of_supportBound (W := W)
      hSupport hExt hρ (show 0 < p/4 by positivity)
  refine ⟨cap,L,a,hcap,hL,ha,?_⟩
  intro s b P hCap hMass
  obtain ⟨hDegree,hGrid⟩ := hBounds P hCap hMass
  refine ⟨fun κ hκ => ?_,hGrid⟩
  linarith only [hDegree, hκ]

end TiltedIsing.Impl.RG.Packet3
