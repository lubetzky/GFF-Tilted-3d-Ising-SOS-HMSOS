-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVGridUniform
import Mathlib.Tactic

/-! # Restart degree reserve for a changed receiving slot -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Transfer Weak51

/-- The restart cap pays twice the per-flavour receiving price in the
degree estimate. The receiver itself retains the original bound. -/
theorem physicalT3_terminalUVSmooth_gridRow_doublePriceRestart_of_supportBound
    {W : CoefficientRgCompactLiquidWeightSet} {support extBound ρ p : ℝ}
    (hSupport : 0 < support) (hExt : 0 < extBound) (hρ : 0 < ρ) (hp : 0 < p) :
    ∃ cap L a : ℝ, 0 < cap ∧ 0 < L ∧ 0 < a ∧
      ∀ {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b),
        s.val ≤ cap → P.C.externalMass ≤ extBound →
        32 * (2 * L) * P.C.externalMass * ρ * Real.sqrt s.val * (4 * Real.exp 4) ≤ p ∧
        ∀ (i : W.weights) (z : DressedSourceParameter s.val b) flavor (T : RGTorusShape) y a',
          0 ≤ a' → a' ≤ a * Real.sqrt s.val →
          firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) a'
            (torusFirstStepMovingPeriodicRow T y (fun k =>
              let q := physicalTorusChartDifference k ((P.O i z).shell.p flavor)
              (adaptedInfraredCutoff (P.O i z) 0 q : ℂ) /
                (1 + physicalT3NativeUVJetCorrection (P.O i z)
                  (sourceFastSetup (P.fast i) z) flavor q))) ≤ L := by
  obtain ⟨cap, L, a, hcap, hL, ha, hRow⟩ :=
    physicalT3_terminalUVSmooth_gridRow_restart_of_supportBound
      (W := W) hSupport hExt (show 0 < 2 * ρ by positivity) hp
  refine ⟨cap, L, a, hcap, hL, ha, ?_⟩
  intro s b P hs hExtMass
  obtain ⟨hDegree, hGrid⟩ := hRow P hs hExtMass
  refine ⟨?_, hGrid⟩
  calc
    _ = 32 * L * P.C.externalMass * (2 * ρ) * Real.sqrt s.val * (4 * Real.exp 4) := by ring
    _ ≤ p := hDegree

end TiltedIsing.Impl.RG.Packet3
