-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoVertexExteriorRows
import Mathlib.Tactic

/-! # The finite-window reference row

The same-history mixed jet identifies each ordered row with its complete exterior-coordinate
expansion before spatial closure (§5.7.1 [`sec:sharp-source-flow`]).
-/

@[expose] public section

open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- One ordered entry of the actual reference shell is the exterior row from the expansion.
The equality retains repeated entries, the one-block term, and every exterior-coordinate pair. -/
theorem entry_eq_exterior_of_jets (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (r : Fin 2 → PilotEntry w) (j : ℕ) (hj : j ≤ jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hjet : Packet9SameHistoryTwoVertexJetFormula_of_scalarRegularity w g J r j hj) :
    gmt20MixedDerivative (entryShell w g J r j) =
      packet9TwoVertexExteriorRowContribution w g J r j := by
  have hrow := hjet hreg
  rcases hrow with ⟨_, hidentity⟩
  calc
    gmt20MixedDerivative (entryShell w g J r j) =
        packet9TwoVertexIntegratedRowContribution w g J r j := hidentity
    _ = packet9TwoVertexExteriorRowContribution w g J r j :=
      packet9TwoVertexIntegratedRowContribution_eq_exteriorRows w g J r j hj hreg

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow
