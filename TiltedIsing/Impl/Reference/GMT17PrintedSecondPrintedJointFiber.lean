-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPrintedUnaryChildSources
import Mathlib.Tactic

/-! # Joint branching fibres with the actual prepared child polynomials -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- With the child degrees and internal placements fixed, the complete
source fibre sums over all joint relative translations to the parent's
signed multilinear test on the actual printed preparations. -/
theorem secondPrintedBranchDegreeFiber_hasSum_prepared (a w z : ℝ) {n d : ℕ}
    (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (hz : ‖(z : ℂ)‖ < 1)
    (degree : Fin (n + 2) → ℕ) (child : Fin (n + 2) → SecondPrintedChildDatum)
    (q : Probe 2 (2 * (d + 1))) :
    HasSum (fun x : Fin (n + 1) → Position =>
      ∑' t : ((Fin (2 * (d + 1)) ↪ PlaneSlot degree) ×
          (∀ i, SecondPrintedChildSource (degree i) (child i))),
        let A := secondCompleteRelativeOfPrinted t.1 x (fun i => (t.2 i).val)
        torusPairing q (secondCompletePrintedSymbol a w z A q.color))
      (((n + 2).factorial : ℂ)⁻¹ * secondParentJointChildTest z q
        (fun i => secondPrintedChildPointCoefficients a w z (degree i) (child i).1 (child i).2)) := by
  have h := secondPrintedBranchDegreeFiber_hasSum a w z hD hZ degree child q
  have hInd := secondPrintedParent_jointChildTest_eq_resolved a w z hD hZ hz degree q
    (fun i => (child i).1) (fun i => (child i).2)
  have hSource := funext (fun i => secondResolvedChildPointCoefficients_eq_source a w z (degree i) (child i))
  rw [hSource] at hInd
  rw [hInd]
  exact h

end TiltedIsing.Impl.Reference.GMT17Printed
