-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunSelectedPlaneRows
public import TiltedIsing.Impl.Reference.PositionShellPlacement
import Mathlib.Tactic

/-! # Selected finite-torus occurrence rows

For each labelled occurrence shape, the lattice row sums the actual compatible Wick histories
using the torus shell geometry. The shape keeps the ordered source-slot equivalence, both cut-leg
lists and both edge colours; its source ordinal survives the output placement. The matching plane
construction and its readout are in `FiniteWindowTwoRunSelectedPlaneRows` (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]; two-run ).
-/

@[expose] public section

open MeasureTheory Classical
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

noncomputable section

/-- The finite-torus measure row for one selected occurrence shape. The two cut legs are ordered
by `pick`; source labels are placed by `sourceSlots` and are not collapsed to their endpoint.
-/
def selectedLatticeOccurrenceRow (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (Ltor : ℝ) [Fact (0 < packet7InitialRadius D / 2 * Ltor)]
    (d : SelectedPlaneShape (m := 2) (fun k : Fin 0 => k.elim0))
    (U : SelectedPlaneWords) (col : Fin 2 → Fin 3) (anchor : Fin 0 ⊕ Fin 2) :
    VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ :=
  ∑ H : JetKernelOneStepWickHistories
      (selectedPlaneOccurrenceFamily d).blackVertex
      (selectedPlaneOccurrenceFamily d).whiteVertex,
    nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j Ltor)
      (selectedPlaneOccurrenceFamily d) d.pick H 0
      (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
      (fun i k => selectedPlaneDirections (d.legs i k)) d.sourceSlots anchor
      (fun i => selectedPlaneVertexInput d U col i) (selectedPlaneOccurrenceFactor d)

/-- The labelled lattice row is literally the finite sum over its compatible Wick history
occurrences. No signs, colours, source ordinals or cut legs are quotiented in this summation.
-/
theorem selectedLatticeOccurrenceHistory_eq_row (D : AdaptedInfraredCutoffData) (g : ℂ)
    (j : ℕ) (Ltor : ℝ) [Fact (0 < packet7InitialRadius D / 2 * Ltor)]
    (d : SelectedPlaneShape (m := 2) (fun k : Fin 0 => k.elim0))
    (U : SelectedPlaneWords) (col : Fin 2 → Fin 3) (anchor : Fin 0 ⊕ Fin 2) :
    (∑ H : JetKernelOneStepWickHistories
          (selectedPlaneOccurrenceFamily d).blackVertex
          (selectedPlaneOccurrenceFamily d).whiteVertex,
        nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j Ltor)
          (selectedPlaneOccurrenceFamily d) d.pick H 0
          (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
          (fun i k => selectedPlaneDirections (d.legs i k)) d.sourceSlots anchor
          (fun i => selectedPlaneVertexInput d U col i) (selectedPlaneOccurrenceFactor d)) =
      selectedLatticeOccurrenceRow D g j Ltor d U col anchor := rfl

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
