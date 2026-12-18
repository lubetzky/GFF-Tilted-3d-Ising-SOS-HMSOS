-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunOccurrenceSums
public import TiltedIsing.Impl.Reference.PositionTorusHistoryTelescope

/-! # The local marked-child telescope for a selected two-source lattice occurrence

For fixed selected shape, colour summand, and compatible Wick history, changing the incoming
coefficient measure at each vertex telescopes into the sum of the vertex-marked rows. The selected
source-slot equivalence, cut legs, and history sign are retained unchanged (§5.7.1 [`sec:sharp-source-flow`];
 two-run ). This local identity is the per-occurrence step; summability over the actual
selected run remains a separate obligation.
-/

@[expose] public section

open MeasureTheory
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

noncomputable section

/-- At a fixed selected lattice shape and Wick history, the row difference from two families
of vertex coefficient measures is the finite sum of rows with one marked vertex changed. This is
the local signed-child telescope used before aggregating occurrences over the selected run. -/
theorem selectedP180LatticeHistoryRowT_sub_eq_vertexSum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {Ltor : ℝ} (hLtor : 0 < Ltor)
    [Fact (0 < packet7InitialRadius D / 2 * Ltor)]
    (d : SelectedP180ScalarShape) (H : SelectedP180WickOccurrence d)
    (anchor : Fin 0 ⊕ Fin 2)
    (U V : ∀ i : Fin (d.r + 1),
      VectorMeasure ((Fin (d.fields i) ⊕ Fin (d.sources i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation] :
    let A := selectedPlaneOccurrenceFamily d
    let row (W : ∀ i : Fin (d.r + 1),
        VectorMeasure ((Fin (d.fields i) ⊕ Fin (d.sources i)) → ℝ × ℝ) ℂ) :=
      nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j Ltor)
        A d.pick H 0 (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
        (fun i k => selectedPlaneDirections (d.legs i k)) d.sourceSlots anchor W
        (selectedPlaneOccurrenceFactor d)
    row U - row V = ∑ i, row (fun k =>
      if k = i then U k - V k else if k < i then U k else V k) := by
  classical
  dsimp only
  exact nativePositionPlacedHistoryRowT_sub_eq_sum D g j hLtor
    (selectedPlaneOccurrenceFamily d) d.pick H 0
    (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
    (fun i k => selectedPlaneDirections (d.legs i k)) d.sourceSlots anchor U V
    (selectedPlaneOccurrenceFactor d)

/-- At one selected lattice occurrence shape, sum the fixed-history signed-child telescopes over
all compatible Wick histories. This only interchanges two finite sums; the countable sum over
selected tree shapes remains the separate occurrence obligation. -/
theorem selectedP180LatticeRowSumT_sub_eq_vertexSum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {Ltor : ℝ} (hLtor : 0 < Ltor)
    [Fact (0 < packet7InitialRadius D / 2 * Ltor)]
    (d : SelectedP180ScalarShape) (anchor : Fin 0 ⊕ Fin 2)
    (U V : ∀ i : Fin (d.r + 1),
      VectorMeasure ((Fin (d.fields i) ⊕ Fin (d.sources i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation] :
    (∑ H : SelectedP180WickOccurrence d,
      nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j Ltor)
        (selectedPlaneOccurrenceFamily d) d.pick H 0
        (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
        (fun i k => selectedPlaneDirections (d.legs i k)) d.sourceSlots anchor U
        (selectedPlaneOccurrenceFactor d)) -
    (∑ H : SelectedP180WickOccurrence d,
      nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j Ltor)
        (selectedPlaneOccurrenceFamily d) d.pick H 0
        (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
        (fun i k => selectedPlaneDirections (d.legs i k)) d.sourceSlots anchor V
        (selectedPlaneOccurrenceFactor d)) =
    ∑ i : Fin (d.r + 1), ∑ H : SelectedP180WickOccurrence d,
      nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j Ltor)
        (selectedPlaneOccurrenceFamily d) d.pick H 0
        (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
        (fun k l => selectedPlaneDirections (d.legs k l)) d.sourceSlots anchor
        (fun k => if k = i then U k - V k else if k < i then U k else V k)
        (selectedPlaneOccurrenceFactor d) := by
  classical
  let row (H : SelectedP180WickOccurrence d)
      (W : ∀ i : Fin (d.r + 1),
        VectorMeasure ((Fin (d.fields i) ⊕ Fin (d.sources i)) → ℝ × ℝ) ℂ) :=
    nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j Ltor)
      (selectedPlaneOccurrenceFamily d) d.pick H 0
      (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
      (fun i k => selectedPlaneDirections (d.legs i k)) d.sourceSlots anchor W
      (selectedPlaneOccurrenceFactor d)
  change (∑ H : SelectedP180WickOccurrence d, row H U) -
      (∑ H : SelectedP180WickOccurrence d, row H V) =
    ∑ i : Fin (d.r + 1), ∑ H : SelectedP180WickOccurrence d,
      row H (fun k => if k = i then U k - V k else if k < i then U k else V k)
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ H : SelectedP180WickOccurrence d, ∑ i : Fin (d.r + 1),
        row H (fun k => if k = i then U k - V k else if k < i then U k else V k) := by
      apply Finset.sum_congr rfl
      intro H _
      simpa [row] using
        (selectedP180LatticeHistoryRowT_sub_eq_vertexSum D g j hLtor d H anchor U V)
    _ = ∑ i : Fin (d.r + 1), ∑ H : SelectedP180WickOccurrence d,
        row H (fun k => if k = i then U k - V k else if k < i then U k else V k) :=
      Finset.sum_comm
    _ = _ := rfl

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
