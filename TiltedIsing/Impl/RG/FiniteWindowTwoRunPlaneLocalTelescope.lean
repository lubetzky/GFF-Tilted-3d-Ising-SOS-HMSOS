-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunOccurrenceSums
public import TiltedIsing.Impl.Reference.PlaneWickReadout
public import TiltedIsing.Impl.Reference.LabelledHistoryDifference
import Mathlib.Tactic

/-! # The local marked-child telescope for a selected plane occurrence

For a fixed selected two-source shape and one compatible Wick history, the plane row difference
under two families of incoming coefficient measures is the sum of the rows with one marked vertex
changed. The ordered source slots and all cut-leg labels remain fixed. The density majorant is the
separate integrability input for the plane translation integral (§5.7.1 [`sec:sharp-source-flow`]; two-run
).
-/

@[expose] public section

open MeasureTheory
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

noncomputable section

/-- At one selected plane shape and compatible Wick history, changing the incoming coefficient
measure at each vertex telescopes into the finite sum of rows with one marked vertex changed. The
majorant controls the common plane-history density against the line-translation measure. -/
theorem selectedP180PlaneHistoryRow_sub_eq_vertexSum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (d : SelectedP180ScalarShape) (H : SelectedP180WickOccurrence d)
    (anchor : Fin 0 ⊕ Fin 2)
    (U V : ∀ i : Fin (d.r + 1),
      VectorMeasure ((Fin (d.fields i) ⊕ Fin (d.sources i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (hMajorant : ∃ M : (Fin H.1.val.toList.length → ℝ × ℝ) → ℝ,
      Integrable M (Measure.pi fun _ : Fin H.1.val.toList.length =>
        (volume : Measure (ℝ × ℝ))) ∧
      ∀ p : (∀ i : Fin (d.r + 1),
          (Fin (d.fields i) ⊕ Fin (d.sources i)) → ℝ × ℝ) ×
          (Fin H.1.val.toList.length → ℝ × ℝ),
        ‖selectedPlaneOccurrenceFactor d *
          planeHistoryDensityAt D g j (selectedPlaneOccurrenceFamily d) d.pick
            (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
            (fun i k => selectedPlaneDirections (d.legs i k))
            H.1.val H.2.val
            (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d) d.pick H 0
              p.1 p.2)‖ ≤ M p.2) :
    let row (W : ∀ i : Fin (d.r + 1),
        VectorMeasure ((Fin (d.fields i) ⊕ Fin (d.sources i)) → ℝ × ℝ) ℂ) :=
      nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j)
        (selectedPlaneOccurrenceFamily d) d.pick H 0
        (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
        (fun i k => selectedPlaneDirections (d.legs i k)) d.sourceSlots anchor W
        (selectedPlaneOccurrenceFactor d)
    row U - row V = ∑ i, row (fun k =>
      if k = i then U k - V k else if k < i then U k else V k) := by
  classical
  intro row
  rcases hMajorant with ⟨M, hM, hBound⟩
  let A := selectedPlaneOccurrenceFamily d
  let μ : Measure (Fin H.1.val.toList.length → ℝ × ℝ) :=
    Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))
  let density :
      PlacedBlocks d.fields d.sources ×
        (Fin H.1.val.toList.length → ℝ × ℝ) → ℂ :=
    fun p => 1 * (selectedPlaneOccurrenceFactor d *
      planeHistoryDensityAt D g j A d.pick (selectedPlaneBlackColour d)
        (selectedPlaneWhiteColour d)
        (fun i k => selectedPlaneDirections (d.legs i k)) H.1.val H.2.val
        (nativePositionHistoryPlacement A d.pick H 0 p.1 p.2))
  let keep := fun p :
      (∀ i : Fin (d.r + 1), (Fin (d.fields i) ⊕ Fin (d.sources i)) → ℝ × ℝ) ×
        (Fin H.1.val.toList.length → ℝ × ℝ) =>
    referenceUV_reanchor anchor
      (placedRetained d.pick d.sourceSlots
        (nativePositionHistoryPlacement A d.pick H 0 p.1 p.2))
  have hmeas := planeHistory_measurable D g j hz A d.pick
    (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
    (fun i k => selectedPlaneDirections (d.legs i k)) H 0 d.sourceSlots
  have hDensity : Measurable density := by
    dsimp [density, A]
    exact measurable_const.mul (measurable_const.mul hmeas.1)
  have hKeep : Measurable keep := by
    dsimp [keep, A]
    exact (referenceUV_reanchor_measurable anchor).comp hmeas.2
  let P (W : ∀ i : Fin (d.r + 1),
      VectorMeasure ((Fin (d.fields i) ⊕ Fin (d.sources i)) → ℝ × ℝ) ℂ) :=
    pinnedHistoryPushforward (referenceUV_coefficientProduct W) μ density keep
  have hrow (W : ∀ i : Fin (d.r + 1),
      VectorMeasure ((Fin (d.fields i) ⊕ Fin (d.sources i)) → ℝ × ℝ) ℂ) : row W = P W := by
    dsimp only [row, A]
    simpa [P, density, μ, keep] using
      (nativePositionPlacedHistoryRow_plane D g j (selectedPlaneOccurrenceFamily d) d.pick H 0
        (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
        (fun i k => selectedPlaneDirections (d.legs i k)) d.sourceSlots anchor W
        (selectedPlaneOccurrenceFactor d))
  simp_rw [hrow]
  exact pinnedHistoryPushforward_product_sub_eq_sum U V μ density hDensity M hM
    (by simpa [density] using hBound) keep hKeep

/-- At one selected plane occurrence shape, the fixed-history marked-child telescopes can be
summed over all compatible Wick histories. Each history has its own integrable density majorant;
the remaining sums are finite and only reorder the history and marked-vertex indices. -/
theorem selectedP180PlaneRowSum_sub_eq_vertexSum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (d : SelectedP180ScalarShape) (anchor : Fin 0 ⊕ Fin 2)
    (U V : ∀ i : Fin (d.r + 1),
      VectorMeasure ((Fin (d.fields i) ⊕ Fin (d.sources i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (hMajorant : ∀ H : SelectedP180WickOccurrence d,
      ∃ M : (Fin H.1.val.toList.length → ℝ × ℝ) → ℝ,
        Integrable M (Measure.pi fun _ : Fin H.1.val.toList.length =>
          (volume : Measure (ℝ × ℝ))) ∧
        ∀ p : (∀ i : Fin (d.r + 1),
            (Fin (d.fields i) ⊕ Fin (d.sources i)) → ℝ × ℝ) ×
            (Fin H.1.val.toList.length → ℝ × ℝ),
          ‖selectedPlaneOccurrenceFactor d *
            planeHistoryDensityAt D g j (selectedPlaneOccurrenceFamily d) d.pick
              (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
              (fun i k => selectedPlaneDirections (d.legs i k))
              H.1.val H.2.val
              (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d) d.pick H 0
                p.1 p.2)‖ ≤ M p.2) :
    planeHistoryRowSum D g j (selectedPlaneOccurrenceFamily d) d.pick 0
      (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
      (fun i k => selectedPlaneDirections (d.legs i k)) d.sourceSlots anchor U
      (selectedPlaneOccurrenceFactor d) -
    planeHistoryRowSum D g j (selectedPlaneOccurrenceFamily d) d.pick 0
      (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
      (fun i k => selectedPlaneDirections (d.legs i k)) d.sourceSlots anchor V
      (selectedPlaneOccurrenceFactor d) =
    ∑ i : Fin (d.r + 1),
      planeHistoryRowSum D g j (selectedPlaneOccurrenceFamily d) d.pick 0
        (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
        (fun k l => selectedPlaneDirections (d.legs k l)) d.sourceSlots anchor
        (fun k => if k = i then U k - V k else if k < i then U k else V k)
        (selectedPlaneOccurrenceFactor d) := by
  classical
  let row (H : SelectedP180WickOccurrence d)
      (W : ∀ i : Fin (d.r + 1),
        VectorMeasure ((Fin (d.fields i) ⊕ Fin (d.sources i)) → ℝ × ℝ) ℂ) :=
    nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j)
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
      exact selectedP180PlaneHistoryRow_sub_eq_vertexSum D g j hz d H anchor U V
        (hMajorant H)
    _ = ∑ i : Fin (d.r + 1), ∑ H : SelectedP180WickOccurrence d,
        row H (fun k => if k = i then U k - V k else if k < i then U k else V k) :=
      Finset.sum_comm
    _ = _ := rfl

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
