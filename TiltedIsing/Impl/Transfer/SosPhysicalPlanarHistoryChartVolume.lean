-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryChartAtomShift

/-! # Transferring a successful finite SOS chart to the volume readout -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

local instance sosHistoryChartVolumeTileEq (n a b : ℕ+) :
    DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- One successful chart gives every queried subwindow of the selected
volume chart. The two chart centers may differ. -/
theorem sosPhysicalHistoryVolumeObservation_subwindow_of_successful_chart
    {n a b : ℕ+} {β r : ℝ} {o p : DiagonalPoint}
    (q : SosPhysicalDiagonalHistory n a b)
    (C : SosPhysicalRadiusHistoryChart (sosPhysicalImageReference q.1) β r p)
    (hB : Nonempty (SosEnlargedCoefficientScales n a b β))
    (hC : Nonempty (SosPhysicalHistoryChartSystem n a b β
      (sosPhysicalHistoryVolumeRadius n a b β o) o))
    (hr : r + periodDistance true p o ≤ (sosPhysicalHistoryVolumeRadius n a b β o : ℝ))
    {A W : Finset HexVertex} (hAW : A ⊆ W)
    (hW : ∀ x ∈ W, periodDistance true (triangleCenter x) o ≤
      (sosPhysicalHistoryVolumeRadius n a b β o : ℝ) + 1)
    (hgood : C.completeObservation (sosPhysicalImageReference_monotone q.1) hB.some W q.2 ≠
      SosPlanarHistoryObservation.failed) :
    sosRestrictPlanarHistoryObservation A
        (C.completeObservation (sosPhysicalImageReference_monotone q.1) hB.some W q.2) =
      sosPhysicalHistoryVolumeObservation β o q A := by
  let hφ := sosPhysicalImageReference_monotone q.1
  let D := hC.some q.1
  let G := sosHistory_overlapGasEquiv hB.some (sosPhysicalImageReference q.1) hφ q.2
  have htiles := sosPhysicalRadiusHistoryChart_tiles_subset_of_centerDistance hφ C D hr
  have hsub : ∀ d ∈ (SosPhysicalRadiusHistoryChart.observeFamily hφ hB.some G W).val,
      d.1 ⊆ C.tiles.image (projectPeriodicTile n a b) := by
    intro d hd
    by_contra hn
    exact hgood ((C.completeObservation_eq_none_iff hφ hB.some W q.2).mpr ⟨d, hd, hn⟩)
  have hA x (hx : x ∈ A) := hW x (hAW hx)
  unfold sosPhysicalHistoryVolumeObservation
  dsimp only
  rw [dite_eq_left hB, dite_eq_left hC, ite_eq_left hA]
  exact C.completeObservation_subwindow_of_contained hφ hB.some D htiles q.2 hAW hW hsub

end
end TiltedIsing.Impl.Transfer
end
