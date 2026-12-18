-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryRadiusConsistency
public import TiltedIsing.Impl.Transfer.SosPhysicalCompleteHistoryFiberLaw
import Mathlib.Data.Nat.Find

/-! # One family of finite-volume SOS observations

Choose a common centered cutoff for all references of a volume. Its
radius eventually exceeds every fixed radius on admissible windings.
All coordinates of the observation use this same chart system.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

local instance sosHistoryGrowingChartsInstance1 (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- A choice of embedded charts at one cutoff for all physical references
in the volume. -/
abbrev SosPhysicalHistoryChartSystem (n a b : ℕ+) (β ρ : ℝ) (o : DiagonalPoint) :=
  ∀ M : RootingVolumeTorusTiling n a b,
    SosPhysicalRadiusHistoryChart (sosPhysicalImageReference M) β ρ o

/-- Largest cutoff up to the volume size for which all references have
an embedded chart. Cutoff zero is the default if no chart exists. -/
def sosPhysicalHistoryVolumeRadius (n a b : ℕ+) (β : ℝ) (o : DiagonalPoint) : ℕ :=
  Nat.findGreatest (fun r : ℕ => Nonempty (SosPhysicalHistoryChartSystem n a b β r o)) n

/-- Every fixed cutoff is eventually exceeded and the selected cutoff
has a chart system. -/
theorem sosPhysicalHistoryVolumeRadius_eventually
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ) (r : ℕ)
    (o : DiagonalPoint) :
    ∃ N : ℕ, ∀ n a b : ℕ+, N ≤ (n : ℕ) →
      ((a : ℝ) / (n : ℝ), (b : ℝ) / (n : ℝ)) ∈ K →
      r ≤ sosPhysicalHistoryVolumeRadius n a b β o ∧
      Nonempty (SosPhysicalHistoryChartSystem n a b β
        (sosPhysicalHistoryVolumeRadius n a b β o) o) := by
  obtain ⟨N, hN⟩ := sosPhysicalRadiusHistoryChart_eventually K hK β r (Nat.cast_nonneg r)
  refine ⟨max N r, fun n a b hn hslopes => ?_⟩
  have hcharts : Nonempty (SosPhysicalHistoryChartSystem n a b β r o) :=
    ⟨fun M => Classical.choice (hN n a b ((le_max_left _ _).trans hn) hslopes
      (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M) o)⟩
  unfold sosPhysicalHistoryVolumeRadius
  exact ⟨Nat.le_findGreatest ((le_max_right _ _).trans hn) hcharts,
    Nat.findGreatest_spec (P := fun k : ℕ => Nonempty (SosPhysicalHistoryChartSystem n a b β k o)) ((le_max_right _ _).trans hn) hcharts⟩

/-- The actual complete-history decoration on every triangle window
using the same selected cutoff, with the failure tag on unavailable
volumes or windows. -/
def sosPhysicalHistoryVolumeObservation {n a b : ℕ+} (β : ℝ) (o : DiagonalPoint)
    (p : SosPhysicalDiagonalHistory n a b) (A : Finset HexVertex) : SosPlanarHistoryObservation :=
  let R := sosPhysicalHistoryVolumeRadius n a b β o
  if hB : Nonempty (SosEnlargedCoefficientScales n a b β) then
    if hC : Nonempty (SosPhysicalHistoryChartSystem n a b β R o) then
      if ∀ x ∈ A, periodDistance true (triangleCenter x) o ≤ (R : ℝ) + 1 then
        (hC.some p.1).completeObservation (sosPhysicalImageReference_monotone p.1) hB.some A p.2
      else SosPlanarHistoryObservation.failed
    else SosPlanarHistoryObservation.failed
  else SosPlanarHistoryObservation.failed

/-- At an available fixed cutoff the actual volume observation agrees
with any smaller chart readout whose complete queried list fits. -/
theorem sosPhysicalHistoryVolumeObservation_subwindow_of_contained
    {n a b : ℕ+} {β ρ : ℝ} {o : DiagonalPoint}
    (p : SosPhysicalDiagonalHistory n a b)
    (C : SosPhysicalRadiusHistoryChart (sosPhysicalImageReference p.1) β ρ o)
    (hB : Nonempty (SosEnlargedCoefficientScales n a b β))
    (hC : Nonempty (SosPhysicalHistoryChartSystem n a b β
      (sosPhysicalHistoryVolumeRadius n a b β o) o))
    (hρ : ρ ≤ (sosPhysicalHistoryVolumeRadius n a b β o : ℝ))
    {A W : Finset HexVertex} (hAW : A ⊆ W)
    (hW : ∀ x ∈ W, periodDistance true (triangleCenter x) o ≤
      (sosPhysicalHistoryVolumeRadius n a b β o : ℝ) + 1)
    (hF : ∀ d ∈ (SosPhysicalRadiusHistoryChart.observeFamily
      (sosPhysicalImageReference_monotone p.1) hB.some
      (sosHistory_overlapGasEquiv hB.some (sosPhysicalImageReference p.1)
        (sosPhysicalImageReference_monotone p.1) p.2) W).val,
      d.1 ⊆ C.tiles.image (projectPeriodicTile n a b)) :
    sosRestrictPlanarHistoryObservation A
      (C.completeObservation (sosPhysicalImageReference_monotone p.1) hB.some W p.2) =
      sosPhysicalHistoryVolumeObservation β o p A := by
  have hA : ∀ x ∈ A, periodDistance true (triangleCenter x) o ≤
      (sosPhysicalHistoryVolumeRadius n a b β o : ℝ) + 1 := fun x hx => hW x (hAW hx)
  unfold sosPhysicalHistoryVolumeObservation
  dsimp only
  rw [dite_eq_left hB, dite_eq_left hC, ite_eq_left hA]
  have ht := sosPhysicalRadiusHistoryChart_tiles_subset (sosPhysicalImageReference_monotone p.1)
    C (hC.some p.1) hρ
  exact C.completeObservation_subwindow_of_contained
    (sosPhysicalImageReference_monotone p.1) hB.some (hC.some p.1) ht p.2 hAW hW hF

end
end TiltedIsing.Impl.Transfer
end
