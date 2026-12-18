-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSourceRootedGlobal
public import TiltedIsing.Impl.RG.MultiscaleRecursion
import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletTreeLength

/-! # The marked tree length pays the centered localization displacement -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The mode-coordinate convention for the black input incidence agrees
with the coordinate used by the centered raw source kernel. -/
theorem torusFirstTrees_bulkOccurrence_coordinate_eq_planar (x : HexVertex) :
    (torusFirstTreesBulkOccurrence x).2 = (firstTreePlanarOccurrence x).2 := rfl

/-- The squared full tree length bounds the displacement of each output
from the black input incidence. This is the actual center used in the
one-source localization remainder (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem torusFirstTrees_sourceRootedDisplacement_le
    (E : TorusFirstTreesPlanarSourceEdge) {S : Finset FieldOccurrence}
    {x : FieldOccurrence} (hx : x ∈ S) :
    ‖rgIntegerDisplacement (x.2 - (firstTreePlanarOccurrence E.val.1).2)‖ ≤
      (anchoredTreeLength (torusFirstTreesSourceOccurrenceSupport E ∪ S)) ^ 2 := by
  let z := torusFirstTreesBulkOccurrence E.val.1
  let W := torusFirstTreesSourceOccurrenceSupport E ∪ S
  have hz : z ∈ W := Finset.mem_union_left _ (by simp [z, torusFirstTreesSourceOccurrenceSupport])
  have hlen := sqrt_sourceOccurrenceSeparation_le_anchoredTreeLength
    (Finset.mem_union_right _ hx : x ∈ W) hz
  let X : ℝ := ((x.2.1 - z.2.1 : ℤ) : ℝ)
  let Y : ℝ := ((x.2.2 - z.2.2 : ℤ) : ℝ)
  let D := Real.sqrt (X^2 + Y^2)
  change Real.sqrt D ≤ anchoredTreeLength W at hlen
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hd : D ≤ anchoredTreeLength W ^ 2 :=
    (Real.sqrt_le_left ((Real.sqrt_nonneg D).trans hlen)).mp hlen
  rw [← torusFirstTrees_bulkOccurrence_coordinate_eq_planar]
  change ‖(X, Y)‖ ≤ anchoredTreeLength W ^ 2
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (max_le ?_ ?_).trans hd
  · exact (Real.le_sqrt (abs_nonneg X) (by positivity)).mpr (by nlinarith [sq_abs X, sq_nonneg Y])
  · exact (Real.le_sqrt (abs_nonneg Y) (by positivity)).mpr (by nlinarith [sq_abs Y, sq_nonneg X])

/-- The bilinear localization weight is bounded by two copies of the
same source-rooted first distance moment. Flavor and field order do
not change this estimate (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem torusFirstTrees_sourceRootedBilinearMoment_le
    (E : TorusFirstTreesPlanarSourceEdge) {S : Finset FieldOccurrence}
    (v : Fin 2 → FieldOccurrence) (hv : ∀ i, v i ∈ S) :
    (∑ i, ‖rgIntegerDisplacement ((v i).2 - (firstTreePlanarOccurrence E.val.1).2)‖) ≤
      2 * (anchoredTreeLength (torusFirstTreesSourceOccurrenceSupport E ∪ S)) ^ 2 := by
  rw [Fin.sum_univ_two, two_mul]
  exact add_le_add (torusFirstTrees_sourceRootedDisplacement_le E (hv 0))
    (torusFirstTrees_sourceRootedDisplacement_le E (hv 1))

end TiltedIsing.Impl.RG
