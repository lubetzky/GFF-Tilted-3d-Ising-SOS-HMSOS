-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPatchEndpoints
public import TiltedIsing.Impl.RG.FirstTreesSpatial
import Mathlib.Tactic

/-! # Actual transformed covariances with the spatial weight retained

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The contraction entry is multiplied by its actual
endpoint distance before it is bounded by the common weighted kernel.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge

/-- Occurrence labels do not change the spatial metric: it is the
Euclidean stretched distance of the two physical lattice endpoints. -/
theorem firstTreeOccurrenceEdgeCost_treeWeight (x y : FieldOccurrence) (a : ℝ) :
    Real.exp (a*occurrenceEdgeCost x y) = firstIntegrationTreeSpatialWeight a (x.2-y.2) := by
  rfl

/-- Every ordinary, restricted and exceptional transformed covariance
obeys the common bound with its actual contraction distance included. -/
theorem firstTreePatchCovariance_weighted_edge {n t : ℕ}
    (S : SelectedPatchSupport n t) (D : FirstIntegrationCutoff) (a : ℝ)
    (i : Fin n) (y : HexVertex) (blackLabel whiteLabel : Fin 4) :
    ENNReal.ofReal (‖correctGramCovariance D (firstNodePatchForm S D.weights i) y.1‖ *
      Real.exp (a*occurrenceEdgeCost (whiteLabel,y.1)
        (blackLabel,(firstTreePatchBlackPosition S i).1))) ≤
      firstTreePatchEdges D a y (firstTreePatchBlackPosition S i) := by
  apply le_trans _ (le_add_right le_rfl)
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ firstIntegrationTreeSpatialWeight a
    ((firstTreePatchBlackPosition S i).1-y.1) * firstIntegrationFastMajorant D _
  have hw : Real.exp (a*occurrenceEdgeCost (whiteLabel,y.1)
      (blackLabel,(firstTreePatchBlackPosition S i).1)) =
      firstIntegrationTreeSpatialWeight a ((firstTreePatchBlackPosition S i).1-y.1) := by
    rw [firstTreeOccurrenceEdgeCost_eq]
    have hnorm : ‖firstTreeOccurrencePosition (whiteLabel,y.1) -
        firstTreeOccurrencePosition (blackLabel,(firstTreePatchBlackPosition S i).1)‖ =
        momentumNorm ((((firstTreePatchBlackPosition S i).1.1-y.1.1 : ℤ) : ℝ),
          (((firstTreePatchBlackPosition S i).1.2-y.1.2 : ℤ) : ℝ)) := by
      rw [norm_sub_rev]
      simp [firstTreeOccurrencePosition,Complex.norm_def,Complex.normSq_apply,momentumNorm,
        Int.cast_sub,pow_two]
    rw [hnorm]
    rfl
  rw [hw,mul_comm]
  exact mul_le_mul_of_nonneg_left (firstTreePatchCovariance_majorant S D i y.1)
    (Real.exp_pos _).le

end TiltedIsing.Impl.RG
