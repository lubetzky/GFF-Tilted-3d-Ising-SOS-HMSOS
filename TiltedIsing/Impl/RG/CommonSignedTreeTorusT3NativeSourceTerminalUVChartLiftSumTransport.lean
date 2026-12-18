-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Move a lift series supported in positive degree to its original
planar indexing, preserving absolute summability and the signed sum. -/
theorem uvLiftSum_transport_of_support
    {J K C : Type*} [NormedAddCommGroup C] (positive : J → Prop)
    (F : Subtype positive ≃ K) (liftRow : J → C) (planeRow : K → C)
    (hZero : ∀ j, ¬ positive j → liftRow j = 0)
    (hRow : ∀ j : Subtype positive, liftRow j.val = planeRow (F j))
    (hPlane : Summable (fun k => ‖planeRow k‖)) :
    Summable (fun j => ‖liftRow j‖) ∧ (∑' j, liftRow j) = ∑' k, planeRow k := by
  classical
  let P : Set J := {j | positive j}
  have hNorm : Summable (fun j : P => ‖liftRow j.val‖) :=
    (hPlane.comp_injective F.injective).congr (fun j => congrArg norm (hRow j).symm)
  have hSupport : Function.support liftRow ⊆ P := by
    intro j hj
    by_contra hn
    exact hj (hZero j hn)
  refine ⟨?_, ?_⟩
  · have hInd : Summable (P.indicator (fun j : J => ‖liftRow j‖)) :=
      (summable_subtype_iff_indicator (s := P)).mp hNorm
    apply hInd.congr
    intro j
    by_cases hj : j ∈ P
    · exact Set.indicator_of_mem hj _
    · rw [Set.indicator_of_notMem hj, hZero j hj, norm_zero]
  · calc
      (∑' j, liftRow j) = ∑' j : P, liftRow j.val :=
        (tsum_subtype_eq_of_support_subset hSupport).symm
      _ = ∑' j : P, planeRow (F j) := tsum_congr hRow
      _ = ∑' k, planeRow k := F.tsum_eq planeRow

end TiltedIsing.Impl.RG.Packet3
