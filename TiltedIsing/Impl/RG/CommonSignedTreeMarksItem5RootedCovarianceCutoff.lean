-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedGroupedCutoff

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedGroupedCutoff

/-! # The covariance subfamily of the original branching cutoff -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5RootedCutoffColumn

open Item5BranchPlacementLabel

/-- An envelope on rooted tree-line and residual-entry columns bounds
the original covariance subfamily. The restored anchor, selected row
and original cutoff are the same on both sides. The two mark kinds
are retained with their dependent indices. -/
theorem original_covariance_env_of_rooted {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (pivot : ∀ (r : ℕ) (c : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (c.family.words i).length)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (cap : ENNReal) :
    let A := X.sourceWickAddresses Y j false
    let E := placedEquiv X Y j m pivot
    let covariance (a : Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix) :=
      X.sourceWickMarkKind Y j false (a.1.atAnchor 0) a.2 ≠ .child
    let Column := {v : Item5RootedCutoffColumn X Y j m pivot // ¬ isChildColumn v}
    Env (fun u (v : Column) => Item5PlacedCutoffColumn.row F w κ b s t u (E v.val)) cap →
    Env (fun u a => if covariance a then
      item5RelativeOccurrenceRow A (D.item5PositiveAddressTransport.wick X Y j false m)
        F w κ b s t u a else 0) cap := by
  intro A E covariance Column h
  let project (v : Column) := (E v.val).original
  refine h.fiber project ?_
  intro u a
  by_cases ha : covariance a
  · rw [ite_eq_left ha]
    refine (original_row_le_rooted_fibre X Y j m pivot F w κ b s t u a).trans ?_
    let I := {v : Item5RootedCutoffColumn X Y j m pivot // (E v).original = a}
    let J := {v : Column // project v = a}
    let lift (v : I) : J :=
      ⟨⟨v.val, fun hc => (v.property.symm ▸ ha) ((placed_rooted_child_iff v.val).mpr hc)⟩, v.property⟩
    have hinj : Function.Injective lift := by
      intro v₁ v₂ hEq
      apply Subtype.ext
      exact congrArg (fun v : J => v.val.val) hEq
    exact ENNReal.tsum_comp_le_tsum_of_injective hinj
      (fun v : J => Item5PlacedCutoffColumn.row F w κ b s t u (E v.val.val))
  · exact (ite_eq_right ha).trans_le zero_le

end TiltedIsing.Impl.RG.Packet3.Item5RootedCutoffColumn
