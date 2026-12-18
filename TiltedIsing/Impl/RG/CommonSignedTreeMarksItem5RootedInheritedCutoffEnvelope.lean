-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffRestore
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchInheritedEnvelope

/-! # The inherited branch envelope in the rooted coordinates -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5RootedCutoffColumn

/-- On the actual chronological pair at a strictly inherited shell,
rooted columns with a marked child suffice for the whole original branch
cutoff. Membership of the fibre fixes the mark kind at the zero anchor.
The same cutoff and segment weight are used before and after reindexing. -/
theorem original_env_of_rooted_inheritedChild {D : KernelChart}
    (P Q : Item5PrimitivePrefix D) (j m : ℕ) (birth : Option ℕ)
    (hbirth : ∀ k, birth = some k → k < j)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (cap : ENNReal) :
    let old := birth.elim P (fun k => P.replaceBefore Q k)
    let new := P.replaceBefore Q (birth.elim 0 Nat.succ)
    let A := old.sourceWickAddresses new j false
    let E := placedEquiv old new j m pivot
    let child (a : Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix) :=
      old.sourceWickMarkKind new j false (a.1.atAnchor 0) a.2 = .child
    Env (fun u v => if child (E v).original then Item5PlacedCutoffColumn.row F w κ b s t u (E v)
      else 0) cap →
    Env (item5RelativeOccurrenceRow A (D.item5PositiveAddressTransport.wick old new j false m)
      F w κ b s t) cap := by
  intro old new A E child h
  refine P.sourceWickBranch_env_of_inheritedChild Q j m birth hbirth F w κ b s t cap ?_
  refine h.fiber (fun v => (E v).original) (fun u a => ?_)
  by_cases ha : child a
  · have hrow := original_row_le_rooted_fibre old new j m pivot F w κ b s t u a
    refine ((ite_eq_left ha).le.trans hrow).trans_eq ?_
    refine tsum_congr fun v => ?_
    have hv : child (E v.val).original := v.property.symm ▸ ha
    exact (ite_eq_left hv).symm
  · exact (ite_eq_right ha).trans_le zero_le

end TiltedIsing.Impl.RG.Packet3.Item5RootedCutoffColumn
