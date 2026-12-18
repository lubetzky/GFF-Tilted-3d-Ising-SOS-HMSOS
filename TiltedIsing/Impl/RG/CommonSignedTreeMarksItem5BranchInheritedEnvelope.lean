-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveBranchOccurrenceArity

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchInheritedCovarianceZero
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent

/-! # The inherited envelope on the original branching cutoff -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- At a strictly inherited shell, the envelope on child marks bounds the
entire original branch cutoff. The current line and entry marks have zero
mass, so the same cap applies for either choice of interaction tag. -/
theorem sourceWickBranch_env_of_inheritedChild {D : KernelChart}
    (P Q : Item5PrimitivePrefix D) (j m : ℕ) (birth : Option ℕ)
    (hbirth : ∀ k, birth = some k → k < j)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (cap : ENNReal) :
    let old := birth.elim P (fun k => P.replaceBefore Q k)
    let new := P.replaceBefore Q (birth.elim 0 Nat.succ)
    let A := old.sourceWickAddresses new j false
    let row := item5RelativeOccurrenceRow A (D.item5PositiveAddressTransport.wick old new j false m)
      F w κ b s t
    Env (fun u a => if old.sourceWickMarkKind new j false (a.1.atAnchor 0) a.2 = .child
      then row u a else 0) cap →
    Env row cap := by
  intro old new A row h
  obtain ⟨hh, hΓ, hg⟩ := P.inheritedCursors_current Q j birth hbirth
  refine h.of_le (fun u a => ?_) le_rfl
  rcases a with ⟨r, π, v⟩
  cases hv : v.1.2.2.2.2.2 with
  | inl k =>
    have hk : old.sourceWickMarkKind new j false (r.atAnchor 0) ⟨π, v⟩ = .child :=
      congrArg WickMarkKind.ofSum hv
    exact (ite_eq_left hk).symm.le
  | inr k =>
    have hz := old.relativeWickBranchOccurrenceRow_eq_zero_of_covariance_of_current
      new j m r π hh hΓ (congrArg JetKernelOneStepPairingData.value hg) v ⟨k, hv⟩ u F w κ b s t
    exact hz.trans_le zero_le

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
