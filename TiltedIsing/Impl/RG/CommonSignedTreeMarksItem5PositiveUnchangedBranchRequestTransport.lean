-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchRootedRequests

import Mathlib.Tactic.Abel

/-! # Move each untouched rooted request with its original list index -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

open Item5BranchPlacementLabel (rootedChildSlot rootedSiblingLocal rootedSiblingFactor)

variable {D : KernelChart} {r m : ℕ}

/-- Each rooted request has the same relative field and source data at
every restored parent anchor. The source word retains its order. -/
theorem childSlot_translate (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt) (i : Fin (r + 2)) :
    rootedChildSlot d pivot v.geometry i u =
      (rootedChildSlot d pivot v.geometry i 0).translateSources u := by
  let z := v.2.2.2.2.1
  let x := v.2.2.2.2.2
  let p : Item5RemainderSlot :=
    ⟨(item5AllocationSlots v.2.1 i).map (z i).2, (d.family.words i).length,
      fun k => ((z i).1.val k).1, fun k => ((z i).1.val k).2⟩
  have hu : item5BranchAbsolutePivot u z x i = item5BranchAbsolutePivot 0 z x i + u := by
    unfold item5BranchAbsolutePivot
    abel
  change p.translateSources (item5BranchAbsolutePivot u z x i) =
    (p.translateSources (item5BranchAbsolutePivot 0 z x i)).translateSources u
  exact (congrArg p.translateSources hu).trans (p.translateSources_add _ _).symm

/-- Restoring the parent anchor preserves request kind and index.
The local coefficient can depend on the absolute source edge. -/
theorem rootedRequest_translated (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt) (i : Fin (r + 2)) :
    List.Forall₂ (Item5ChildRequest.Translated u)
      (rootedRequestTable X j d pivot v 0 i).2 (rootedRequestTable X j d pivot v u i).2 := by
  unfold rootedRequestTable
  apply List.Forall₂.cons (.localTerm ..)
  refine List.Forall₂.cons ?_ .nil
  rw [childSlot_translate d pivot v u i]
  exact .old ..

/-- The untouched child occurrence moves independently of the list
indices of all other children. -/
noncomputable def rootedRequestEquiv (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt) (i : Fin (r + 2)) :
    (rootedRequestFamily X j d pivot v 0 i).Ix ≃ (rootedRequestFamily X j d pivot v u i).Ix :=
  Item5ChildRequest.translateAddressList (X.translateRemainder u j) (fun _ => Equiv.refl Unit)
    (fun _ => Equiv.refl Unit) _ _ (rootedRequest_translated X j d pivot v u i)

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
