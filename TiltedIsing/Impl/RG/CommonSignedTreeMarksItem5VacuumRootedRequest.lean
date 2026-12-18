-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedRows

import Mathlib.Tactic

/-! # Original child requests after reindexing the weighted vacuum sum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem vacuumRestored_childSlot {r m : ℕ}
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1)) (u : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent) (mark : Item5WickMark h)
    (i : Fin (r + 1)) :
    let p := (d.vacuumPinnedPlacementEquiv owner u).symm (z, x)
    ∀ (e : SourceWord) (he : e = List.ofFn p.2.val),
      let address : Item5CenteredAddress d.family e :=
        ⟨fun k => owner (Fin.cast ((congrArg List.length he).trans List.length_ofFn) k),
          h, p.1, fun k _ => c k, mark⟩
      address.childSlot (fun k => (Fin.cast d.vacuum k).elim0)
        (fun k => (Fin.cast d.vacuum k).elim0) i =
        item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i := by
  intro p e he address
  subst e
  exact d.vacuumPinnedPlacementEquiv_symm_childSlot owner u z x h (fun k _ => c k) mark i

/-- Each child query in the reindexed scalar sum is the original child
request evaluated at its own pivot. This includes the argument of the
component selection and the ordered source word of every child. -/
theorem item5VacuumRootedLabelEquiv_symm_childSlot {r m : ℕ}
    (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt)
    (v : Item5VacuumRootedLabel d m) (i : Fin (r + 1)) :
    let a := (item5VacuumRootedLabelEquiv d u).symm v
    a.2.childSlot (fun k => (Fin.cast d.vacuum k).elim0)
      (fun k => (Fin.cast d.vacuum k).elim0) i =
      item5RootedBranchChildRequest d.family d.vacuumPivot v.1 u v.2.2.1 v.2.2.2 i := by
  rcases v with ⟨owner, ⟨h, c, mark⟩, z, x⟩
  let p := (d.vacuumPinnedPlacementEquiv owner u).symm (z, x)
  let e := (item5VacuumPinnedWord p.2).1 :: (item5VacuumPinnedWord p.2).2
  exact vacuumRestored_childSlot d owner u z x h c mark i e (item5VacuumPinnedWord_cons p.2)

/-- Component selection at a rooted vacuum label depends only on the
relative ordered child words. It is constant in the free pivots. -/
theorem item5VacuumRootedLabelEquiv_symm_componentsSelected {r m : ℕ} (D : KernelChart)
    (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt) (v : Item5VacuumRootedLabel d m) :
    let a := (item5VacuumRootedLabelEquiv d u).symm v
    Item5Observation.vacuumComponentsSelected D j (item5VacuumPinnedWord a.1) ⟨⟨r, d⟩, a.2⟩ ↔
      ∀ i, v.2.1.2.1 i ∈ Item5CenteredState.selection D j
        ((item5AllocationSlots v.1 i).map (v.2.2.1 i).2) := by
  classical
  intro a
  let R i := item5RootedBranchChildRequest d.family d.vacuumPivot v.1 u v.2.2.1 v.2.2.2 i
  have hslot (i : Fin (r + 1)) :
      (a.2.childSlot (fun k => (Fin.cast d.vacuum k).elim0)
        (fun k => (Fin.cast d.vacuum k).elim0) i).word = (R i).word :=
    congrArg Item5RemainderSlot.word (item5VacuumRootedLabelEquiv_symm_childSlot d u v i)
  have hselection (i : Fin (r + 1)) :
      Item5CenteredState.selection D j (R i).word =
        Item5CenteredState.selection D j ((item5AllocationSlots v.1 i).map (v.2.2.1 i).2) := by
    unfold Item5CenteredState.selection
    change (if D.loc = .sine ∧ j ≠ 0 ∧ (((item5AllocationSlots v.1 i).map (v.2.2.1 i).2).map _) = []
      then Item5InputComponent.all else {.regular}) = _
    simp only [List.map_eq_nil_iff]
  change (∀ i, v.2.1.2.1 i ∈ Item5CenteredState.selection D j
    (a.2.childSlot (fun k => (Fin.cast d.vacuum k).elim0)
      (fun k => (Fin.cast d.vacuum k).elim0) i).word) ↔ _
  exact forall_congr' fun i => by rw [hslot i, hselection i]

/-- The restored center tuple feeds the same complete field placement
as the source-pinned branch evaluator, including at arity one. -/
theorem item5VacuumRootedLabelEquiv_symm_complete {r m : ℕ}
    (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt) (v : Item5VacuumRootedLabel d m) :
    let a := (item5VacuumRootedLabelEquiv d u).symm v
    (jetKernelOneStepOccurrences a.2.2.2.1 (fun k => (Fin.cast d.vacuum k).elim0)
      (fun k => (Fin.cast d.vacuum k).elim0), a.1) =
      (item5PinnedBranchEquiv d.family d.vacuumPivot v.1 u).symm v.2.2 := by
  rcases v with ⟨owner, info, z, x⟩
  exact d.vacuumPinnedPlacementEquiv_symm_complete owner u z x

end TiltedIsing.Impl.RG.Packet3
