-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchJoinedProducts
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestSibling

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor

/-! # Actual untouched requests at each restored child slot -/

@[expose] public section

open Classical

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

open Item5BranchPlacementLabel (rootedChildSlot rootedSiblingLocal rootedSiblingFactor placement_fields)

variable {D : KernelChart} {r m : ℕ}

/-- The local site and ordered requests of an untouched child at its
absolute rooted slot. -/
noncomputable def rootedRequestTable (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt) (i : Fin (r + 2)) :
    Option ℕ × List Item5ChildRequest :=
  let H : Hist j := fun k => X.history k.val
  let s := rootedChildSlot d pivot v.geometry i u
  let L := rootedSiblingLocal D H (X.source j) d pivot v.geometry i u
  let ζ := rootedSiblingFactor H d pivot v.geometry i u
  (if j ≠ 0 ∧ s.word = [] then some j else none, [.localTerm L, .oldRemainder s ζ])

/-- The address family keeps the list index of the local request and
the remainder request, with the original local site tag. -/
noncomputable def rootedRequestFamily (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt) (i : Fin (r + 2)) :
    Item5AddressFamily :=
  let R := rootedRequestTable X j d pivot v u i
  Item5ChildRequest.addressList (X.addressRemainder j) (fun _ => .single 0) (fun _ => .single 0)
    R.1 R.2

private theorem slotLegs_heq {p q : Item5RemainderSlot} (h : p = q) : HEq p.legs q.legs := by
  subst q
  rfl

/-- The original untouched request list at the restored exterior probe
has the rooted slot, local value, recursive power and site tag. -/
theorem requestTable_eq_rootedRequestTable (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt) (i : Fin (r + 2)) :
    let p := (Item5UntouchedBranchLabel.rootedEquiv (u := u) pivot).symm v
    let slot := p.geometry.probeSlot
    let a := (p.fieldAddress d).2
    (if j ≠ 0 ∧ subword slot.word a.1 i = [] then some j else none,
      a.childRequests (D := D) (fun k : Fin (j + 1) => X.history k.val) (X.source j)
        d.mask slot.legs slot.positions i) = rootedRequestTable X j d pivot v u i := by
  intro p slot a
  let H : Hist j := fun k => X.history k.val
  let y := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  let s := a.childSlot slot.legs slot.positions i
  let S := rootedChildSlot d pivot v.geometry i u
  let z := jetKernelOneStepOccurrences a.2.2.1 slot.legs slot.positions
  let c := v.2.2.2.1 i
  have hs : s = S := @childSlot_eq r m d pivot v u i
  have hw := congrArg Item5RemainderSlot.word hs
  have hn := congrArg Item5RemainderSlot.degree hs
  have hlegs : s.legs = S.legs := eq_of_heq (slotLegs_heq hs)
  have hz : z = y.1 := @placement_fields d.pairs d.external m u y
  let L (q : SourceWord) (pos : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt) :=
    (Item5CenteredState.localState D).childPart H (X.source j) q c d.family d.mask i pos (.inr ())
  let R (l : Fin (d.family.words i).length → JetLeg) (n : ℕ) :=
    if c = .regular ∧ d.mask i l then (1 + KernelChart.z H)⁻¹ ^ (n / 2) else 0
  let requests (p : Item5RemainderSlot) (l ζ : ℂ) :=
    (if j ≠ 0 ∧ p.word = [] then some j else none,
      [Item5ChildRequest.localTerm l, .oldRemainder p ζ])
  change requests s (L s.word z) (R s.legs s.degree) =
    requests S (L S.word y.1) (R S.legs S.degree)
  have hL := congrArg₂ L hw hz
  have hR := congrArg₂ R hlegs hn
  have hpair : (L s.word z, R s.legs s.degree) = (L S.word y.1, R S.legs S.degree) :=
    Prod.ext hL hR
  exact congrArg₂ (fun q (pair : ℂ × ℂ) => requests q pair.1 pair.2) hs hpair

/-- The child family in the pointwise product keeps both requests
evaluated at the restored slot. -/
theorem requestFamily_eq_rootedRequestFamily (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt) (i : Fin (r + 2)) :
    let p := (Item5UntouchedBranchLabel.rootedEquiv (u := u) pivot).symm v
    let slot := p.geometry.probeSlot
    let a := (p.fieldAddress d).2
    a.requestFamily (D := D) (fun k : Fin (j + 1) => X.history k.val) (X.source j)
      d.mask slot.legs slot.positions (X.addressRemainder j) i =
      rootedRequestFamily X j d pivot v u i := by
  let family (R : Option ℕ × List Item5ChildRequest) :=
    Item5ChildRequest.addressList (X.addressRemainder j) (fun _ => .single 0) (fun _ => .single 0) R.1 R.2
  exact congrArg family (requestTable_eq_rootedRequestTable X j d pivot v u i)

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
