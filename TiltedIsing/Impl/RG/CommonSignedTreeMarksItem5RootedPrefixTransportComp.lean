-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PrefixTransportComp
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedChildTransportComp

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProjectedMass

/-! # Composing the source pins of actual recursive branch children -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The unchanged and chronological positive children have a single
recursive index in the relative coordinates of their allocated word. -/
theorem item5_rootedBranch_prefixOccurrences_restore {D : KernelChart} {r N m o n : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (i : Fin r) (ho : (item5AllocationSlots owner i).length = o + 1)
    (hn : (a.words i).length = n + 2)
    (u : Pt) (z : (k : Fin r) → Item5ChildAllocation (L := JetLeg) a pivot owner k)
    (x : {x : Fin r → Pt // x (owner 0) = 0}) :
    let p := item5BranchChildSourceSlot a pivot owner i ho hn (z i)
    let q := item5RootedBranchChildRequest a pivot owner 0 z x i
    let T := D.item5PositiveAddressTransport
    let unmarked t := item5RootedBranchInheritedSourceEquiv a pivot owner i ho hn
      (X.addressRemainder j) (T.remainder X j) t z x
    let marked t := item5RootedBranchInheritedSourceEquiv a pivot owner i ho hn
      (X.addressRemainderChange Y j) (T.marked X Y j) t z x
    (∀ v : (X.addressRemainder j (p.atAnchor 0)).Ix,
      HEq (X.translateRemainder u j q (unmarked 0 v)) (unmarked u v)) ∧
    (∀ v : (X.addressRemainderChange Y j (p.atAnchor 0)).Ix,
      HEq (X.translateRemainderChange Y u j q (marked 0 v)) (marked u v)) := by
  intro p q T unmarked marked
  constructor
  · intro v
    exact item5RootedBranchInheritedSourceEquiv_restore_of_composes a pivot owner i ho hn
      (X.addressRemainder j) (fun t => X.translateRemainder t j)
      (fun s t => X.translateRemainder_comp s t j) u z x v
  · intro v
    exact item5RootedBranchInheritedSourceEquiv_restore_of_composes a pivot owner i ho hn
      (X.addressRemainderChange Y j) (fun t => X.translateRemainderChange Y t j)
      (fun s t => X.translateRemainderChange_comp Y s t j) u z x v

/-- The inherited marked remainder, translated with the original parent
placement, reads the very same predecessor row at the child's moved
anchor on the common cutoff. -/
theorem item5_rootedBranch_shiftedMarkedOccurrenceMass_eq
    {D : KernelChart} {r N m o n : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (i : Fin r) (ho : (item5AllocationSlots owner i).length = o + 1)
    (hn : (a.words i).length = n + 2)
    (u : Pt) (z : (k : Fin r) → Item5ChildAllocation (L := JetLeg) a pivot owner k)
    (x : {x : Fin r → Pt // x (owner 0) = 0})
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) :
    let A := X.addressRemainderChange Y j
    let T := D.item5PositiveAddressTransport.marked X Y j
    let p := item5BranchChildSourceSlot a pivot owner i ho hn (z i)
    let q := item5RootedBranchChildRequest a pivot owner 0 z x i
    let y := item5BranchChildSourceAnchor owner i ho (z i).2 (item5BranchAbsolutePivot u z x i)
    let E u := item5RootedBranchInheritedSourceEquiv a pivot owner i ho hn A T u z x
    ∀ v : (A (p.atAnchor 0)).Ix,
      Item5RemainderSlot.trimOccurrenceMass (A (q.translateSources u)) F w (p.weight κ b s t y)
        (X.translateRemainderChange Y u j q (E 0 v)) =
      item5RelativeOccurrenceRow A (T o) F w κ b s t y ⟨p, v⟩ := by
  intro A T p q y E v
  let q' := item5RootedBranchChildRequest a pivot owner u z x i
  have hs : q.translateSources u = q' := item5RootedBranchChildRequest_restore a pivot owner z x i u
  have hi := (item5_rootedBranch_prefixOccurrences_restore X Y j a pivot owner i ho hn u z x).2 v
  have hm := Item5CenteredAddress.trimOccurrenceMass_eq_of_heq (congrArg A hs)
    F w (p.weight κ b s t y) hi
  exact hm.trans (item5RootedBranchInheritedSourceEquiv_mass_eq a pivot owner i ho hn A T
    u z x F w κ b s t v)

end TiltedIsing.Impl.RG.Packet3
