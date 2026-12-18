-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RequestTransportComp
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBranchOccurrenceMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedOccurrence
import Mathlib.Tactic.Abel

/-! # Restoring a relative occurrence at the moving anchor of its child -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem transported_cast_heq {A : Item5RemainderSlot → Item5AddressFamily}
    {t : Pt} (T : Item5SlotTransport A t) {s q : Item5RemainderSlot}
    (e : s = q) (v : (A s).Ix) :
    HEq (T q (Equiv.cast (congrArg (fun p => (A p).Ix) e) v)) (T s v) := by
  subst q
  rfl

/-- Move the original rooted query at its own source anchor and recover
the same predecessor occurrence as by direct restoration. -/
theorem Item5SlotTransport.atAnchor_comp_of_composes
    {A : Item5RemainderSlot → Item5AddressFamily} {y u : Pt}
    (S : Item5SlotTransport A y) (T : Item5SlotTransport A u)
    (U : Item5SlotTransport A (y + u)) (h : S.Composes T U)
    {m : ℕ} (r : Item5RelativeSourceSlot m) (i : (A (r.atAnchor 0)).Ix) :
    let restore (t : Pt) (E : Item5SlotTransport A t) :=
      (E (r.atAnchor 0)).trans
        (Equiv.cast (congrArg (fun p => (A p).Ix) (r.atAnchor_eq_translate_zero t).symm))
    HEq (T (r.atAnchor y) (restore y S i)) (restore (y + u) U i) := by
  intro restore
  let p := r.atAnchor 0
  let I := fun q => (A q).Ix
  have hS : p.translateSources y = r.atAnchor y := (r.atAnchor_eq_translate_zero y).symm
  have hU : p.translateSources (y + u) = r.atAnchor (y + u) :=
    (r.atAnchor_eq_translate_zero (y + u)).symm
  have hleft := transported_cast_heq T hS (S p i)
  have hright := cast_heq (congrArg I hU) (U p i)
  exact hleft.trans ((h p i).trans hright.symm)

/-- Translating the whole placement moves each allocated child's first
source by the same displacement, regardless of its field pivot. -/
theorem item5BranchChildSourceAnchor_restore {r N m o : ℕ}
    {a : GaussianOccurrenceFamily (Fin r) N}
    {pivot : (i : Fin r) → Fin (a.words i).length}
    {owner : Fin (m + 1) → Fin r}
    (z : (i : Fin r) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin r → Pt // x (owner 0) = 0}) (i : Fin r)
    (ho : (item5AllocationSlots owner i).length = o + 1) (u : Pt) :
    item5BranchChildSourceAnchor owner i ho (z i).2 (item5BranchAbsolutePivot u z x i) =
      item5BranchChildSourceAnchor owner i ho (z i).2 (item5BranchAbsolutePivot 0 z x i) + u := by
  unfold item5BranchChildSourceAnchor item5BranchAbsolutePivot
  abel

/-- The allocated child itself follows the translation of the whole rooted label. -/
theorem item5RootedBranchChildRequest_restore {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (z : (i : Fin r) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin r → Pt // x (owner 0) = 0}) (i : Fin r) (u : Pt) :
    (item5RootedBranchChildRequest a pivot owner 0 z x i).translateSources u =
      item5RootedBranchChildRequest a pivot owner u z x i := by
  have hb : item5BranchAbsolutePivot 0 z x i + u = item5BranchAbsolutePivot u z x i := by
    unfold item5BranchAbsolutePivot
    abel
  unfold item5RootedBranchChildRequest
  rw [Item5RemainderSlot.translateSources_add, hb]

/-- The rooted positive request commutes with the parent shift whenever
the recursive slot transports compose. The restored input index is the
same one from the allocated child's zero-source-anchor coordinates. -/
theorem item5RootedBranchInheritedSourceEquiv_restore_of_composes {r N m o n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (i : Fin r) (ho : (item5AllocationSlots owner i).length = o + 1)
    (hn : (a.words i).length = n + 2)
    (A : Item5RemainderSlot → Item5AddressFamily) (T : ∀ u, Item5SlotTransport A u)
    (hT : ∀ s t, (T s).Composes (T t) (T (s + t)))
    (u : Pt) (z : (k : Fin r) → Item5ChildAllocation (L := JetLeg) a pivot owner k)
    (x : {x : Fin r → Pt // x (owner 0) = 0})
    (v : (A ((item5BranchChildSourceSlot a pivot owner i ho hn (z i)).atAnchor 0)).Ix) :
    let pull : Item5RelativeOccurrenceTransport A := fun _ t p =>
      (T t (p.atAnchor 0)).trans
        (Equiv.cast (congrArg (fun q => (A q).Ix) (p.atAnchor_eq_translate_zero t).symm))
    let E t := item5RootedBranchInheritedSourceEquiv a pivot owner i ho hn A pull t z x
    HEq (T u (item5RootedBranchChildRequest a pivot owner 0 z x i) (E 0 v)) (E u v) := by
  intro pull E
  let p := item5BranchChildSourceSlot a pivot owner i ho hn (z i)
  let q t := item5RootedBranchChildRequest a pivot owner t z x i
  let y t := item5BranchChildSourceAnchor owner i ho (z i).2 (item5BranchAbsolutePivot t z x i)
  let I := fun s => (A s).Ix
  have hq (t : Pt) : p.atAnchor (y t) = q t :=
    (item5PinnedBranchEquiv_symm_inheritedSourceSlot a pivot owner i ho hn t z x).symm.trans
      (item5PinnedBranchEquiv_symm_childSlot a pivot owner t z x i)
  have hy : y u = y 0 + u := item5BranchChildSourceAnchor_restore z x i ho u
  have hleft : HEq (T u (q 0) (E 0 v)) (T u (p.atAnchor (y 0)) (pull o (y 0) p v)) :=
    transported_cast_heq (T u) (hq 0) (pull o (y 0) p v)
  have hright : HEq (E u v) (pull o (y u) p v) :=
    cast_heq (congrArg I (hq u)) (pull o (y u) p v)
  have hmid := Item5SlotTransport.atAnchor_comp_of_composes
    (T (y 0)) (T u) (T (y 0 + u)) (hT (y 0) u) p v
  have hv : HEq (pull o (y 0 + u) p v) (pull o (y u) p v) := by
    rw [hy]
  exact hleft.trans (hmid.trans (hv.trans hright.symm))

end TiltedIsing.Impl.RG.Packet3
