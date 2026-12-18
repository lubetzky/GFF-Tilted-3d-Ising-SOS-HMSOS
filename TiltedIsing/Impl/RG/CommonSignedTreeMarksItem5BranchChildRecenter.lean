-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchRelativePlacement
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceRowEnvelope

import Mathlib.Tactic

/-! # The first-source anchor of an allocated branching child -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Turn a field-pivot-relative child with a nonempty source word into
the relative query used by the induction at its first source. -/
def Item5RelativeSourceSlot.ofPlacement {m n : ℕ} {v : Pt}
    (p : Item5SourcePlacement (n + 2) m v) (l : Fin (n + 2) → JetLeg) :
    Item5RelativeSourceSlot m :=
  ⟨n, item5TranslateSourcePlacement (n + 2) m v 0 p, l⟩

/-- Restoring a recentered child at the translated location of its own
first source gives exactly the translated field-pivot query. -/
theorem Item5RelativeSourceSlot.ofPlacement_atAnchor {m n : ℕ} {v : Pt}
    (p : Item5SourcePlacement (n + 2) m v) (l : Fin (n + 2) → JetLeg) (t : Pt) :
    (ofPlacement p l).atAnchor (v + t) =
      (⟨List.ofFn p.2.val, n + 2, l, p.1⟩ : Item5RemainderSlot).translateSources t := by
  have hshift : 0 - v + (v + t - 0) = t := by abel
  let P := item5TranslateSourcePlacement (n + 2) m v 0 p
  let Q := item5TranslateSourcePlacement (n + 2) m 0 (v + t) P
  have hx (i : Fin (n + 2)) : Q.1 i = p.1 i + t := by
    change p.1 i + (0 - v) + (v + t - 0) = p.1 i + t
    rw [add_assoc, hshift]
  have he (i : Fin (m + 1)) :
      Q.2.val i = item5SourceAt (anchor (p.2.val i) + t) (p.2.val i).2 := by
    change item5SourceAt (anchor (item5SourceAt (anchor (p.2.val i) + (0 - v)) (p.2.val i).2) +
      (v + t - 0)) (item5SourceAt (anchor (p.2.val i) + (0 - v)) (p.2.val i).2).2 = _
    rw [item5SourceAt_anchor, add_assoc, hshift]
    rfl
  change (⟨List.ofFn Q.2.val, n + 2, l, Q.1⟩ : Item5RemainderSlot) =
    ⟨(List.ofFn p.2.val).map (fun e => item5SourceAt (anchor e + t) e.2),
      n + 2, l, fun i => p.1 i + t⟩
  rw [List.map_ofFn, show Q.2.val = _ from funext he, show Q.1 = _ from funext hx]
  rfl

private theorem remainderSlot_cast_degree {n k : ℕ} (h : n = k) (e : SourceWord)
    (l : Fin n → JetLeg) (x : Fin n → Pt) :
    (⟨e, n, l, x⟩ : Item5RemainderSlot) =
      ⟨e, k, l ∘ Fin.cast h.symm, x ∘ Fin.cast h.symm⟩ := by
  cases h
  rfl

/-- The actual allocated child query uses the first source of that child
as its induction anchor, even if the parent pins a different source.
The relative query depends only on the ordered allocation and on the
child's relative fields and edges. -/
theorem item5PinnedBranchEquiv_symm_childSlot_atAnchor {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (u : Pt) (z : (i : Fin r) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin r → Pt // x (owner 0) = 0}) (i : Fin r)
    {k b : ℕ} (hd : (a.words i).length = k + 2)
    (edges : Fin (b + 1) → CoefficientRgEdge)
    (he : List.ofFn edges = (item5AllocationSlots owner i).map (z i).2) :
    let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
    let e := List.ofFn p.2.val
    let f := fun j : Fin e.length => owner (Fin.cast List.length_ofFn j)
    let child : Item5SourcePlacement (k + 2) b (anchor (edges 0)) :=
      (fun j => ((z i).1.val (Fin.cast hd.symm j)).2, ⟨edges, rfl⟩)
    let rel := Item5RelativeSourceSlot.ofPlacement child (fun j => ((z i).1.val (Fin.cast hd.symm j)).1)
    (⟨subword e f i, (a.words i).length, fun j => (p.1 ((a.words i).get j)).1,
      fun j => (p.1 ((a.words i).get j)).2⟩ : Item5RemainderSlot) =
      rel.atAnchor (anchor (edges 0) + item5BranchAbsolutePivot u z x i) := by
  intro p e f child rel
  have h := item5PinnedBranchEquiv_symm_childSlot a pivot owner u z x i
  dsimp only at h
  rw [h, show rel.atAnchor _ = _ from
    Item5RelativeSourceSlot.ofPlacement_atAnchor child _ (item5BranchAbsolutePivot u z x i)]
  apply congrArg (fun s : Item5RemainderSlot => s.translateSources (item5BranchAbsolutePivot u z x i))
  dsimp only [child]
  rw [he]
  exact remainderSlot_cast_degree hd _ (fun j => ((z i).1.val j).1)
    (fun j => ((z i).1.val j).2)

end TiltedIsing.Impl.RG.Packet3
