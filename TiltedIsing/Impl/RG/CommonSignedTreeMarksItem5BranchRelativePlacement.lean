-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchProductSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocationWord
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceProbeTranslate

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchProductSum
import Mathlib.Tactic

/-! # The actual child slots in a source-pinned branch -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Assemble the pivot-relative source offsets in the original global
occurrence order. Repeated edge values retain their distinct slots. -/
def item5BranchSourceOffsets {L : Type*} {r N m : ℕ}
    {a : GaussianOccurrenceFamily (Fin r) N}
    {pivot : (i : Fin r) → Fin (a.words i).length} {owner : Fin (m + 1) → Fin r}
    (z : (i : Fin r) → Item5ChildAllocation (L := L) a pivot owner i) :
    Fin (m + 1) → CoefficientRgEdge :=
  fun k => (z (owner k)).2 ⟨k, rfl⟩

/-- Restore the common translation from the root's source offset. -/
def item5BranchAbsolutePivot {L : Type*} {r N m : ℕ}
    {a : GaussianOccurrenceFamily (Fin r) N}
    {pivot : (i : Fin r) → Fin (a.words i).length} {owner : Fin (m + 1) → Fin r}
    (u : Pt) (z : (i : Fin r) → Item5ChildAllocation (L := L) a pivot owner i)
    (x : {x : Fin r → Pt // x (owner 0) = 0}) (i : Fin r) : Pt :=
  x.val i + (u - anchor (item5BranchSourceOffsets z 0))

private theorem item5PinnedBranchEquiv_symm_placement {L : Type*} {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r) (u : Pt)
    (z : (i : Fin r) → Item5ChildAllocation (L := L) a pivot owner i)
    (x : {x : Fin r → Pt // x (owner 0) = 0}) :
    (item5PinnedBranchEquiv a pivot owner u).symm (z, x) =
      (item5PinnedAllocationEquiv a pivot owner u).symm
        (fun i => (z i).1, ⟨item5BranchSourceOffsets z,
          (item5SourcePivotsZeroEquiv owner u (item5BranchSourceOffsets z)).symm x⟩) := by
  rfl

/-- Reconstruct each field occurrence in its own child, at the
absolute pivot recovered from the first source pin. -/
theorem item5PinnedBranchEquiv_symm_word {L : Type*} {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r) (u : Pt)
    (z : (i : Fin r) → Item5ChildAllocation (L := L) a pivot owner i)
    (x : {x : Fin r → Pt // x (owner 0) = 0})
    (i : Fin r) (k : Fin (a.words i).length) :
    ((item5PinnedBranchEquiv a pivot owner u).symm (z, x)).1 ((a.words i).get k) =
      (((z i).1.val k).1, ((z i).1.val k).2 + item5BranchAbsolutePivot u z x i) := by
  rw [item5PinnedBranchEquiv_symm_placement]
  exact item5PinnedAllocationEquiv_symm_word a pivot owner u (fun i => (z i).1)
    (item5BranchSourceOffsets z) ((item5SourcePivotsZeroEquiv owner u (item5BranchSourceOffsets z)).symm x) i k

/-- Restore one source in its own child's pivot coordinates, with
the original direction and without changing occurrence order. -/
theorem item5PinnedBranchEquiv_symm_source {L : Type*} {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r) (u : Pt)
    (z : (i : Fin r) → Item5ChildAllocation (L := L) a pivot owner i)
    (x : {x : Fin r → Pt // x (owner 0) = 0}) (k : Fin (m + 1)) :
    ((item5PinnedBranchEquiv a pivot owner u).symm (z, x)).2.val k =
      item5TranslateSource (item5BranchAbsolutePivot u z x (owner k)) (item5BranchSourceOffsets z k) := by
  rw [item5PinnedBranchEquiv_symm_placement]
  exact item5PinnedAllocationEquiv_symm_source a pivot owner u (fun i => (z i).1)
    (item5BranchSourceOffsets z) ((item5SourcePivotsZeroEquiv owner u (item5BranchSourceOffsets z)).symm x) k

private theorem item5AllocationSlots_cast {m n r : ℕ} (h : n = m)
    (owner : Fin m → Fin r) (i : Fin r) :
    item5AllocationSlots (fun j : Fin n => owner (Fin.cast h j)) i =
      (item5AllocationSlots owner i).map
        (fun t => (⟨Fin.cast h.symm t.val, by simpa only [Fin.cast_cast, Fin.cast_eq_self] using t.property⟩ :
          {t : Fin n // owner (Fin.cast h t) = i})) := by
  subst n
  simp only [Fin.cast_refl]
  exact (List.map_id _).symm

private theorem item5BranchSourceOffsets_of_owner {L : Type*} {r N m : ℕ}
    {a : GaussianOccurrenceFamily (Fin r) N}
    {pivot : (i : Fin r) → Fin (a.words i).length} {owner : Fin (m + 1) → Fin r}
    (z : (i : Fin r) → Item5ChildAllocation (L := L) a pivot owner i)
    (k : Fin (m + 1)) (i : Fin r) (hk : owner k = i) :
    item5BranchSourceOffsets z k = (z i).2 ⟨k, hk⟩ := by
  subst i
  rfl

/-- The reconstructed subword is a translate of exactly the ordered
source offsets in its allocated child fibre. -/
theorem item5PinnedBranchEquiv_symm_subword {L : Type*} {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r) (u : Pt)
    (z : (i : Fin r) → Item5ChildAllocation (L := L) a pivot owner i)
    (x : {x : Fin r → Pt // x (owner 0) = 0}) (i : Fin r) :
    let e := List.ofFn ((item5PinnedBranchEquiv a pivot owner u).symm (z, x)).2.val
    let f := fun j : Fin e.length => owner (Fin.cast List.length_ofFn j)
    subword e f i =
      ((item5AllocationSlots owner i).map (z i).2).map
        (item5TranslateSource (item5BranchAbsolutePivot u z x i)) := by
  intro e f
  rw [item5_subword_eq_allocationSlots]
  rw [show item5AllocationSlots f i = _ from
    item5AllocationSlots_cast (n := e.length) List.length_ofFn owner i]
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro t _
  dsimp only [Function.comp_apply]
  rw [show e.get (Fin.cast List.length_ofFn.symm t.val) =
      ((item5PinnedBranchEquiv a pivot owner u).symm (z, x)).2.val t.val by
    simp only [e, List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self]]
  rw [item5PinnedBranchEquiv_symm_source, item5BranchSourceOffsets_of_owner z t.val i t.property,
    t.property]

/-- The actual allocated child query is a translation of a query
determined solely by that child's relative configuration. -/
theorem item5PinnedBranchEquiv_symm_childSlot {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r) (u : Pt)
    (z : (i : Fin r) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin r → Pt // x (owner 0) = 0}) (i : Fin r) :
    let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
    let e := List.ofFn p.2.val
    let f := fun j : Fin e.length => owner (Fin.cast List.length_ofFn j)
    (⟨subword e f i, (a.words i).length, fun k => (p.1 ((a.words i).get k)).1,
      fun k => (p.1 ((a.words i).get k)).2⟩ : Item5RemainderSlot) =
      (⟨(item5AllocationSlots owner i).map (z i).2, (a.words i).length, fun k => ((z i).1.val k).1,
        fun k => ((z i).1.val k).2⟩ : Item5RemainderSlot).translateSources
          (item5BranchAbsolutePivot u z x i) := by
  intro p e f
  have hsource := item5PinnedBranchEquiv_symm_subword a pivot owner u z x i
  have hfields (k : Fin (a.words i).length) :
      p.1 ((a.words i).get k) =
        (((z i).1.val k).1, ((z i).1.val k).2 + item5BranchAbsolutePivot u z x i) :=
    item5PinnedBranchEquiv_symm_word a pivot owner u z x i k
  change (⟨subword e f i, (a.words i).length, fun k => (p.1 ((a.words i).get k)).1,
      fun k => (p.1 ((a.words i).get k)).2⟩ : Item5RemainderSlot) =
    ⟨((item5AllocationSlots owner i).map (z i).2).map (item5TranslateSource (item5BranchAbsolutePivot u z x i)),
      (a.words i).length, fun k => ((z i).1.val k).1,
      fun k => ((z i).1.val k).2 + item5BranchAbsolutePivot u z x i⟩
  rw [show subword e f i = _ from hsource]
  simp only [hfields]

/-- A line sees only the difference of its children's rooted pivots
and the two relative field offsets. The common source-pin translation
cancels before any spatial sum. -/
theorem item5PinnedBranchEquiv_symm_displacement {L : Type*} {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r) (u : Pt)
    (z : (i : Fin r) → Item5ChildAllocation (L := L) a pivot owner i)
    (x : {x : Fin r → Pt // x (owner 0) = 0})
    (i j : Fin r) (k : Fin (a.words i).length) (l : Fin (a.words j).length) :
    let p := ((item5PinnedBranchEquiv a pivot owner u).symm (z, x)).1
    (p ((a.words i).get k)).2 - (p ((a.words j).get l)).2 =
      (x.val i - x.val j) + (((z i).1.val k).2 - ((z j).1.val l).2) := by
  intro p
  dsimp only [p]
  rw [item5PinnedBranchEquiv_symm_word, item5PinnedBranchEquiv_symm_word]
  dsimp only [item5BranchAbsolutePivot]
  abel

end TiltedIsing.Impl.RG.Packet3
