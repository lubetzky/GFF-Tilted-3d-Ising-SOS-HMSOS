-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocationWord
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Paths

import Mathlib.Tactic

/-! # The path of one labelled source slot through the allocated words -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Transport a slot of the canonical child subword to the fibre of
slots in its parent word. -/
def item5SubwordSlotEquiv {r : ℕ} (e : SourceWord)
    (owner : Fin e.length → Fin r) (c : Fin r) :
    Fin (subword e owner c).length ≃ {i : Fin e.length // owner i = c} :=
  (Fin.castOrderIso (by rw [item5_subword_eq_allocationSlots, List.length_map])).toEquiv.trans
    (item5AllocationSlotsEquiv owner c)

/-- Reading a transported slot recovers the original physical edge
even when different slots have the same edge value. -/
theorem item5_get_subwordSlotEquiv {r : ℕ} (e : SourceWord)
    (owner : Fin e.length → Fin r) (c : Fin r) (i : Fin (subword e owner c).length) :
    (subword e owner c).get i = e.get ((item5SubwordSlotEquiv e owner c) i).val := by
  have hi : i.val < (item5AllocationSlots owner c).length := by
    simpa only [item5_subword_eq_allocationSlots, List.length_map] using i.isLt
  change (subword e owner c)[i.val] =
    e.get ((item5AllocationSlots owner c).get ⟨i.val, hi⟩).val
  rw [List.getElem_of_eq (item5_subword_eq_allocationSlots e owner c) i.isLt]
  simp only [List.getElem_map, List.get_eq_getElem]

/-- A recursive routing uses the exact allocation at each Wick vertex.
The colour, positions and Wick data can be attached to the same tree
without changing where a source slot is routed. -/
inductive Item5SourceRouting : SourceWord → OccurrenceTree → Type where
  | leaf (e : SourceWord) (j : ℕ) : Item5SourceRouting e (.endpoint j)
  | branch {e : SourceWord} {j r l d : ℕ} {T : Fin r → OccurrenceTree}
      (owner : Fin e.length → Fin r)
      (child : ∀ i, Item5SourceRouting (subword e owner i) (T i)) :
        Item5SourceRouting e (.vertex j r l d T)

namespace Item5SourceRouting

/-- The marked source path is located by the successive assigned
child occurrences. Equality of physical edges is never tested. -/
def locate : {e : SourceWord} → {T : OccurrenceTree} →
    Item5SourceRouting e T → Fin e.length → Located T
  | _, _, .leaf _ _, _ => .endpoint
  | e, _, .branch owner child, i =>
      .descend (owner i) ((child (owner i)).locate
        ((item5SubwordSlotEquiv e owner (owner i)).symm ⟨i, rfl⟩))

/-- The terminal edge is read at its actual leaf slot. -/
def edge : {e : SourceWord} → {T : OccurrenceTree} →
    Item5SourceRouting e T → Fin e.length → CoefficientRgEdge
  | e, _, .leaf _ _, i => e.get i
  | e, _, .branch owner child, i =>
      (child (owner i)).edge ((item5SubwordSlotEquiv e owner (owner i)).symm ⟨i, rfl⟩)

/-- Through any number of nested allocations the routed source
occurrence denotes the original edge. -/
theorem edge_eq_get {e : SourceWord} {T : OccurrenceTree} (A : Item5SourceRouting e T)
    (i : Fin e.length) : A.edge i = e.get i := by
  induction A with
  | leaf => rfl
  | branch owner child ih =>
    let E := item5SubwordSlotEquiv _ owner (owner i)
    change (child (owner i)).edge (E.symm ⟨i, rfl⟩) = _
    rw [ih]
    have he := item5_get_subwordSlotEquiv _ owner (owner i) (E.symm ⟨i, rfl⟩)
    simpa only [E, Equiv.apply_symm_apply] using he

end Item5SourceRouting

end TiltedIsing.Impl.RG.Packet3
