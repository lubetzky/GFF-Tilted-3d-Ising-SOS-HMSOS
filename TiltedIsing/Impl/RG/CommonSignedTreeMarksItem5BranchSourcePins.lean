-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchRelativePlacement
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimGeometry

import Mathlib.Tactic

/-! # The first-source pins of the actual allocated branch children -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

/-- A nonempty ordered allocation uses its own first source as the
relative origin. The source order is inherited from the original word. -/
def item5BranchChildSourceEquiv {L : Type*} {r N m o : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (i : Fin r) (ho : (item5AllocationSlots owner i).length = o + 1) :
    Item5ChildAllocation (L := L) a pivot owner i ≃
      ((Fin (a.words i).length → L × Pt) × Item5PinnedSources o 0) :=
  let e := (finCongr ho.symm).trans (item5AllocationSlotsEquiv owner i)
  (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr e.symm (Equiv.refl _))).trans
    (item5ChildSourcePivotEquiv (pivot i) 0)

/-- The precise source origin recovered from the allocated relative word
and the absolute field pivot of that child. -/
def item5BranchChildSourceAnchor {r m o : ℕ} (owner : Fin (m + 1) → Fin r)
    (i : Fin r) (ho : (item5AllocationSlots owner i).length = o + 1)
    (e : {k : Fin (m + 1) // owner k = i} → CoefficientRgEdge) (base : Pt) : Pt :=
  anchor (e (item5AllocationSlotsEquiv owner i (Fin.cast ho.symm 0))) + base

/-- The actual relative query for a nonempty allocated child, at its
fixed even degree. The field pivot is recovered from the relative fields,
so restriction to this degree preserves multiplicities. -/
def item5BranchChildSourceSlot {r N m o n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (i : Fin r) (ho : (item5AllocationSlots owner i).length = o + 1)
    (hn : (a.words i).length = n + 2)
    (z : Item5ChildAllocation (L := JetLeg) a pivot owner i) :
    Item5RelativeSourceSlot o :=
  let v := item5BranchChildSourceEquiv a pivot owner i ho z
  ⟨n, (fun k => (v.1 (Fin.cast hn.symm k)).2, v.2),
    fun k => (v.1 (Fin.cast hn.symm k)).1⟩

/-- The branch child requests inject into the source-pinned rows of the
induction at a fixed allocated order and child degree. -/
theorem item5BranchChildSourceSlot_injective {r N m o n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (i : Fin r) (ho : (item5AllocationSlots owner i).length = o + 1)
    (hn : (a.words i).length = n + 2) :
    Function.Injective (item5BranchChildSourceSlot a pivot owner i ho hn) := by
  intro z w h
  apply (item5BranchChildSourceEquiv a pivot owner i ho).injective
  let v := item5BranchChildSourceEquiv a pivot owner i ho z
  let v' := item5BranchChildSourceEquiv a pivot owner i ho w
  change (⟨n, (fun k => (v.1 (Fin.cast hn.symm k)).2, v.2),
      fun k => (v.1 (Fin.cast hn.symm k)).1⟩ : Item5RelativeSourceSlot o) =
      ⟨n, (fun k => (v'.1 (Fin.cast hn.symm k)).2, v'.2),
        fun k => (v'.1 (Fin.cast hn.symm k)).1⟩ at h
  have h' := eq_of_heq (Sigma.mk.inj h).2
  apply Prod.ext
  · funext k
    have hl := congrFun (congrArg Prod.snd h') (Fin.cast hn k)
    have hx := congrFun (congrArg (Prod.fst ∘ Prod.fst) h') (Fin.cast hn k)
    simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using Prod.ext hl hx
  · exact congrArg (Prod.snd ∘ Prod.fst) h'

private theorem item5AllocationWord_eq_ofFn {r m o : ℕ} (owner : Fin (m + 1) → Fin r)
    (i : Fin r) (ho : (item5AllocationSlots owner i).length = o + 1)
    (f : {k : Fin (m + 1) // owner k = i} → CoefficientRgEdge) :
    List.ofFn (fun j : Fin (o + 1) => f (item5AllocationSlotsEquiv owner i
      (Fin.cast ho.symm j))) = (item5AllocationSlots owner i).map f := by
  apply List.ext_get
  · simp only [List.length_ofFn, List.length_map, ho]
  · intro j hj₁ hj₂
    rw [List.get_ofFn]
    change _ = (List.map f (item5AllocationSlots owner i))[j]
    rw [List.getElem_map]
    rfl

/-- Restoring the relative child at its own first source gives exactly
the ordered query evaluated by the branch. -/
theorem item5BranchChildSourceSlot_atAnchor {r N m o n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (i : Fin r) (ho : (item5AllocationSlots owner i).length = o + 1)
    (hn : (a.words i).length = n + 2)
    (z : Item5ChildAllocation (L := JetLeg) a pivot owner i) (base : Pt) :
    let u := item5BranchChildSourceAnchor owner i ho z.2 base
    (item5BranchChildSourceSlot a pivot owner i ho hn z).atAnchor u =
      (⟨(item5AllocationSlots owner i).map z.2, n + 2,
        fun k => (z.1.val (Fin.cast hn.symm k)).1,
        fun k => (z.1.val (Fin.cast hn.symm k)).2⟩ : Item5RemainderSlot).translateSources base := by
  intro u
  let e := (finCongr ho.symm).trans (item5AllocationSlotsEquiv owner i)
  let t := anchor (z.2 (e 0))
  change (⟨List.ofFn (fun k : Fin (o + 1) =>
      item5SourceAt (anchor (item5SourceAt (anchor (z.2 (e k)) - t) (z.2 (e k)).2) +
        (u - 0)) (z.2 (e k)).2), n + 2,
      fun k => (z.1.val (Fin.cast hn.symm k)).1,
      fun k => (z.1.val (Fin.cast hn.symm k)).2 - t + (u - 0)⟩ : Item5RemainderSlot) =
    ⟨((item5AllocationSlots owner i).map z.2).map (item5TranslateSource base), n + 2,
      fun k => (z.1.val (Fin.cast hn.symm k)).1,
      fun k => (z.1.val (Fin.cast hn.symm k)).2 + base⟩
  have hpos (x : Pt) : x - t + (u - 0) = x + base := by
    change x - t + (t + base - 0) = x + base
    abel
  simp only [item5SourceAt_anchor, hpos]
  congr 1
  rw [List.map_map, ← item5AllocationWord_eq_ofFn owner i ho]
  rfl

end TiltedIsing.Impl.RG.Packet3
