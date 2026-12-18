-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryEnvelopeCount

import Mathlib.Tactic

/-! # Recover an inherited unary label from its relative child -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The complete Wick word in contracted-then-retained occurrence order,
recovered from the one child's original ordered fields. -/
noncomputable def item5PositiveUnaryComplete (d : JetKernelOneStepCanonicalSelfIndex)
    (l : Fin (d.1 + 2) → JetLeg) (x : Fin (d.1 + 2) → Pt) :
    Fin (d.datum.pairs + d.datum.pairs + d.datum.external) → JetLeg × Pt :=
  fun k => let i := Fin.cast (d.datum.length 0) ((item5UnarySlots d.datum.family).symm k)
    (l i, x i)

/-- Reconstruct the complete centered label from the predecessor fields.
Repeated source labels retain their original positions in the word. -/
noncomputable def item5PositiveUnaryAddress (d : JetKernelOneStepCanonicalSelfIndex)
    (h : ChannelIx d.datum.family) (e : SourceWord)
    (l : Fin (d.1 + 2) → JetLeg) (x : Fin (d.1 + 2) → Pt) :
    Item5CenteredAddress d.datum.family e :=
  Item5CenteredAddress.sourceUnaryAt h e
    (item5PositiveUnaryComplete d l x ∘ Fin.castAdd d.datum.external)

/-- The retained labels in the complete unary occurrence. -/
noncomputable def item5PositiveUnaryRetained (d : JetKernelOneStepCanonicalSelfIndex)
    (l : Fin (d.1 + 2) → JetLeg) (x : Fin (d.1 + 2) → Pt) :
    Fin d.datum.external → JetLeg × Pt :=
  item5PositiveUnaryComplete d l x ∘ Fin.natAdd (d.datum.pairs + d.datum.pairs)

/-- Re-indexing the complete label and then taking its original request
recovers the child slot exactly. -/
theorem item5PositiveUnaryAddress_childSlot (d : JetKernelOneStepCanonicalSelfIndex)
    (h : ChannelIx d.datum.family) (e : SourceWord)
    (l : Fin (d.1 + 2) → JetLeg) (x : Fin (d.1 + 2) → Pt) :
    let addr := item5PositiveUnaryAddress d h e l x
    let ret := item5PositiveUnaryRetained d l x
    addr.childSlot (Prod.fst ∘ ret) (Prod.snd ∘ ret) 0 = ⟨e, d.1 + 2, l, x⟩ := by
  intro addr ret
  have hFull :
      jetKernelOneStepOccurrences addr.2.2.1 (Prod.fst ∘ ret) (Prod.snd ∘ ret) =
        item5PositiveUnaryComplete d l x := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [jetKernelOneStepOccurrences, Fin.append_left, addr, item5PositiveUnaryAddress,
        Item5CenteredAddress.sourceUnaryAt, Function.comp_apply]
      rfl
    · simp only [jetKernelOneStepOccurrences, Fin.append_right, ret, item5PositiveUnaryRetained,
        Function.comp_apply, Prod.eta]
      rfl
  -- Keep the cast to the original degree explicit.
  have hSlot (i : Fin (d.datum.family.words 0).length) :
      item5PositiveUnaryComplete d l x ((d.datum.family.words 0).get i) =
        (l (Fin.cast (d.datum.length 0) i), x (Fin.cast (d.datum.length 0) i)) := by
    have he : (d.datum.family.words 0).get i = item5UnarySlots d.datum.family i := rfl
    let k := (d.datum.family.words 0).get i
    change (l (Fin.cast (d.datum.length 0) ((item5UnarySlots d.datum.family).symm k)),
      x (Fin.cast (d.datum.length 0) ((item5UnarySlots d.datum.family).symm k))) = _
    change k = item5UnarySlots d.datum.family i at he
    rw [he, Equiv.symm_apply_apply]
  have hWord : subword e addr.1 (0 : Fin 1) = e := by
    simp [addr, item5PositiveUnaryAddress, Item5CenteredAddress.sourceUnaryAt, subword]
  unfold Item5CenteredAddress.childSlot
  simp only [hWord, hFull]
  have castSlot {N K : ℕ} (hh : N = K) (ls : Fin K → JetLeg) (xs : Fin K → Pt) :
      (⟨e, N, fun i => ls (Fin.cast hh i), fun i => xs (Fin.cast hh i)⟩ : Item5RemainderSlot) =
        ⟨e, K, ls, xs⟩ := by
    subst K
    rfl
  have hl : (fun k => (item5PositiveUnaryComplete d l x ((d.datum.family.words 0).get k)).1) =
      (fun k => l (Fin.cast (d.datum.length 0) k)) :=
    funext fun k => congrArg Prod.fst (hSlot k)
  have hx : (fun k => (item5PositiveUnaryComplete d l x ((d.datum.family.words 0).get k)).2) =
      (fun k => x (Fin.cast (d.datum.length 0) k)) :=
    funext fun k => congrArg Prod.snd (hSlot k)
  exact (congrArg₂ (Item5RemainderSlot.mk e _) hl hx).trans
    (castSlot (d.datum.length 0) l x)

end TiltedIsing.Impl.RG.Packet3
