-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCoordinates

/-! # Recover the original relative exterior probe from the unary input -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3.Item5RelativeSourceSlot

variable {m : ℕ}

private theorem complete_ordered (d : JetKernelOneStepCanonicalSelfIndex)
    (f : Fin (d.datum.pairs + d.datum.pairs + d.datum.external) → JetLeg × Pt) :
    let slot (i : Fin (d.1 + 2)) :=
      f ((d.datum.family.words 0).get (Fin.cast (d.datum.length 0).symm i))
    item5PositiveUnaryComplete d (Prod.fst ∘ slot) (Prod.snd ∘ slot) = f := by
  intro slot
  funext k
  let p := item5UnarySlots d.datum.family
  let i := p.symm k
  have hcast : Fin.cast (d.datum.length 0).symm (Fin.cast (d.datum.length 0) i) = i := Fin.ext rfl
  change f ((d.datum.family.words 0).get
    (Fin.cast (d.datum.length 0).symm (Fin.cast (d.datum.length 0) i))) = f k
  rw [hcast]
  exact congrArg f (p.apply_symm_apply k)

/-- The child coordinates used in the forward estimate reconstruct the
original complete label, in the same ordered Wick coordinates. -/
theorem unaryInput_complete (r : Item5RelativeSourceSlot m)
    (d : JetKernelOneStepCanonicalSelfIndex) (hd : d.datum.external = r.1 + 2)
    (π : Equiv.Perm (Fin (r.1 + 2)))
    (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt) :
    let I := r.unaryInput d hd π z
    let l := r.2.2 ∘ π ∘ Fin.cast hd
    let x := r.2.1.1 ∘ π ∘ Fin.cast hd
    item5PositiveUnaryComplete d I.2.2 I.2.1.1 = jetKernelOneStepOccurrences z l x := by
  intro I l x
  exact complete_ordered d (jetKernelOneStepOccurrences z l x)

/-- The original retained fields after the exterior permutation are
the retained part of the recovered unary input. -/
theorem unaryInput_retained (r : Item5RelativeSourceSlot m)
    (d : JetKernelOneStepCanonicalSelfIndex) (hd : d.datum.external = r.1 + 2)
    (π : Equiv.Perm (Fin (r.1 + 2)))
    (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt) :
    let I := r.unaryInput d hd π z
    let l := r.2.2 ∘ π ∘ Fin.cast hd
    let x := r.2.1.1 ∘ π ∘ Fin.cast hd
    item5PositiveUnaryRetained d I.2.2 I.2.1.1 = fun i => (l i, x i) := by
  intro I l x
  let f (g : Fin (d.datum.pairs + d.datum.pairs + d.datum.external) → JetLeg × Pt) :=
    g ∘ Fin.natAdd (d.datum.pairs + d.datum.pairs)
  refine (congrArg f (r.unaryInput_complete d hd π z)).trans ?_
  funext i
  change Fin.append z (fun k => (l k, x k)) (Fin.natAdd _ i) = _
  exact Fin.append_right _ _ _

/-- Restoring the source anchor translates the whole recovered Wick
word, with the same field and color labels. -/
theorem unaryInput_complete_atAnchor (r : Item5RelativeSourceSlot m)
    (d : JetKernelOneStepCanonicalSelfIndex) (hd : d.datum.external = r.1 + 2)
    (π : Equiv.Perm (Fin (r.1 + 2))) (u : Pt)
    (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt) :
    let I := r.unaryInput d hd π z
    let l := r.2.2 ∘ π ∘ Fin.cast hd
    let x := r.2.1.1 ∘ π ∘ Fin.cast hd
    item5PositiveUnaryComplete d (I.atAnchor u).legs (I.atAnchor u).positions =
      jetKernelOneStepOccurrences (item5TranslateCenters _ u z) l (fun k => x k + u) := by
  intro I l x
  have hx : (I.atAnchor u).positions = fun k => I.2.1.1 k + u := by
    funext k
    change I.2.1.1 k + (u - 0) = _
    rw [sub_zero]
  let move (f : Fin (d.datum.pairs + d.datum.pairs + d.datum.external) → JetLeg × Pt) :=
    item5TranslateCenters _ u f
  calc
    _ = item5PositiveUnaryComplete d I.2.2 (fun k => I.2.1.1 k + u) :=
      congrArg (item5PositiveUnaryComplete d I.2.2) hx
    _ = move (item5PositiveUnaryComplete d I.2.2 I.2.1.1) :=
      item5PositiveUnaryComplete_translate d I.2.2 I.2.1.1 u
    _ = move (jetKernelOneStepOccurrences z l x) :=
      congrArg move (r.unaryInput_complete d hd π z)
    _ = _ := (item5_occurrences_translate z l x u).symm

end TiltedIsing.Impl.RG.Packet3.Item5RelativeSourceSlot
