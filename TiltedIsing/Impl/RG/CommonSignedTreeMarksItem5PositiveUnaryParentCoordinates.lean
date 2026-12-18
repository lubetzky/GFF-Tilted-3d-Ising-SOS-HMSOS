-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCoordinatesRoundTrip

/-! # Recover the parent of an inherited unary occurrence -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3.Item5RelativeSourceSlot

variable {m n : ℕ}

/-- Read the parent query from the original ordered fields of a unary
child and undo the exterior permutation. -/
noncomputable def unaryOutput (d : JetKernelOneStepCanonicalSelfIndex)
    (hd : d.datum.external = n + 2) (π : Equiv.Perm (Fin (n + 2)))
    (p : Item5SourcePlacement (d.1 + 2) m 0) (l : Fin (d.1 + 2) → JetLeg) :
    Item5RelativeSourceSlot m :=
  let ret := item5PositiveUnaryRetained d l p.1
  let fields := ret ∘ Fin.cast hd.symm ∘ π.symm
  ⟨n, (Prod.snd ∘ fields, p.2), Prod.fst ∘ fields⟩

/-- The parent query recovered from an allocated unary input has the
original field order, with the same relative source word. -/
theorem unaryOutput_unaryInput (r : Item5RelativeSourceSlot m)
    (d : JetKernelOneStepCanonicalSelfIndex) (hd : d.datum.external = r.1 + 2)
    (π : Equiv.Perm (Fin (r.1 + 2)))
    (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt) :
    let i := r.unaryInput d hd π z
    unaryOutput d hd π i.2.1 i.2.2 = r := by
  intro i
  let ret := item5PositiveUnaryRetained d i.2.2 i.2.1.1
  let original := fun j => (r.2.2 j, r.2.1.1 j)
  have hret : ret = original ∘ π ∘ Fin.cast hd :=
    r.unaryInput_retained d hd π z
  have he : ret ∘ Fin.cast hd.symm ∘ π.symm = original := by
    funext j
    change ret (Fin.cast hd.symm (π.symm j)) = original j
    rw [hret]
    change original (π (Fin.cast hd (Fin.cast hd.symm (π.symm j)))) = original j
    rw [show Fin.cast hd (Fin.cast hd.symm (π.symm j)) = π.symm j from Fin.ext rfl,
      Equiv.apply_symm_apply]
  let pack (fields : Fin (r.1 + 2) → JetLeg × Pt) : Item5RelativeSourceSlot m :=
    ⟨r.1, (Prod.snd ∘ fields, r.2.1.2), Prod.fst ∘ fields⟩
  exact congrArg pack he

/-- The recovered parent and contracted centers determine all fields of
the original unary child. -/
theorem unaryInput_unaryOutput (d : JetKernelOneStepCanonicalSelfIndex)
    (hd : d.datum.external = n + 2) (π : Equiv.Perm (Fin (n + 2)))
    (p : Item5SourcePlacement (d.1 + 2) m 0) (l : Fin (d.1 + 2) → JetLeg) :
    let r : Item5RelativeSourceSlot m := ⟨d.1, p, l⟩
    let z := item5PositiveUnaryComplete d l p.1 ∘ Fin.castAdd d.datum.external
    (unaryOutput d hd π p l).unaryInput d hd π z = r := by
  intro r z
  let x := p.1
  let f := item5PositiveUnaryComplete d l x
  let out := unaryOutput d hd π p l
  have hret (i : Fin d.datum.external) :
      (out.2.2 (π (Fin.cast hd i)), out.2.1.1 (π (Fin.cast hd i))) =
        f (Fin.natAdd (d.datum.pairs + d.datum.pairs) i) := by
    have hi : Fin.cast hd.symm (Fin.cast hd i) = i := Fin.ext rfl
    change
      ((item5PositiveUnaryRetained d l x (Fin.cast hd.symm (π.symm (π (Fin.cast hd i))))).1,
       (item5PositiveUnaryRetained d l x (Fin.cast hd.symm (π.symm (π (Fin.cast hd i))))).2) = _
    rw [Equiv.symm_apply_apply, hi] <;> rfl
  let legs (i : Fin d.datum.external) := out.2.2 (π (Fin.cast hd i))
  let sites (i : Fin d.datum.external) := out.2.1.1 (π (Fin.cast hd i))
  have hf : jetKernelOneStepOccurrences z legs sites = f := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [jetKernelOneStepOccurrences, Fin.append_left]
      rfl
    · exact (Fin.append_right z (fun i => (legs i, sites i)) i).trans (hret i)
  have hslot (i : Fin (d.1 + 2)) :
      f ((d.datum.family.words 0).get (Fin.cast (d.datum.length 0).symm i)) = (l i, x i) := by
    let slots := item5UnarySlots d.datum.family
    change f (slots (Fin.cast (d.datum.length 0).symm i)) = _
    unfold f item5PositiveUnaryComplete
    rw [Equiv.symm_apply_apply]
    rw [show Fin.cast (d.datum.length 0) (Fin.cast (d.datum.length 0).symm i) = i from Fin.ext rfl]
  let readSlots (g : Fin (d.datum.pairs + d.datum.pairs + d.datum.external) → JetLeg × Pt)
      (i : Fin (d.1 + 2)) :=
    g ((d.datum.family.words 0).get (Fin.cast (d.datum.length 0).symm i))
  let pack (fields : Fin (d.1 + 2) → JetLeg × Pt) : Item5RelativeSourceSlot m :=
    ⟨d.1, (Prod.snd ∘ fields, p.2), Prod.fst ∘ fields⟩
  change pack (readSlots (jetKernelOneStepOccurrences z legs sites)) = r
  have hfields : readSlots f = fun i => (l i, x i) := funext hslot
  exact (congrArg (pack ∘ readSlots) hf).trans (congrArg pack hfields)

end TiltedIsing.Impl.RG.Packet3.Item5RelativeSourceSlot
