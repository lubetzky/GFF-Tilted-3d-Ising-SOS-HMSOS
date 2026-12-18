-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FieldExteriorTransportComp
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TrimTransportComp

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TrimTransportComp

/-! # Composition of the canonical recursive remainder transports -/

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

private theorem heq_of_unit_types {A B : Type} (hA : A = Unit) (hB : B = Unit)
    (a : A) (b : B) : HEq a b := by
  subst A
  subst B
  exact heq_of_eq (Subsingleton.elim a b)

private theorem markedCarryMk_heq {j : ℕ} (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (A C : Item5RemainderSlot → Item5AddressFamily) {p q : Item5RemainderSlot} (hp : p = q)
    (k : Unit) (v : (C p).Ix) (w : (C q).Ix) (hv : HEq v w) :
    let I q := (Item5CarryMark.addressFamily (D := D) H H' Γ Γ' q A C).Ix
    HEq (⟨.inl k, v⟩ : I p) (⟨.inl k, w⟩ : I q) := by
  subst q
  exact heq_of_eq (Sigma.ext rfl hv)

private theorem ratioCarryMk_heq {j : ℕ} (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (A C : Item5RemainderSlot → Item5AddressFamily) {p q : Item5RemainderSlot} (hp : p = q)
    (k : Fin (p.degree / 2)) (v : (A p).Ix) (w : (A q).Ix) (hv : HEq v w) :
    let I q := (Item5CarryMark.addressFamily (D := D) H H' Γ Γ' q A C).Ix
    let k' : Fin (q.degree / 2) := Fin.cast (congrArg (fun x => x.degree / 2) hp) k
    HEq (⟨.inr (.inl k), v⟩ : I p) (⟨.inr (.inl k'), w⟩ : I q) := by
  subst q
  exact heq_of_eq (Sigma.ext rfl hv)

private theorem localCarryMk_heq {j : ℕ} (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (A C : Item5RemainderSlot → Item5AddressFamily) {p q : Item5RemainderSlot} (hp : p = q)
    (k v : Unit) :
    let I q := (Item5CarryMark.addressFamily (D := D) H H' Γ Γ' q A C).Ix
    HEq (⟨.inr (.inr k), v⟩ : I p) (⟨.inr (.inr k), v⟩ : I q) := by
  subst q
  rfl

private theorem translateField_comp_of_composes (X : Item5PrimitivePrefix D) (j : ℕ) (s t : Pt)
    {A : Item5RemainderSlot → Item5AddressFamily}
    (As : Item5SlotTransport A s) (At : Item5SlotTransport A t)
    (Ast : Item5SlotTransport A (s + t)) (hA : As.Composes At Ast) :
    (translateField X j s As).Composes (translateField X j t At)
      (translateField X j (s + t) Ast) := by
  intro p v
  let H : Hist j := fun i => X.history i.val
  let J (q : Item5RemainderSlot) (k : Bool) :=
    (match k with
    | false => Item5CarryPart.addressFamily (D := D) H (X.source j) q A
    | true => X.addressFieldRows j q A).Ix
  have hJ := congrArg J (p.translateSources_add s t)
  unfold translateField
  dsimp only [id]
  refine @sigmaCongrRight_comp_heq Bool (J p) (J (p.translateSources s))
    (J ((p.translateSources s).translateSources t)) (J (p.translateSources (s + t))) _ _ _ hJ ?_ v
  intro k w
  cases k
  · let I (q : Item5RemainderSlot) (k : Item5CarryPart) :=
      (match k with
      | .inl _ => Item5AddressFamily.scale ((1 + KernelChart.z H)⁻¹ ^ (q.degree / 2)) (A q)
      | .inr _ =>
        let L := Item5AddressFamily.single ((Item5CenteredState.localState D).prepared H (X.source j)
          q.word q.degree q.legs q.positions)
        if q.word = [] ∧ j ≠ 0 then L.atOrdinaryEndpoint (some j) else L).Ix
    have hCarry := congrArg I (p.translateSources_add s t)
    unfold Item5CarryPart.addressFamily
    dsimp only [id]
    refine @sigmaCongrRight_comp_heq _ (I p) (I (p.translateSources s))
      (I ((p.translateSources s).translateSources t)) (I (p.translateSources (s + t))) _ _ _ hCarry ?_ w
    intro k w
    cases k with
    | inl => exact hA p w
    | inr k =>
      have hu (q : Item5RemainderSlot) : I q (.inr k) = Unit := by
        dsimp only [I]
        split <;> rfl
      exact heq_of_unit_types (hu ((p.translateSources s).translateSources t))
        (hu (p.translateSources (s + t))) _ _
  · exact translateFieldRows_comp_of_composes X j s t As At Ast hA p w

private theorem translateFieldChange_comp_of_composes (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (s t : Pt)
    {A B C : Item5RemainderSlot → Item5AddressFamily}
    (As : Item5SlotTransport A s) (At : Item5SlotTransport A t)
    (Ast : Item5SlotTransport A (s + t))
    (Bs : Item5SlotTransport B s) (Bt : Item5SlotTransport B t)
    (Bst : Item5SlotTransport B (s + t))
    (Cs : Item5SlotTransport C s) (Ct : Item5SlotTransport C t)
    (Cst : Item5SlotTransport C (s + t))
    (hA : As.Composes At Ast) (hB : Bs.Composes Bt Bst) (hC : Cs.Composes Ct Cst) :
    (translateFieldChange X Y j s As Bs Cs).Composes (translateFieldChange X Y j t At Bt Ct)
      (translateFieldChange X Y j (s + t) Ast Bst Cst) := by
  intro p v
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  let J (q : Item5RemainderSlot) (k : Bool) :=
    (match k with
    | false => Item5CarryMark.addressFamily (D := D) H H' (X.source j) (Y.source j) q A C
    | true => X.addressFieldMarks Y j q A B C).Ix
  have hJ := congrArg J (p.translateSources_add s t)
  unfold translateFieldChange
  dsimp only [id]
  refine @sigmaCongrRight_comp_heq Bool (J p) (J (p.translateSources s))
    (J ((p.translateSources s).translateSources t)) (J (p.translateSources (s + t))) _ _ _ hJ ?_ v
  intro k w
  cases k
  · rcases w with ⟨k, w⟩
    rcases k with k | (k | k)
    · have hc := markedCarryMk_heq (D := D) H H' (X.source j) (Y.source j)
        A C (p.translateSources_add s t) k _ _ (hC p w)
      exact hc
    · have hc := ratioCarryMk_heq (D := D) H H' (X.source j) (Y.source j)
        A C (p.translateSources_add s t) k _ _ (hA p w)
      exact hc
    · have hc := localCarryMk_heq (D := D) H H' (X.source j) (Y.source j)
        A C (p.translateSources_add s t) k w
      exact hc
  · exact translateFieldMarks_comp_of_composes X Y j s t As At Ast Bs Bt Bst Cs Ct Cst
      hA hB hC p w

/-- Untouched remainder occurrences are transported by addition of the
two shifts at every depth, on the original recursive index types. -/
theorem translateRemainder_comp (X : Item5PrimitivePrefix D) (s t : Pt) (j : ℕ) :
    (X.translateRemainder s j).Composes (X.translateRemainder t j)
      (X.translateRemainder (s + t) j) := by
  induction j with
  | zero =>
    intro p v
    have unique (q : Item5RemainderSlot) : Subsingleton (X.addressRemainder 0 q).Ix := by
      rw [addressRemainder]
      split <;> exact inferInstanceAs (Subsingleton Unit)
    have hp := p.translateSources_add s t
    let I q := (X.addressRemainder 0 q).Ix
    have compare {q r : Item5RemainderSlot} (e : q = r) (a : I q) (b : I r) : HEq a b := by
      subst r
      exact heq_of_eq ((unique q).elim a b)
    exact compare hp _ _
  | succ j ih =>
    intro p v
    exact Item5RemainderSlot.translateTrimAddresses_comp_of_composes D j _ _ _
      (translateField_comp_of_composes X j s t _ _ _ ih) p v

/-- Chronological remainder occurrences use the same additive action,
including both untouched sides of an inherited marked product. -/
theorem translateRemainderChange_comp (X Y : Item5PrimitivePrefix D) (s t : Pt) (j : ℕ) :
    (X.translateRemainderChange Y s j).Composes (X.translateRemainderChange Y t j)
      (X.translateRemainderChange Y (s + t) j) := by
  induction j with
  | zero =>
    intro p v
    exact heq_of_eq (Subsingleton.elim (α := Unit) _ _)
  | succ j ih =>
    intro p v
    exact Item5RemainderSlot.translateTrimAddresses_comp_of_composes D j _ _ _
      (translateFieldChange_comp_of_composes X Y j s t _ _ _ _ _ _ _ _ _
        (X.translateRemainder_comp s t j) (Y.translateRemainder_comp s t j) ih) p v

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
