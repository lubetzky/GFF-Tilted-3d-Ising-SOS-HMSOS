-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TranslateRequests
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveEnvelopeTarget

/-! # Transport of complete inherited and untouched field addresses -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5CenteredAddress

variable {D : KernelChart} {r q n j : ℕ}
  {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}

/-- Transport the product of actual request lists at a marked label. -/
noncomputable def translateChildAddresses (addr : Item5CenteredAddress a e) (t : Pt)
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    {old new marked : Item5RemainderSlot → Item5AddressFamily}
    (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t) (hm : Item5SlotTransport marked t) :
    (addr.addressChildren (D := D) H H' Γ Γ' mask g g' l x old new marked).Ix ≃
      (((translateWord t) addr).addressChildren (D := D) H H' Γ Γ' mask g g' l
        (fun k => x k + t) old new marked).Ix :=
  Equiv.piCongrRight fun i =>
    Item5ChildRequest.translateAddressList ho hn hm _ _
      (addr.childRequests_translateWord (D := D) t H H' Γ Γ' mask l x i)

end Item5CenteredAddress

namespace Item5CenteredUnmarkedAddress

variable {D : KernelChart} {r q n j : ℕ}
  {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}

/-- Transport every untouched child at its translated allocation. -/
noncomputable def translateChildAddresses (addr : Item5CenteredUnmarkedAddress a e) (t : Pt)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    {earlier : Item5RemainderSlot → Item5AddressFamily} (he : Item5SlotTransport earlier t) :
    (addr.addressChildren (D := D) H Γ mask g l x earlier).Ix ≃
      (((translateWord t) addr).addressChildren (D := D) H Γ mask g l
        (fun k => x k + t) earlier).Ix :=
  Equiv.piCongrRight fun i =>
    Item5ChildRequest.translateAddressList he (fun _ => Equiv.refl Unit)
      (fun _ => Equiv.refl Unit) _ _ (addr.childRequests_translateWord (D := D) t H Γ mask l x i)

end Item5CenteredUnmarkedAddress

namespace Item5RemainderSlot

/-- The unchanged ordinary exterior slot is already relative. Its
absolute field position is priced by the exterior scalar. -/
theorem exteriorProbe_slot_translate_empty (D : KernelChart) (s : Item5RemainderSlot)
    (h : s.word = []) (t : Pt) (π : Equiv.Perm (Fin s.degree)) :
    ((s.translateSources t).exteriorProbe D π).slot = (s.exteriorProbe D π).slot := by
  rcases s with ⟨e, n, a, x⟩
  change e = [] at h
  subst e
  cases n with
  | zero =>
    exact congrArg (fun y => (⟨[], 0, a, y⟩ : Item5RemainderSlot)) (Subsingleton.elim _ _)
  | succ n =>
    change (⟨[], n + 1, a ∘ π, fun i => (x (π i) + t) - (x (π 0) + t)⟩ :
      Item5RemainderSlot) = ⟨[], n + 1, a ∘ π, fun i => x (π i) - x (π 0)⟩
    simp only [add_sub_add_right_eq_sub]

/-- Exterior permutation preserves the simultaneous translation of the
relative coordinates of a sourced query. -/
theorem exteriorProbe_slot_translate_pos (D : KernelChart) (s : Item5RemainderSlot)
    (h : s.word ≠ []) (t : Pt) (π : Equiv.Perm (Fin s.degree)) :
    ((s.translateSources t).exteriorProbe D π).slot =
      ((s.exteriorProbe D π).slot).translateSources t := by
  rcases s with ⟨e, n, a, x⟩
  cases e with
  | nil => exact (h rfl).elim
  | cons e es => rfl

end Item5RemainderSlot

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The untouched Wick address at a single exterior probe slot. -/
abbrev fieldRowsIx (B : Item5PrimitivePrefix D) (j : ℕ)
    (earlier : Item5RemainderSlot → Item5AddressFamily) (p : Item5RemainderSlot) :=
  let H : Hist j := fun i => B.history i.val
  Σ i : Item5UnmarkedFieldAddress p.degree p.word,
    (i.2.addressChildren (D := D) H (B.source j) i.1.datum.mask (B.paired j).value
      (fun l => p.legs (Fin.cast i.1.external_eq l))
      (fun l => p.positions (Fin.cast i.1.external_eq l)) earlier).Ix

/-- Translated exterior slots of untouched rows use the same field color
and the translated complete label of that color. -/
noncomputable def translateFieldRowsFiber (B : Item5PrimitivePrefix D)
    (j : ℕ) (t : Pt) (s : Item5RemainderSlot)
    {earlier : Item5RemainderSlot → Item5AddressFamily} (he : Item5SlotTransport earlier t) :
    fieldRowsIx B j earlier s ≃ fieldRowsIx B j earlier (s.translateSources t) :=
  let H : Hist j := fun i => B.history i.val
  Equiv.sigmaCongr (Equiv.sigmaCongrRight fun _ => Item5CenteredUnmarkedAddress.translateWord t)
    fun i => i.2.translateChildAddresses t H (B.source j) i.1.datum.mask (B.paired j).value
      (fun l => s.legs (Fin.cast i.1.external_eq l))
      (fun l => s.positions (Fin.cast i.1.external_eq l)) he

/-- The marked Wick address at a single exterior probe slot. -/
abbrev fieldMarksIx (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (old new marked : Item5RemainderSlot → Item5AddressFamily) (p : Item5RemainderSlot) :=
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  Σ i : Item5FieldRootAddress p.degree p.word,
    (i.2.addressChildren (D := D) H H' (X.source j) (Y.source j) i.1.datum.mask
      (X.paired j).value (Y.paired j).value (fun l => p.legs (Fin.cast i.1.external_eq l))
      (fun l => p.positions (Fin.cast i.1.external_eq l)) old new marked).Ix

/-- The same transport applies to the marked branch and its unary
restriction, since restricting the cutoff does not change address types. -/
noncomputable def translateFieldMarksFiber (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (t : Pt) (s : Item5RemainderSlot)
    {old new marked : Item5RemainderSlot → Item5AddressFamily}
    (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t) (hm : Item5SlotTransport marked t) :
    fieldMarksIx X Y j old new marked s ≃
      fieldMarksIx X Y j old new marked (s.translateSources t) :=
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  Equiv.sigmaCongr (Item5FieldRootAddress.translateEquiv s.word t) fun i =>
    i.2.translateChildAddresses t H H' (X.source j) (Y.source j) i.1.datum.mask
      (X.paired j).value (Y.paired j).value (fun l => s.legs (Fin.cast i.1.external_eq l))
      (fun l => s.positions (Fin.cast i.1.external_eq l)) ho hn hm

/-- Transport the exterior slots first and then the unchanged Wick rows. -/
noncomputable def translateFieldRows (B : Item5PrimitivePrefix D) (j : ℕ) (t : Pt)
    {earlier : Item5RemainderSlot → Item5AddressFamily} (he : Item5SlotTransport earlier t) :
    Item5SlotTransport (fun s => B.addressFieldRows j s earlier) t := by
  intro s
  unfold addressFieldRows
  refine Equiv.sigmaCongrRight fun π => ?_
  by_cases h : s.word = []
  · exact Equiv.cast
      (congrArg (fieldRowsIx B j earlier) (s.exteriorProbe_slot_translate_empty D h t π).symm)
  · exact (translateFieldRowsFiber B j t (s.exteriorProbe D π).slot he).trans
      (Equiv.cast (congrArg (fieldRowsIx B j earlier)
        (s.exteriorProbe_slot_translate_pos D h t π).symm))

/-- Transport marked field rows while preserving the distinguished child
or covariance occurrence. -/
noncomputable def translateFieldMarks (X Y : Item5PrimitivePrefix D) (j : ℕ) (t : Pt)
    {old new marked : Item5RemainderSlot → Item5AddressFamily}
    (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t) (hm : Item5SlotTransport marked t) :
    Item5SlotTransport (fun s => X.addressFieldMarks Y j s old new marked) t := by
  intro s
  unfold addressFieldMarks
  refine Equiv.sigmaCongrRight fun π => ?_
  by_cases h : s.word = []
  · exact Equiv.cast
      (congrArg (fieldMarksIx X Y j old new marked) (s.exteriorProbe_slot_translate_empty D h t π).symm)
  · exact (translateFieldMarksFiber X Y j t (s.exteriorProbe D π).slot ho hn hm).trans
      (Equiv.cast (congrArg (fieldMarksIx X Y j old new marked)
        (s.exteriorProbe_slot_translate_pos D h t π).symm))

/-- Transport the untouched carry and Wick summands independently. -/
noncomputable def translateField (B : Item5PrimitivePrefix D) (j : ℕ) (t : Pt)
    {earlier : Item5RemainderSlot → Item5AddressFamily} (he : Item5SlotTransport earlier t) :
    Item5SlotTransport (fun s => B.addressField j s earlier) t := by
  intro s
  unfold addressField
  refine Equiv.sigmaCongrRight fun c => ?_
  cases c
  · unfold Item5CarryPart.addressFamily
    refine Equiv.sigmaCongrRight fun k => ?_
    cases k
    · exact he s
    · split <;> (try split) <;> exact Equiv.refl Unit
  · exact B.translateFieldRows j t he s

/-- Transport each marked carry request by its original occurrence type. -/
noncomputable def translateFieldChange (X Y : Item5PrimitivePrefix D) (j : ℕ) (t : Pt)
    {old new marked : Item5RemainderSlot → Item5AddressFamily}
    (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t) (hm : Item5SlotTransport marked t) :
    Item5SlotTransport (fun s => X.addressFieldChange Y j s old new marked) t := by
  intro s
  unfold addressFieldChange
  refine Equiv.sigmaCongrRight fun c => ?_
  cases c
  · unfold Item5CarryMark.addressFamily
    refine Equiv.sigmaCongrRight fun k => ?_
    rcases k with _ | (_ | _)
    · exact hm s
    · exact ho s
    · exact Equiv.refl Unit
  · exact X.translateFieldMarks Y j t ho hn hm s

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
