-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5NestedChildren

/-! # Nested cutoff selection on a single centered field row -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Item5AddressFamily

variable {D : KernelChart}

theorem Item5CarryPart.nested_addressFamily {j : ℕ} (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (s : Item5RemainderSlot)
    {earlier : Item5RemainderSlot → Item5AddressFamily} (he : ∀ s, (earlier s).Nested) :
    (addressFamily (D := D) H Γ s earlier).Nested := by
  unfold addressFamily
  apply nested_bind _ _ (fun _ _ _ => Finset.Subset.rfl)
  intro i
  cases i
  · exact (he s).scale _
  · by_cases h : s.word = [] ∧ j ≠ 0
    · rw [if_pos h]
      exact (nested_single _).atOrdinaryEndpoint _
    · rw [if_neg h]
      exact nested_single _

theorem Item5CarryMark.nested_addressFamily {j : ℕ} (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (s : Item5RemainderSlot)
    {old marked : Item5RemainderSlot → Item5AddressFamily}
    (ho : ∀ s, (old s).Nested) (hm : ∀ s, (marked s).Nested) :
    (addressFamily (D := D) H H' Γ Γ' s old marked).Nested := by
  unfold addressFamily
  apply nested_bind _ _ (fun _ _ _ => Finset.Subset.rfl)
  rintro (_ | (_ | _))
  · exact (hm s).scale _
  · exact (ho s).scale _
  · exact nested_single _

namespace Item5PrimitivePrefix

theorem nested_addressFieldRows (X : Item5PrimitivePrefix D) (j : ℕ) (s : Item5RemainderSlot)
    {earlier : Item5RemainderSlot → Item5AddressFamily} (he : ∀ s, (earlier s).Nested) :
    (X.addressFieldRows j s earlier).Nested := by
  unfold addressFieldRows
  refine nested_bind _ _ (fun _ _ _ => Finset.Subset.rfl) fun π => Nested.scale ?_ _
  refine nested_bind _ _ (fun _ _ h => Item5UnmarkedFieldAddress.window_subset (h.1 j) D j _) ?_
  intro i
  exact i.2.nested_addressChildren (D := D) _ _ _ _ _ _ he

theorem nested_addressFieldMarks (X Y : Item5PrimitivePrefix D) (j : ℕ) (s : Item5RemainderSlot)
    {old new marked : Item5RemainderSlot → Item5AddressFamily}
    (ho : ∀ s, (old s).Nested) (hn : ∀ s, (new s).Nested) (hm : ∀ s, (marked s).Nested) :
    (X.addressFieldMarks Y j s old new marked).Nested := by
  unfold addressFieldMarks
  refine nested_bind _ _ (fun _ _ _ => Finset.Subset.rfl) fun π => Nested.scale ?_ _
  refine nested_bind _ _ (fun _ _ h => Item5FieldRootAddress.window_subset (h.1 j) D j _) ?_
  intro i
  exact i.2.nested_addressChildren (D := D) _ _ _ _ _ _ _ _ _ ho hn hm

/-- A finite field cutoff keeps every previously selected whole child
and every complete centered displacement fibre. -/
theorem nested_addressField (X : Item5PrimitivePrefix D) (j : ℕ) (s : Item5RemainderSlot)
    {earlier : Item5RemainderSlot → Item5AddressFamily} (he : ∀ s, (earlier s).Nested) :
    (X.addressField j s earlier).Nested := by
  unfold addressField
  apply nested_bind _ _ (fun _ _ _ => Finset.Subset.rfl)
  intro b
  cases b
  · exact Item5CarryPart.nested_addressFamily _ _ _ he
  · exact X.nested_addressFieldRows j s he

/-- A marked finite field row keeps the same selected birth,
carry and sibling addresses under enlargement. -/
theorem nested_addressFieldChange (X Y : Item5PrimitivePrefix D) (j : ℕ) (s : Item5RemainderSlot)
    {old new marked : Item5RemainderSlot → Item5AddressFamily}
    (ho : ∀ s, (old s).Nested) (hn : ∀ s, (new s).Nested) (hm : ∀ s, (marked s).Nested) :
    (X.addressFieldChange Y j s old new marked).Nested := by
  unfold addressFieldChange
  apply nested_bind _ _ (fun _ _ _ => Finset.Subset.rfl)
  intro b
  cases b
  · exact Item5CarryMark.nested_addressFamily _ _ _ _ _ ho hm
  · exact X.nested_addressFieldMarks Y j s ho hn hm

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
