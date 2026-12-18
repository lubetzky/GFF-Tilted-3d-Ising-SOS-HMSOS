-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestCurrent

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedBranchRequests

/-! # Translation of the local and recursive requests of an untouched child -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5ChildRequest

open Item5RemainderSlot (trimOccurrenceMass)

/-- The chronological side of an untouched child's recursive request. -/
abbrev siblingSide (old new : Item5RemainderSlot → Item5AddressFamily) (useNew : Bool) :=
  if useNew then new else old

/-- The original ordered requests of an untouched child. -/
abbrev siblingRequests (useNew : Bool) (s : Item5RemainderSlot) (localValue factor : ℂ) :
    List Item5ChildRequest :=
  [.localTerm localValue, if useNew then .newRemainder s factor else .oldRemainder s factor]

private def splitTwo (B : Fin 2 → Type) : B 0 ⊕ B 1 ≃ (Σ k, B k) where
  toFun := Sum.elim (fun i => ⟨0, i⟩) (fun i => ⟨1, i⟩)
  invFun := fun t => Fin.cases (motive := fun k => B k → _) Sum.inl
    (fun k => (Subsingleton.elim k 0).symm ▸ Sum.inr) t.1 t.2
  left_inv := by rintro (a | a) <;> rfl
  right_inv := by
    rintro ⟨k, a⟩
    refine Fin.cases ?_ ?_ k a
    · intro a
      rfl
    · intro k
      have hk : k = 0 := Subsingleton.elim _ _
      subst k
      intro a
      rfl

/-- Coordinates of the local occurrence and the recursive occurrences in
an untouched child. The chronological side and the site tag are fixed
by the original request list. -/
noncomputable def siblingRequestEquiv (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (site : Option ℕ) (useNew : Bool) (s : Item5RemainderSlot) (L ζ : ℂ) :
    Unit ⊕ (siblingSide old new useNew s).Ix ≃
      (addressList old new marked site (siblingRequests useNew s L ζ)).Ix := by
  let B (site : Option ℕ) (side : Bool) (k : Fin 2) :=
    (addressFamily old new marked site ((siblingRequests side s L ζ).get k)).Ix
  cases useNew with
  | false =>
    cases site with
    | none => exact splitTwo (B none false)
    | some t => exact splitTwo (B (some t) false)
  | true =>
    cases site with
    | none => exact splitTwo (B none true)
    | some t => exact splitTwo (B (some t) true)

/-- The recursive slot transport selected by the chronological side. -/
abbrev siblingSlotTransport {old new : Item5RemainderSlot → Item5AddressFamily} {t : Pt}
    (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t) (side : Bool) :
    Item5SlotTransport (siblingSide old new side) t :=
  match side with | false => ho | true => hn

/-- Moving the ordered requests preserves the local index and applies the
slot transport of the actual chronological side to the recursive index. -/
theorem translateAddressList_siblingRequestEquiv
    {old new marked : Item5RemainderSlot → Item5AddressFamily} {t : Pt}
    (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t)
    (hm : Item5SlotTransport marked t) (site site' : Option ℕ) (useNew : Bool)
    (s : Item5RemainderSlot) (L L' ζ ζ' : ℂ)
    (h : List.Forall₂ (Translated t) (siblingRequests useNew s L ζ)
      (siblingRequests useNew (s.translateSources t) L' ζ')) :
    ∀ v,
      translateAddressList ho hn hm site site' h
        (siblingRequestEquiv old new marked site useNew s L ζ v) =
      siblingRequestEquiv old new marked site' useNew (s.translateSources t) L' ζ'
        (v.map id (siblingSlotTransport ho hn useNew s)) := by
  intro v
  cases useNew <;> cases site <;> cases site' <;> cases v <;> rfl

private theorem localRequestMass (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (site : Option ℕ) (L : ℂ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal)
    (i : (addressFamily old new marked site (.localTerm L)).Ix) :
    trimOccurrenceMass (addressFamily old new marked site (.localTerm L)) F w W i =
      W * (addressFamily old new marked site (.localTerm L)).cutoffMass F w := by
  cases site <;> cases i <;>
    simp [trimOccurrenceMass, addressFamily, Item5AddressFamily.cutoffMass,
      Item5AddressFamily.single, Item5AddressFamily.atOrdinaryEndpoint] <;>
    exact ite_eq_left (Finset.mem_univ (α := Unit) ())

/-- With its original cutoff and weight, each untouched request reads
just the appropriate local value or the scaled predecessor occurrence. -/
theorem trimOccurrenceMass_siblingRequestEquiv
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (site : Option ℕ) (useNew : Bool) (s : Item5RemainderSlot) (L ζ : ℂ)
    (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal)
    (v : Unit ⊕ (siblingSide old new useNew s).Ix) :
    trimOccurrenceMass (addressList old new marked site (siblingRequests useNew s L ζ)) F w W
        (siblingRequestEquiv old new marked site useNew s L ζ v) =
      v.elim (fun _ => W * (addressFamily old new marked site (.localTerm L)).cutoffMass F w)
        (fun i => ‖ζ‖ₑ * trimOccurrenceMass (siblingSide old new useNew s) F w W i) := by
  cases site with
  | none =>
    cases useNew <;> cases v with
    | inl a =>
      exact (Item5CenteredAddress.bindUniv_occurrenceMass _ F w W _).trans
        (localRequestMass old new marked none L F w W a)
    | inr a =>
      exact (Item5CenteredAddress.bindUniv_occurrenceMass _ F w W _).trans
        (Item5CenteredAddress.scale_occurrenceMass _ ζ F w W a)
  | some t =>
    cases useNew <;> cases v with
    | inl a =>
      exact (Item5CenteredAddress.bindUniv_occurrenceMass _ F w W _).trans
        (localRequestMass old new marked (some t) L F w W a)
    | inr a =>
      exact (Item5CenteredAddress.bindUniv_occurrenceMass _ F w W _).trans
        (Item5CenteredAddress.scale_occurrenceMass _ ζ F w W a)

/-- Reindex a sibling table given its local and recursive request. -/
noncomputable def siblingTableEquiv
    (old new marked : Item5RemainderSlot → Item5AddressFamily) (site : Option ℕ)
    (side : Bool) (s : Item5RemainderSlot) (L ζ : ℂ)
    {R : Option ℕ × List Item5ChildRequest}
    (h : R = (site, siblingRequests side s L ζ)) :
    Unit ⊕ (siblingSide old new side s).Ix ≃ (addressList old new marked R.1 R.2).Ix :=
  (siblingRequestEquiv old new marked site side s L ζ).trans
    (Equiv.cast (congrArg (fun p => (addressList old new marked p.1 p.2).Ix) h.symm))

/-- The table reindexing preserves each occurrence mass, with its
actual local tag or recursive slot. -/
theorem trimOccurrenceMass_siblingTableEquiv
    (old new marked : Item5RemainderSlot → Item5AddressFamily) (site : Option ℕ)
    (side : Bool) (s : Item5RemainderSlot) (L ζ : ℂ)
    {R : Option ℕ × List Item5ChildRequest}
    (h : R = (site, siblingRequests side s L ζ))
    (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal)
    (v : Unit ⊕ (siblingSide old new side s).Ix) :
    trimOccurrenceMass (addressList old new marked R.1 R.2) F w W
        (siblingTableEquiv old new marked site side s L ζ h v) =
      v.elim (fun _ => W * (addressFamily old new marked site (.localTerm L)).cutoffMass F w)
        (fun i => ‖ζ‖ₑ * trimOccurrenceMass (siblingSide old new side s) F w W i) := by
  subst R
  exact trimOccurrenceMass_siblingRequestEquiv old new marked site side s L ζ F w W v

/-- A transported table keeps the local occurrence and the recursive
occurrence selected by its own slot transport. -/
theorem translateAddressList_siblingTableEquiv
    {old new marked : Item5RemainderSlot → Item5AddressFamily} {t : Pt}
    (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t)
    (hm : Item5SlotTransport marked t) (site site' : Option ℕ) (side : Bool)
    {s s' : Item5RemainderSlot} (hslot : s.translateSources t = s')
    (L L' ζ ζ' : ℂ) {R R' : Option ℕ × List Item5ChildRequest}
    (h : R = (site, siblingRequests side s L ζ))
    (h' : R' = (site', siblingRequests side s' L' ζ'))
    (ht : List.Forall₂ (Translated t) R.2 R'.2)
    {I : Type} (e : I → (siblingSide old new side s).Ix)
    (e' : I → (siblingSide old new side s').Ix)
    (he : ∀ i, HEq (siblingSlotTransport ho hn side s (e i)) (e' i))
    (i : Unit ⊕ I) :
    translateAddressList ho hn hm R.1 R'.1 ht (siblingTableEquiv old new marked site side s L ζ h
      (i.map id e)) = siblingTableEquiv old new marked site' side s' L' ζ' h' (i.map id e') := by
  subst s'
  subst R
  subst R'
  have hv : (i.map id e).map id (siblingSlotTransport ho hn side s) = i.map id e' := by
    cases i with
    | inl => rfl
    | inr i => exact congrArg Sum.inr (eq_of_heq (he i))
  exact (translateAddressList_siblingRequestEquiv ho hn hm site site' side s L L' ζ ζ' ht
    (i.map id e)).trans (congrArg (siblingRequestEquiv old new marked site' side
      (s.translateSources t) L' ζ') hv)

end TiltedIsing.Impl.RG.Packet3.Item5ChildRequest
