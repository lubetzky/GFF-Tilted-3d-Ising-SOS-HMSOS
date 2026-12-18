-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressFamily
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveCarry
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveSibling
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialWeight

/-! # Cutoff-independent carry and Wick child addresses -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5ChildRequest

/-- Interpret a request in the cutoff-independent earlier families. -/
noncomputable def addressFamily (old new marked : Item5RemainderSlot → Item5AddressFamily) :
    Option ℕ → Item5ChildRequest → Item5AddressFamily
  | some j, .localTerm z => (.single z : Item5AddressFamily).atOrdinaryEndpoint (some j)
  | none, .localTerm z => .single z
  | _, .oldRemainder slot z => .scale z (old slot)
  | _, .newRemainder slot z => .scale z (new slot)
  | _, .markedRemainder slot z => .scale z (marked slot)

@[simp] theorem restrict_addressFamily
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (site : Option ℕ) (request : Item5ChildRequest) (F : Item5Cutoff) :
    (addressFamily old new marked site request).restrict F =
      request.expand (fun s => (old s).restrict F) (fun s => (new s).restrict F)
        (fun s => (marked s).restrict F) := by
  cases site <;> cases request <;> rfl

/-- The position of a request in the ordered list is part of its address. -/
noncomputable def addressList (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (site : Option ℕ) (requests : List Item5ChildRequest) : Item5AddressFamily :=
  .bind (fun _ => Finset.univ : Item5Cutoff → Finset (Fin requests.length))
    fun i => addressFamily old new marked site (requests.get i)

@[simp] theorem restrict_addressList (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (site : Option ℕ) (requests : List Item5ChildRequest) (F : Item5Cutoff) :
    (addressList old new marked site requests).restrict F =
      expandList (fun s => (old s).restrict F) (fun s => (new s).restrict F)
        (fun s => (marked s).restrict F) requests := by
  simp only [addressList, expandList, Item5AddressFamily.restrict_bind, restrict_addressFamily]

end Item5ChildRequest

namespace Item5CarryPart

variable {D : KernelChart} {j : ℕ}

/-- The carry and the prescribed local insertion remain separate. -/
noncomputable def addressFamily (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (slot : Item5RemainderSlot) (earlier : Item5RemainderSlot → Item5AddressFamily) :
    Item5AddressFamily :=
  .bind (fun _ => Finset.univ : Item5Cutoff → Finset Item5CarryPart) fun
    | .inl _ => .scale ((1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2)) (earlier slot)
    | .inr _ =>
      let A := Item5AddressFamily.single ((Item5CenteredState.localState D).prepared H Γ
        slot.word slot.degree slot.legs slot.positions)
      if slot.word = [] ∧ j ≠ 0 then A.atOrdinaryEndpoint (some j) else A

@[simp] theorem restrict_addressFamily (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (slot : Item5RemainderSlot)
    (earlier : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff) :
    (addressFamily (D := D) H Γ slot earlier).restrict F =
      expand (D := D) H Γ slot (fun s => (earlier s).restrict F) := by
  simp only [addressFamily, expand, Item5AddressFamily.restrict_bind]
  congr 1
  funext i
  cases i with
  | inl _ => rfl
  | inr _ =>
    by_cases h : slot.word = [] ∧ j ≠ 0
    · rw [if_pos h]
      rfl
    · rw [if_neg h]
      rfl

end Item5CarryPart

namespace Item5CarryMark

variable {D : KernelChart} {j : ℕ}

/-- The inherited, ratio and local carry marks keep their original labels. -/
noncomputable def addressFamily (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (slot : Item5RemainderSlot) (old marked : Item5RemainderSlot → Item5AddressFamily) :
    Item5AddressFamily :=
  .bind (fun _ => Finset.univ : Item5Cutoff → Finset (Item5CarryMark slot)) fun
    | .inl _ => .scale ((1 + KernelChart.z H')⁻¹ ^ (slot.degree / 2)) (marked slot)
    | .inr (.inl i) =>
      .scale (item5ProductMark (fun _ => (1 + KernelChart.z H)⁻¹)
        (fun _ => (1 + KernelChart.z H')⁻¹) i) (old slot)
    | .inr (.inr _) =>
      let L := Item5CenteredState.localState D
      .single (L.prepared H' Γ' slot.word slot.degree slot.legs slot.positions -
        L.prepared H Γ slot.word slot.degree slot.legs slot.positions)

@[simp] theorem restrict_addressFamily (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (slot : Item5RemainderSlot)
    (old marked : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff) :
    (addressFamily (D := D) H H' Γ Γ' slot old marked).restrict F =
      expand (D := D) H H' Γ Γ' slot (fun s => (old s).restrict F)
        (fun s => (marked s).restrict F) := by
  simp only [addressFamily, expand, Item5AddressFamily.restrict_bind]
  congr 1
  funext i
  rcases i with _ | (_ | _) <;> rfl

end Item5CarryMark

section Wick

variable {r q n : ℕ} {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
  {e : SourceWord} {D : KernelChart} {j : ℕ}

/-- The contraction geometry at a complete row, before position summation. -/
def item5WickLinks {q n l : ℕ} (j : ℕ) (c : ContractionHistory q l)
    (x : Fin (q + q + n) → Pt) : List Item5WickLink :=
  List.ofFn fun i => ⟨j, (wickLineSites c x i).1, (wickLineSites c x i).2⟩

/-- A fixed complete Wick label contributes its signed displacement sum
and the product of cutoff-independent child families. -/
noncomputable def Item5CenteredAddress.addressChildren (addr : Item5CenteredAddress a e)
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily) : Item5AddressFamily :=
  let z := jetKernelOneStepOccurrences addr.2.2.1 l x
  .withWickLinks (item5WickLinks j addr.2.1.2.val (Prod.snd ∘ z))
    (.scale (addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x) (.product fun i =>
      let selected : Bool := match addr.2.2.2.2 with
        | .inl k => decide (i = k)
        | .inr _ => false
      let site := if j ≠ 0 ∧ subword e addr.1 i = [] ∧ selected = false then some j else none
      Item5ChildRequest.addressList old new marked site
        (addr.childRequests (D := D) H H' Γ Γ' mask l x i)))

@[simp] theorem Item5CenteredAddress.restrict_addressChildren (addr : Item5CenteredAddress a e)
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff) :
    (addr.addressChildren (D := D) H H' Γ Γ' mask g g' l x old new marked).restrict F =
      addr.expandChildren (D := D) H H' Γ Γ' mask g g' l x
        (fun s => (old s).restrict F) (fun s => (new s).restrict F)
        (fun s => (marked s).restrict F) := by
  simp only [Item5CenteredAddress.addressChildren, Item5CenteredAddress.expandChildren,
    Item5AddressFamily.restrict_withWickLinks, Item5AddressFamily.restrict_scale,
    Item5AddressFamily.restrict_product,
    Item5ChildRequest.restrict_addressList]

/-- The same fixed-address construction for an untouched sibling. -/
noncomputable def Item5CenteredUnmarkedAddress.addressChildren
    (addr : Item5CenteredUnmarkedAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (earlier : Item5RemainderSlot → Item5AddressFamily) : Item5AddressFamily :=
  let z := jetKernelOneStepOccurrences addr.2.2.1 l x
  .withWickLinks (item5WickLinks j addr.2.1.2.val (Prod.snd ∘ z))
    (.scale (addr.wickFactor (D := D) H Γ mask g l x) (.product fun i =>
      let site := if j ≠ 0 ∧ subword e addr.1 i = [] then some j else none
      Item5ChildRequest.addressList earlier (fun _ => .single 0) (fun _ => .single 0) site
        (addr.childRequests (D := D) H Γ mask l x i)))

@[simp] theorem Item5CenteredUnmarkedAddress.restrict_addressChildren
    (addr : Item5CenteredUnmarkedAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (earlier : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff) :
    (addr.addressChildren (D := D) H Γ mask g l x earlier).restrict F =
      addr.expandChildren (D := D) H Γ mask g l x (fun s => (earlier s).restrict F) := by
  simp only [Item5CenteredUnmarkedAddress.addressChildren, Item5CenteredUnmarkedAddress.expandChildren,
    Item5AddressFamily.restrict_withWickLinks, Item5AddressFamily.restrict_scale,
    Item5AddressFamily.restrict_product,
    Item5ChildRequest.restrict_addressList, Item5AddressFamily.restrict_single]

end Wick

end TiltedIsing.Impl.RG.Packet3
