-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressChildren
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursivePrefix
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5EndpointTree

/-! # Cutoff-independent addresses in the simultaneous ordinary and source prefix -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- Expand the unchanged field at its original exterior, Wick and child slots. -/
noncomputable def addressFieldRows (B : Item5PrimitivePrefix D)
    (j : ℕ) (s : Item5RemainderSlot) (earlier : Item5RemainderSlot → Item5AddressFamily) :
    Item5AddressFamily :=
  let H : Hist j := fun i => B.history i.val
  .bind (fun _ => Finset.univ) fun π =>
    let p := s.exteriorProbe D π
    .scale p.weight (.bind (fun F => Item5UnmarkedFieldAddress.window (e := p.slot.word)
      D j (F.1.lattice j) p.slot.positions) fun i =>
        i.2.addressChildren (D := D) H (B.source j) i.1.datum.mask (B.paired j).value
          (fun l => p.slot.legs (Fin.cast i.1.external_eq l))
          (fun l => p.slot.positions (Fin.cast i.1.external_eq l)) earlier)

@[simp] theorem restrict_addressFieldRows (B : Item5PrimitivePrefix D)
    (j : ℕ) (s : Item5RemainderSlot) (earlier : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) :
    (B.addressFieldRows j s earlier).restrict F =
      B.expandFieldRows F.1 j s (fun t => (earlier t).restrict F) := by
  simp only [addressFieldRows, expandFieldRows, Item5AddressFamily.restrict_bind,
    Item5AddressFamily.restrict_scale, Item5CenteredUnmarkedAddress.restrict_addressChildren]

/-- The marked field addresses use the two adjacent chronological prefixes. -/
noncomputable def addressFieldMarks (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (s : Item5RemainderSlot) (old new marked : Item5RemainderSlot → Item5AddressFamily) :
    Item5AddressFamily :=
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  .bind (fun _ => Finset.univ) fun π =>
    let p := s.exteriorProbe D π
    .scale p.weight (.bind (fun F => Item5FieldRootAddress.window (e := p.slot.word)
      D j (F.1.lattice j) p.slot.positions) fun i =>
        i.2.addressChildren (D := D) H H' (X.source j) (Y.source j) i.1.datum.mask
          (X.paired j).value (Y.paired j).value
          (fun l => p.slot.legs (Fin.cast i.1.external_eq l))
          (fun l => p.slot.positions (Fin.cast i.1.external_eq l)) old new marked)

@[simp] theorem restrict_addressFieldMarks (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (s : Item5RemainderSlot) (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) :
    (X.addressFieldMarks Y j s old new marked).restrict F =
      X.expandFieldMarks Y F.1 j s (fun t => (old t).restrict F)
        (fun t => (new t).restrict F) (fun t => (marked t).restrict F) := by
  simp only [addressFieldMarks, expandFieldMarks, Item5AddressFamily.restrict_bind,
    Item5AddressFamily.restrict_scale, Item5CenteredAddress.restrict_addressChildren]

/-- Keep the identity carry distinct from the complete Wick row. -/
noncomputable def addressField (B : Item5PrimitivePrefix D) (j : ℕ) (s : Item5RemainderSlot)
    (earlier : Item5RemainderSlot → Item5AddressFamily) : Item5AddressFamily :=
  .bind (fun _ => Finset.univ : Item5Cutoff → Finset Bool) fun
    | false => Item5CarryPart.addressFamily (D := D) (fun i : Fin (j + 1) => B.history i.val)
        (B.source j) s earlier
    | true => B.addressFieldRows j s earlier

@[simp] theorem restrict_addressField (B : Item5PrimitivePrefix D) (j : ℕ) (s : Item5RemainderSlot)
    (earlier : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff) :
    (B.addressField j s earlier).restrict F =
      B.expandField F.1 j s (fun t => (earlier t).restrict F) := by
  simp only [addressField, expandField, Item5AddressFamily.restrict_bind]
  congr 1
  funext i
  cases i
  · exact Item5CarryPart.restrict_addressFamily ..
  · exact B.restrict_addressFieldRows j s earlier F

/-- The selected change has the corresponding marked carry and Wick labels. -/
noncomputable def addressFieldChange (X Y : Item5PrimitivePrefix D) (j : ℕ) (s : Item5RemainderSlot)
    (old new marked : Item5RemainderSlot → Item5AddressFamily) : Item5AddressFamily :=
  .bind (fun _ => Finset.univ : Item5Cutoff → Finset Bool) fun
    | false => Item5CarryMark.addressFamily (D := D) (fun i : Fin (j + 1) => X.history i.val)
        (fun i => Y.history i.val) (X.source j) (Y.source j) s old marked
    | true => X.addressFieldMarks Y j s old new marked

@[simp] theorem restrict_addressFieldChange (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (s : Item5RemainderSlot) (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) :
    (X.addressFieldChange Y j s old new marked).restrict F =
      X.expandFieldChange Y F.1 j s (fun t => (old t).restrict F)
        (fun t => (new t).restrict F) (fun t => (marked t).restrict F) := by
  simp only [addressFieldChange, expandFieldChange, Item5AddressFamily.restrict_bind]
  congr 1
  funext i
  cases i
  · exact Item5CarryMark.restrict_addressFamily ..
  · exact X.restrict_addressFieldMarks Y j s old new marked F

/-- Each probe uses the fixed column of the shared sampler. Only the
selection of those columns uses the cutoff. -/
noncomputable def addressRemainder (B : Item5PrimitivePrefix D) :
    ℕ → Item5RemainderSlot → Item5AddressFamily
  | 0, s =>
    let A := (Item5AddressFamily.single (s.read ⟨B.ordinary, B.initial⟩)).withEndpointLinks
      (s.endpointLinks (infraredScale D.shell 0))
    if s.word = [] then A.atOrdinaryEndpoint none else A
  | j + 1, s =>
    .bind (fun F => s.probeWindow F.1 j) fun i =>
      let p := s.canonicalProbe D j i
      .scale p.weight (B.addressField j p.slot (addressRemainder B j))

@[simp] theorem restrict_addressRemainder (B : Item5PrimitivePrefix D)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) (j : ℕ) (s : Item5RemainderSlot)
    (F : Item5Cutoff) :
    (B.addressRemainder j s).restrict F = B.expandRemainder F.1 hValid j s := by
  induction j generalizing s with
  | zero =>
    by_cases h : s.word = [] <;>
      simp only [addressRemainder, expandRemainder, centeredPrefix, h, ite_true, ite_false,
        Item5AddressFamily.restrict_atOrdinaryEndpoint, Item5AddressFamily.restrict_withEndpointLinks,
        Item5AddressFamily.restrict_single]
  | succ j ih =>
    simp only [addressRemainder, expandRemainder, Item5AddressFamily.restrict_bind,
      Item5AddressFamily.restrict_scale, restrict_addressField, ih]

/-- Descend at the original selected occurrence down to the marked
endpoint difference or to a primitive birth on its actual shell. -/
noncomputable def addressRemainderChange (X Y : Item5PrimitivePrefix D) :
    ℕ → Item5RemainderSlot → Item5AddressFamily
  | 0, s =>
    (Item5AddressFamily.single (s.read ⟨Y.ordinary, Y.initial⟩ -
      s.read ⟨X.ordinary, X.initial⟩)).withEndpointLinks
        (s.endpointLinks (infraredScale D.shell 0))
  | j + 1, s =>
    .bind (fun F => s.probeWindow F.1 j) fun i =>
      let p := s.canonicalProbe D j i
      .scale p.weight (X.addressFieldChange Y j p.slot
        (X.addressRemainder j) (Y.addressRemainder j) (addressRemainderChange X Y j))

@[simp] theorem restrict_addressRemainderChange (X Y : Item5PrimitivePrefix D)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) (j : ℕ) (s : Item5RemainderSlot)
    (F : Item5Cutoff) :
    (X.addressRemainderChange Y j s).restrict F = X.expandRemainderChange Y F.1 hValid j s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    simp only [addressRemainderChange, expandRemainderChange, Item5AddressFamily.restrict_bind,
      Item5AddressFamily.restrict_scale, restrict_addressFieldChange, ih,
      restrict_addressRemainder _ hValid]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
