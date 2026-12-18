-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryExteriorOccurrence

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFieldRecenter

/-! # Ordinary carry and Wick occurrence masses under translation -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart}

private theorem trimOccurrenceMass_single_eq (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (z : ℂ) (tag : Option ℕ) :
    let A : Item5AddressFamily := match tag with
      | none => .single z
      | some j => (.single z : Item5AddressFamily).atOrdinaryEndpoint (some j)
    ∀ i : A.Ix, trimOccurrenceMass A F w W i =
      W * (‖z‖ₑ * w (tag.elim [] (fun j => [some j])) [] []) := by
  cases tag <;> intro A i <;> cases i <;> exact ite_eq_left (Finset.mem_univ (α := Unit) ())

private theorem translateFieldRows_ordinary_mass (X : Item5PrimitivePrefix D) (j : ℕ) (t : Pt)
    (A : Item5RemainderSlot → Item5AddressFamily) (T : Item5SlotTransport A t)
    (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) {n : ℕ} (l : Fin n → JetLeg) (x : Fin n → Pt)
    (i : (X.addressFieldRows j ⟨[], n, l, x⟩ A).Ix) :
    let p : Item5RemainderSlot := ⟨[], n, l, x⟩
    trimOccurrenceMass (X.addressFieldRows j (p.translateSources t) A) F w W
      (X.translateFieldRows j t T p i) = trimOccurrenceMass (X.addressFieldRows j p A) F w W i := by
  intro p
  let B (s : Item5RemainderSlot) := Item5AddressFamily.bind
    (fun G => Item5UnmarkedFieldAddress.window (e := s.word) D j (G.1.lattice j) s.positions) fun i =>
      i.2.addressChildren (D := D) (fun k : Fin (j + 1) => X.history k.val) (X.source j)
        i.1.datum.mask (X.paired j).value
        (fun l => s.legs (Fin.cast i.1.external_eq l))
        (fun l => s.positions (Fin.cast i.1.external_eq l)) A
  have h := ordinaryExterior_occurrenceMass_translate D B F w W l x t i
  dsimp only at h
  unfold translateFieldRows
  simp only [id]
  exact h

private theorem translateFieldMarks_ordinary_mass (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (t : Pt) (A B C : Item5RemainderSlot → Item5AddressFamily)
    (TA : Item5SlotTransport A t) (TB : Item5SlotTransport B t)
    (TC : Item5SlotTransport C t) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) {n : ℕ} (l : Fin n → JetLeg) (x : Fin n → Pt)
    (i : (X.addressFieldMarks Y j ⟨[], n, l, x⟩ A B C).Ix) :
    let p : Item5RemainderSlot := ⟨[], n, l, x⟩
    trimOccurrenceMass (X.addressFieldMarks Y j (p.translateSources t) A B C) F w W
      (X.translateFieldMarks Y j t TA TB TC p i) =
      trimOccurrenceMass (X.addressFieldMarks Y j p A B C) F w W i := by
  intro p
  let M (s : Item5RemainderSlot) := Item5AddressFamily.bind
    (fun G => Item5FieldRootAddress.window (e := s.word) D j (G.1.lattice j) s.positions) fun i =>
      i.2.addressChildren (D := D) (fun k : Fin (j + 1) => X.history k.val)
        (fun k : Fin (j + 1) => Y.history k.val) (X.source j) (Y.source j)
        i.1.datum.mask (X.paired j).value (Y.paired j).value
        (fun l => s.legs (Fin.cast i.1.external_eq l))
        (fun l => s.positions (Fin.cast i.1.external_eq l)) A B C
  have h := ordinaryExterior_occurrenceMass_translate D M F w W l x t i
  dsimp only at h
  unfold translateFieldMarks
  simp only [id]
  exact h

private theorem scale_mass_transport {A B : Item5AddressFamily} (ζ : ℂ)
    (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (a : A.Ix) (b : B.Ix)
    (h : trimOccurrenceMass B F w W b = trimOccurrenceMass A F w W a) :
    trimOccurrenceMass (B.scale ζ) F w W b = trimOccurrenceMass (A.scale ζ) F w W a :=
  (Item5CenteredAddress.scale_occurrenceMass B ζ F w W b).trans
    ((congrArg (‖ζ‖ₑ * ·) h).trans (Item5CenteredAddress.scale_occurrenceMass A ζ F w W a).symm)

/-- Recenter each ordinary field occurrence. At a carry, the transport
preserves the local site tag and applies the predecessor reindexing
only to the recursive request. -/
theorem translateField_ordinary_mass_of_earlier (X : Item5PrimitivePrefix D)
    (j : ℕ) (t : Pt) (A : Item5RemainderSlot → Item5AddressFamily) (T : Item5SlotTransport A t)
    (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) {n : ℕ} (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let p : Item5RemainderSlot := ⟨[], n, l, x⟩
    (∀ i : (A p).Ix, trimOccurrenceMass (A (p.translateSources t)) F w W (T p i) =
      trimOccurrenceMass (A p) F w W i) →
    ∀ i : (X.addressField j p A).Ix,
      trimOccurrenceMass (X.addressField j (p.translateSources t) A) F w W
        (X.translateField j t T p i) = trimOccurrenceMass (X.addressField j p A) F w W i := by
  classical
  intro p hA i
  let H : Hist j := fun i => X.history i.val
  let M (q : Item5RemainderSlot) : Bool → Item5AddressFamily
    | false => Item5CarryPart.addressFamily (D := D) H (X.source j) q A
    | true => X.addressFieldRows j q A
  rcases i with ⟨k, i⟩
  cases k with
  | true =>
    change trimOccurrenceMass (.bind (fun _ => Finset.univ) (M (p.translateSources t))) F w W
        ⟨true, X.translateFieldRows j t T p i⟩ =
      trimOccurrenceMass (.bind (fun _ => Finset.univ) (M p)) F w W ⟨true, i⟩
    rw [Item5CenteredAddress.bindUniv_occurrenceMass, Item5CenteredAddress.bindUniv_occurrenceMass]
    exact X.translateFieldRows_ordinary_mass j t A T F w W l x i
  | false =>
    let E (q : Item5RemainderSlot) : Item5CarryPart → Item5AddressFamily
      | .inl _ => (A q).scale ((1 + KernelChart.z H)⁻¹ ^ (q.degree / 2))
      | .inr _ =>
        let L := Item5AddressFamily.single ((Item5CenteredState.localState D).prepared H (X.source j)
          q.word q.degree q.legs q.positions)
        if q.word = [] ∧ j ≠ 0 then L.atOrdinaryEndpoint (some j) else L
    let e := X.translateField j t T p
    change trimOccurrenceMass (.bind (fun _ => Finset.univ) (M (p.translateSources t))) F w W
        ⟨false, (e ⟨false, i⟩).2⟩ =
      trimOccurrenceMass (.bind (fun _ => Finset.univ) (M p)) F w W ⟨false, i⟩
    rw [Item5CenteredAddress.bindUniv_occurrenceMass, Item5CenteredAddress.bindUniv_occurrenceMass]
    rcases i with ⟨k, i⟩
    cases k with
    | inl a =>
      change trimOccurrenceMass (.bind (fun _ => Finset.univ) (E (p.translateSources t))) F w W
          ⟨.inl a, T p i⟩ =
        trimOccurrenceMass (.bind (fun _ => Finset.univ) (E p)) F w W ⟨.inl a, i⟩
      rw [Item5CenteredAddress.bindUniv_occurrenceMass, Item5CenteredAddress.bindUniv_occurrenceMass]
      exact scale_mass_transport (A := A p) (B := A (p.translateSources t))
        ((1 + KernelChart.z H)⁻¹ ^ (n / 2)) F w W i (T p i) (hA i)
    | inr a =>
      let K := D.input H ((Item5CenteredState.localState D).ordinaryInput H)
      let v := K.value n l x
      let v' := K.value n l (fun k => x k + t)
      let tag := if j = 0 then none else some j
      have h (z : ℂ) (q : Item5RemainderSlot) (hq : q.word = []) (hz :
          (Item5CenteredState.localState D).prepared H (X.source j) q.word q.degree q.legs q.positions = z) :
          E q (.inr a) = match tag with
          | none => .single z
          | some j => (.single z : Item5AddressFamily).atOrdinaryEndpoint (some j) := by
        dsimp only [E]
        rw [hz]
        by_cases hj : j = 0 <;> simp only [tag, hq, hj, true_and, ne_eq, not_true_eq_false, not_false_eq_true,
          ite_true, ite_false]
      have hsrc := h v p rfl rfl
      have hdst := h v' (p.translateSources t) rfl rfl
      let dst : Σ k : Item5CarryPart, (E (p.translateSources t) k).Ix :=
        (e ⟨false, ⟨.inr a, i⟩⟩).2
      have hd : dst.1 = .inr a := rfl
      change trimOccurrenceMass (.bind (fun _ => Finset.univ) (E (p.translateSources t))) F w W dst =
        trimOccurrenceMass (.bind (fun _ => Finset.univ) (E p)) F w W ⟨.inr a, i⟩
      have hl := Item5CenteredAddress.bindUniv_occurrenceMass (E (p.translateSources t)) F w W dst
      have hr := Item5CenteredAddress.bindUniv_occurrenceMass (E p) F w W ⟨.inr a, i⟩
      have hdst' := (congrArg (E (p.translateSources t)) hd).trans hdst
      refine hl.trans ((Item5CenteredAddress.occurrenceMass_cast hdst' F w W dst.2).trans ?_)
      refine (trimOccurrenceMass_single_eq F w W v' tag _).trans ?_
      refine Eq.trans ?_ (hr.trans ((Item5CenteredAddress.occurrenceMass_cast hsrc F w W i).trans
        (trimOccurrenceMass_single_eq F w W v tag _))).symm
      exact congrArg (fun z => W * (z * w (tag.elim [] (fun j => [some j])) [] []))
        (item5_ordinaryEnorm_translate K n l x t)

/-- Recenter each ordinary marked occurrence, including the original
ratio mark and the complete signed local difference. -/
theorem translateFieldChange_ordinary_mass_of_earlier (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (t : Pt) (A B C : Item5RemainderSlot → Item5AddressFamily)
    (TA : Item5SlotTransport A t) (TB : Item5SlotTransport B t) (TC : Item5SlotTransport C t)
    (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) {n : ℕ} (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let p : Item5RemainderSlot := ⟨[], n, l, x⟩
    (∀ i : (A p).Ix, trimOccurrenceMass (A (p.translateSources t)) F w W (TA p i) =
      trimOccurrenceMass (A p) F w W i) →
    (∀ i : (C p).Ix, trimOccurrenceMass (C (p.translateSources t)) F w W (TC p i) =
      trimOccurrenceMass (C p) F w W i) →
    ∀ i : (X.addressFieldChange Y j p A B C).Ix,
      trimOccurrenceMass (X.addressFieldChange Y j (p.translateSources t) A B C) F w W
        (X.translateFieldChange Y j t TA TB TC p i) =
      trimOccurrenceMass (X.addressFieldChange Y j p A B C) F w W i := by
  classical
  intro p hA hC i
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  let M (q : Item5RemainderSlot) : Bool → Item5AddressFamily
    | false => Item5CarryMark.addressFamily (D := D) H H' (X.source j) (Y.source j) q A C
    | true => X.addressFieldMarks Y j q A B C
  rcases i with ⟨k, i⟩
  cases k with
  | true =>
    change trimOccurrenceMass (.bind (fun _ => Finset.univ) (M (p.translateSources t))) F w W
        ⟨true, X.translateFieldMarks Y j t TA TB TC p i⟩ =
      trimOccurrenceMass (.bind (fun _ => Finset.univ) (M p)) F w W ⟨true, i⟩
    rw [Item5CenteredAddress.bindUniv_occurrenceMass, Item5CenteredAddress.bindUniv_occurrenceMass]
    exact X.translateFieldMarks_ordinary_mass Y j t A B C TA TB TC F w W l x i
  | false =>
    let L := Item5CenteredState.localState D
    let E (q : Item5RemainderSlot) : Item5CarryMark q → Item5AddressFamily
      | .inl _ => (C q).scale ((1 + KernelChart.z H')⁻¹ ^ (q.degree / 2))
      | .inr (.inl i) =>
        (A q).scale (item5ProductMark (fun _ => (1 + KernelChart.z H)⁻¹)
          (fun _ => (1 + KernelChart.z H')⁻¹) i)
      | .inr (.inr _) =>
        .single (L.prepared H' (Y.source j) q.word q.degree q.legs q.positions -
          L.prepared H (X.source j) q.word q.degree q.legs q.positions)
    let e := X.translateFieldChange Y j t TA TB TC p
    change trimOccurrenceMass (.bind (fun _ => Finset.univ) (M (p.translateSources t))) F w W
        ⟨false, (e ⟨false, i⟩).2⟩ =
      trimOccurrenceMass (.bind (fun _ => Finset.univ) (M p)) F w W ⟨false, i⟩
    rw [Item5CenteredAddress.bindUniv_occurrenceMass, Item5CenteredAddress.bindUniv_occurrenceMass]
    rcases i with ⟨k, i⟩
    rcases k with k | (k | k)
    · change trimOccurrenceMass (.bind (fun _ => Finset.univ) (E (p.translateSources t))) F w W
          ⟨.inl k, TC p i⟩ =
        trimOccurrenceMass (.bind (fun _ => Finset.univ) (E p)) F w W ⟨.inl k, i⟩
      rw [Item5CenteredAddress.bindUniv_occurrenceMass, Item5CenteredAddress.bindUniv_occurrenceMass]
      exact scale_mass_transport (A := C p) (B := C (p.translateSources t))
        ((1 + KernelChart.z H')⁻¹ ^ (n / 2)) F w W i (TC p i) (hC i)
    · change trimOccurrenceMass (.bind (fun _ => Finset.univ) (E (p.translateSources t))) F w W
          ⟨.inr (.inl k), TA p i⟩ =
        trimOccurrenceMass (.bind (fun _ => Finset.univ) (E p)) F w W ⟨.inr (.inl k), i⟩
      rw [Item5CenteredAddress.bindUniv_occurrenceMass, Item5CenteredAddress.bindUniv_occurrenceMass]
      exact scale_mass_transport (A := A p) (B := A (p.translateSources t))
        (item5ProductMark (fun _ => (1 + KernelChart.z H)⁻¹)
        (fun _ => (1 + KernelChart.z H')⁻¹) k) F w W i (TA p i) (hA i)
    · let v (y : Fin n → Pt) :=
        L.prepared H' (Y.source j) [] n l y - L.prepared H (X.source j) [] n l y
      let K := (D.input H' (L.ordinaryInput H')).add ((D.input H (L.ordinaryInput H)).smul (-1))
      change trimOccurrenceMass (.bind (fun _ => Finset.univ) (E (p.translateSources t))) F w W
          ⟨.inr (.inr k), i⟩ =
        trimOccurrenceMass (.bind (fun _ => Finset.univ) (E p)) F w W ⟨.inr (.inr k), i⟩
      rw [Item5CenteredAddress.bindUniv_occurrenceMass, Item5CenteredAddress.bindUniv_occurrenceMass]
      change trimOccurrenceMass (.single (v (fun k => x k + t))) F w W i =
        trimOccurrenceMass (.single (v x)) F w W i
      refine (trimOccurrenceMass_single_eq F w W (v (fun k => x k + t)) none i).trans
        (Eq.trans ?_ (trimOccurrenceMass_single_eq F w W (v x) none i).symm)
      have hm : ‖v (fun k => x k + t)‖ₑ = ‖v x‖ₑ := by
        simpa only [K, v, Item5CenteredState.prepared, KernelChart.sourceInput, JetKernel.add,
          JetKernel.smul, neg_one_mul, ← sub_eq_add_neg] using item5_ordinaryEnorm_translate K n l x t
      exact congrArg (fun z => W * (z * w [] [] [])) hm

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
