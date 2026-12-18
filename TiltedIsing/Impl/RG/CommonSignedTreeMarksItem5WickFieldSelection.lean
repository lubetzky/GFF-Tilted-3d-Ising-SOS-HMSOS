-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimCanonical

/-! # The two arity restrictions of the marked Wick field -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem Item5AddressFamily.trimOccurrenceMass_splitLabels
    {ι : Type} {L : ι → Type} (outer : Item5Cutoff → Finset ι)
    (window : ∀ i, Item5Cutoff → Finset (L i)) (label : ∀ i, L i → Bool)
    (coefficient : ι → ℂ) (child : ∀ i, L i → Item5AddressFamily)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (i : ι) (l : L i) (v : (child i l).Ix) :
    let all := Item5AddressFamily.bind outer
      (fun i => (Item5AddressFamily.bind (window i) (child i)).scale (coefficient i))
    let part (b : Bool) := Item5AddressFamily.bind outer
      (fun i => (Item5AddressFamily.bind (fun F => (window i F).filter (fun l => label i l = b))
        (child i)).scale (coefficient i))
    Item5RemainderSlot.trimOccurrenceMass all F w W ⟨i, l, v⟩ ≤
      Item5RemainderSlot.trimOccurrenceMass (part true) F w W ⟨i, l, v⟩ +
      Item5RemainderSlot.trimOccurrenceMass (part false) F w W ⟨i, l, v⟩ := by
  intro all part
  let x := W * (‖coefficient i * (child i l).coefficient v‖ₑ *
    w ((child i l).ordinaryEndpoints v) ((child i l).wickLinks v) ((child i l).endpointLinks v))
  by_cases hall : (⟨i, l, v⟩ : all.Ix) ∈ all.select F
  · have hi := Finset.mem_sigma.mp hall
    have hl := Finset.mem_sigma.mp hi.2
    have hpart : (⟨i, l, v⟩ : (part (label i l)).Ix) ∈ (part (label i l)).select F :=
      Finset.mem_sigma.mpr ⟨hi.1, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hl.1, rfl⟩, hl.2⟩⟩
    have hL : Item5RemainderSlot.trimOccurrenceMass all F w W ⟨i, l, v⟩ = x := ite_eq_left hall
    cases hb : label i l
    · rw [hb] at hpart
      have hR : Item5RemainderSlot.trimOccurrenceMass (part false) F w W ⟨i, l, v⟩ = x :=
        ite_eq_left hpart
      exact hL.le.trans (le_add_left hR.ge)
    · rw [hb] at hpart
      have hR : Item5RemainderSlot.trimOccurrenceMass (part true) F w W ⟨i, l, v⟩ = x :=
        ite_eq_left hpart
      exact hL.le.trans (le_add_right hR.ge)
  · have hL : Item5RemainderSlot.trimOccurrenceMass all F w W ⟨i, l, v⟩ = 0 :=
      ite_eq_right hall
    exact hL.le.trans zero_le

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The two arity windows cover the full marked Wick row at one absolute query. -/
theorem addressFieldMarks_trimOccurrenceMass_le
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (p : Item5RemainderSlot)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (v : (X.sourceWickAddresses Y j false p).Ix) :
    let A := X.addressFieldMarks Y j p (X.addressRemainder j)
      (Y.addressRemainder j) (X.addressRemainderChange Y j)
    Item5RemainderSlot.trimOccurrenceMass A F w W v ≤
      Item5RemainderSlot.trimOccurrenceMass (X.sourceWickAddresses Y j true p) F w W v +
      Item5RemainderSlot.trimOccurrenceMass (X.sourceWickAddresses Y j false p) F w W v := by
  intro A
  obtain ⟨π, l, c⟩ := v
  let P (π : Equiv.Perm (Fin p.degree)) := (p.exteriorProbe D π).slot
  let L (π : Equiv.Perm (Fin p.degree)) := Item5FieldRootAddress (P π).degree (P π).word
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  let child (π : Equiv.Perm (Fin p.degree)) (i : L π) :=
    i.2.addressChildren (D := D) H H' (X.source j) (Y.source j) i.1.datum.mask
      (X.paired j).value (Y.paired j).value
      (fun k => (P π).legs (Fin.cast i.1.external_eq k))
      (fun k => (P π).positions (Fin.cast i.1.external_eq k))
      (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)
  have h := Item5AddressFamily.trimOccurrenceMass_splitLabels
    (L := L) (fun _ => Finset.univ)
    (fun π G => Item5FieldRootAddress.window D j (G.1.lattice j) (P π).positions)
    (fun _ i => decide (i.1.siblings = 0))
    (fun π => (p.exteriorProbe D π).weight) child F w W π l c
  exact h

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
