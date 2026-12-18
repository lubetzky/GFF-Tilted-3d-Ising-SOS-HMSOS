-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRecenter

/-! # Re-anchoring the field addresses before the fixed ordinary trim -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5RemainderSlot

/-- Exterior averaging on the ordinary sector preserves the absolute
address mass under a common translation. The inner family is read
at exactly the same relative slot on both sides. -/
theorem cutoffMass_ordinaryExterior_recenter (D : KernelChart)
    (A : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {n : ℕ} (a : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt) :
    let exterior (s : Item5RemainderSlot) :=
      Item5AddressFamily.bind (fun _ => (Finset.univ : Finset (Equiv.Perm (Fin s.degree)))) fun π =>
        let p := s.exteriorProbe D π
        (A p.slot).scale p.weight
    (exterior ⟨[], n, a, fun i => x i + t⟩).cutoffMass F w =
      (exterior ⟨[], n, a, x⟩).cutoffMass F w := by
  intro exterior
  simp only [exterior, Item5AddressFamily.cutoffMass_bind, Item5AddressFamily.cutoffMass_scale]
  apply Finset.sum_congr rfl
  intro π _
  obtain ⟨hp, hw⟩ := exteriorProbe_ordinary_recenter D a x t π
  rw [hp, hw]

end Item5RemainderSlot

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- Every selected ordinary Wick row of the unchanged prefix has its
original relative centers after moving the output origin. -/
theorem addressFieldRows_ordinary_recenter (X : Item5PrimitivePrefix D)
    (j : ℕ) (earlier : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {n : ℕ} (a : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt) :
    (X.addressFieldRows j ⟨[], n, a, fun i => x i + t⟩ earlier).cutoffMass F w =
      (X.addressFieldRows j ⟨[], n, a, x⟩ earlier).cutoffMass F w := by
  exact Item5RemainderSlot.cutoffMass_ordinaryExterior_recenter D
    (fun s => Item5AddressFamily.bind (fun G => Item5UnmarkedFieldAddress.window (e := s.word)
      D j (G.1.lattice j) s.positions) fun i =>
      i.2.addressChildren (D := D) (fun k : Fin (j + 1) => X.history k.val) (X.source j)
        i.1.datum.mask (X.paired j).value
        (fun l => s.legs (Fin.cast i.1.external_eq l))
        (fun l => s.positions (Fin.cast i.1.external_eq l)) earlier) F w a x t

/-- This same exterior re-anchoring retains the marked row, its
chronological side at each child, and the complete sine fibre. -/
theorem addressFieldMarks_ordinary_recenter (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (old new marked : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {n : ℕ} (a : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt) :
    (X.addressFieldMarks Y j ⟨[], n, a, fun i => x i + t⟩ old new marked).cutoffMass F w =
      (X.addressFieldMarks Y j ⟨[], n, a, x⟩ old new marked).cutoffMass F w := by
  exact Item5RemainderSlot.cutoffMass_ordinaryExterior_recenter D
    (fun s => Item5AddressFamily.bind (fun G => Item5FieldRootAddress.window (e := s.word)
      D j (G.1.lattice j) s.positions) fun i =>
      i.2.addressChildren (D := D) (fun k : Fin (j + 1) => X.history k.val)
        (fun k : Fin (j + 1) => Y.history k.val) (X.source j) (Y.source j)
        i.1.datum.mask (X.paired j).value (Y.paired j).value
        (fun l => s.legs (Fin.cast i.1.external_eq l))
        (fun l => s.positions (Fin.cast i.1.external_eq l)) old new marked) F w a x t

end Item5PrimitivePrefix

namespace Item5AddressFamily

private theorem cutoffMass_single_congr (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (z z' : ℂ) (h : ‖z‖ₑ = ‖z'‖ₑ) :
    (single z).cutoffMass F w = (single z').cutoffMass F w := by
  simp only [cutoffMass, single, Fintype.sum_unique, h]

private theorem cutoffMass_tagged_single_congr (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (s : Option ℕ) (z z' : ℂ) (h : ‖z‖ₑ = ‖z'‖ₑ) :
    ((single z).atOrdinaryEndpoint s).cutoffMass F w =
      ((single z').atOrdinaryEndpoint s).cutoffMass F w := by
  simp only [cutoffMass, single, atOrdinaryEndpoint, Fintype.sum_unique, h]

end Item5AddressFamily

namespace Item5PrimitivePrefix

variable {D : KernelChart}

private theorem ordinaryCarry_recenter {j : ℕ} (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (A : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {n : ℕ} (a : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt)
    (hA : (A ⟨[], n, a, fun i => x i + t⟩).cutoffMass F w =
      (A ⟨[], n, a, x⟩).cutoffMass F w) :
    (Item5CarryPart.addressFamily (D := D) H Γ ⟨[], n, a, fun i => x i + t⟩ A).cutoffMass F w =
      (Item5CarryPart.addressFamily (D := D) H Γ ⟨[], n, a, x⟩ A).cutoffMass F w := by
  rw [Item5CarryPart.addressFamily, Item5CarryPart.addressFamily,
    Item5AddressFamily.cutoffMass_bind, Item5AddressFamily.cutoffMass_bind]
  apply Finset.sum_congr rfl
  rintro (_ | _) _
  · simp only [Item5AddressFamily.cutoffMass_scale, hA]
  · let K := D.input H ((Item5CenteredState.localState D).ordinaryInput H)
    have hk := item5_ordinaryEnorm_translate K n a x t
    by_cases hj : j = 0
    · simp only [hj, ne_eq, not_true_eq_false, and_false, ite_false]
      exact Item5AddressFamily.cutoffMass_single_congr F w _ _ hk
    · simp only [hj, ne_eq, not_false_eq_true, and_true, ite_true]
      exact Item5AddressFamily.cutoffMass_tagged_single_congr F w (some j) _ _ hk

private theorem ordinaryCarryChange_recenter {j : ℕ} (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (A B : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {n : ℕ} (a : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt)
    (hA : (A ⟨[], n, a, fun i => x i + t⟩).cutoffMass F w =
      (A ⟨[], n, a, x⟩).cutoffMass F w)
    (hB : (B ⟨[], n, a, fun i => x i + t⟩).cutoffMass F w =
      (B ⟨[], n, a, x⟩).cutoffMass F w) :
    (Item5CarryMark.addressFamily (D := D) H H' Γ Γ' ⟨[], n, a, fun i => x i + t⟩ A B).cutoffMass F w =
      (Item5CarryMark.addressFamily (D := D) H H' Γ Γ' ⟨[], n, a, x⟩ A B).cutoffMass F w := by
  rw [Item5CarryMark.addressFamily, Item5CarryMark.addressFamily,
    Item5AddressFamily.cutoffMass_bind, Item5AddressFamily.cutoffMass_bind]
  apply Finset.sum_congr rfl
  rintro (_ | (_ | _)) _
  · simp only [Item5AddressFamily.cutoffMass_scale, hB]
  · simp only [Item5AddressFamily.cutoffMass_scale, hA]
  · let L := Item5CenteredState.localState D
    let K := (D.input H' (L.ordinaryInput H')).add ((D.input H (L.ordinaryInput H)).smul (-1))
    apply Item5AddressFamily.cutoffMass_single_congr
    simpa only [K, L, Item5CenteredState.prepared, KernelChart.sourceInput,
      JetKernel.add, JetKernel.smul, neg_one_mul, ← sub_eq_add_neg] using
      item5_ordinaryEnorm_translate K n a x t

/-- The ordinary field mass re-anchors when its inherited mass does.
All nonidentity terms already use the relative exterior probe. -/
theorem addressField_ordinary_recenter_of_earlier (X : Item5PrimitivePrefix D)
    (j : ℕ) (A : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {n : ℕ} (a : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt)
    (hA : (A ⟨[], n, a, fun i => x i + t⟩).cutoffMass F w =
      (A ⟨[], n, a, x⟩).cutoffMass F w) :
    (X.addressField j ⟨[], n, a, fun i => x i + t⟩ A).cutoffMass F w =
      (X.addressField j ⟨[], n, a, x⟩ A).cutoffMass F w := by
  simp only [addressField, Item5AddressFamily.cutoffMass_bind]
  apply Finset.sum_congr rfl
  rintro (_ | _) _
  · exact ordinaryCarry_recenter _ _ A F w a x t hA
  · exact X.addressFieldRows_ordinary_recenter j A F w a x t

/-- Re-anchor the changed ordinary field mass with the inherited and
ratio-marked carries on the same finite cutoff. -/
theorem addressFieldChange_ordinary_recenter_of_earlier (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (A B C : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {n : ℕ} (a : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt)
    (hA : (A ⟨[], n, a, fun i => x i + t⟩).cutoffMass F w =
      (A ⟨[], n, a, x⟩).cutoffMass F w)
    (hC : (C ⟨[], n, a, fun i => x i + t⟩).cutoffMass F w =
      (C ⟨[], n, a, x⟩).cutoffMass F w) :
    (X.addressFieldChange Y j ⟨[], n, a, fun i => x i + t⟩ A B C).cutoffMass F w =
      (X.addressFieldChange Y j ⟨[], n, a, x⟩ A B C).cutoffMass F w := by
  simp only [addressFieldChange, Item5AddressFamily.cutoffMass_bind]
  apply Finset.sum_congr rfl
  rintro (_ | _) _
  · exact ordinaryCarryChange_recenter _ _ _ _ A C F w a x t hA hC
  · exact X.addressFieldMarks_ordinary_recenter Y j A B C F w a x t

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
