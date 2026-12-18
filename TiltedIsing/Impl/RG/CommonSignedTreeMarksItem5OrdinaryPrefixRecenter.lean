-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFieldRecenter

/-! # Relative positions of the ordinary children of a finite mixed prefix

The unchanged and chronological difference families are re-anchored
at every scale on the original shared cutoff.
-/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5OrdinaryTrimAddress

/-- Re-anchor an ordinary output of the sampler trim column by column.
The selected low input columns are already pinned at the origin. -/
theorem cutoffMass_ordinaryTrim_recenter_of_input (D : KernelChart) (j : ℕ)
    (A : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {n : ℕ} (a : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt)
    (hA : (A ⟨[], n, a, fun i => x i + t⟩).cutoffMass F w =
      (A ⟨[], n, a, x⟩).cutoffMass F w) :
    let trim (y : Fin n → Pt) : Item5AddressFamily :=
      .bind (fun G => window G.1 j) fun i =>
        let p := canonicalProbe D j n a y i
        (A p.slot).scale p.weight
    (trim (fun i => x i + t)).cutoffMass F w = (trim x).cutoffMass F w := by
  intro trim
  simp only [trim, Item5AddressFamily.cutoffMass_bind, Item5AddressFamily.cutoffMass_scale]
  apply Finset.sum_congr rfl
  rintro (_ | i) _
  · simp only [canonicalProbe, hA]
  · change ‖(i.correction D j).value n a (fun k => x k + t)‖ₑ * _ =
      ‖(i.correction D j).value n a x‖ₑ * _
    rw [item5_ordinaryEnorm_translate]
    rfl

end Item5OrdinaryTrimAddress

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The actual empty-word remainder has a translation-invariant
absolute mass, including the internal paths and the supported ordinary
endpoint restriction. This applies to every mixed chronological cursor. -/
theorem addressRemainder_ordinary_recenter (X : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) {n : ℕ}
    (a : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt) :
    (X.addressRemainder j ⟨[], n, a, fun i => x i + t⟩).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep) =
      (X.addressRemainder j ⟨[], n, a, x⟩).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep) := by
  induction j with
  | zero => exact X.addressRemainder_zero_ordinary_recenter F τ keep a x t
  | succ j ih =>
    simp only [addressRemainder]
    exact Item5OrdinaryTrimAddress.cutoffMass_ordinaryTrim_recenter_of_input D j
      (fun s => X.addressField j s (X.addressRemainder j)) F _ a x t
      (X.addressField_ordinary_recenter_of_earlier j (X.addressRemainder j) F _ a x t ih)

/-- The signed ordinary difference has the same re-anchoring property
with its actual inherited, local, ratio and covariance addresses. -/
theorem addressRemainderChange_ordinary_recenter (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) {n : ℕ}
    (a : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt) :
    (X.addressRemainderChange Y j ⟨[], n, a, fun i => x i + t⟩).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep) =
      (X.addressRemainderChange Y j ⟨[], n, a, x⟩).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep) := by
  induction j with
  | zero => exact X.addressRemainderChange_zero_ordinary_recenter Y F τ keep a x t
  | succ j ih =>
    simp only [addressRemainderChange]
    exact Item5OrdinaryTrimAddress.cutoffMass_ordinaryTrim_recenter_of_input D j
      (fun s => X.addressFieldChange Y j s (X.addressRemainder j)
        (Y.addressRemainder j) (X.addressRemainderChange Y j)) F _ a x t
      (X.addressFieldChange_ordinary_recenter_of_earlier Y j
        (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j) F _ a x t
        (X.addressRemainder_ordinary_recenter j F τ keep a x t) ih)

/-- The actual unchanged ordinary child is measured by its row at the
first field origin. This is the same row carrier used by the joined
finite-prefix mass. -/
theorem addressRemainder_ordinary_eq_pinned (X : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) {n : ℕ}
    (a : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → Pt) :
    let r : Item5OrdinaryRow := ⟨n, a, ⟨fun i => x i - x 0, sub_self _⟩⟩
    (X.addressRemainder j ⟨[], n + 1, a, x⟩).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep) =
      (X.addressRemainder j r.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep) := by
  simpa only [Item5OrdinaryRow.slot, sub_add_cancel] using
    X.addressRemainder_ordinary_recenter j F τ keep a (fun i => x i - x 0) (x 0)

/-- The pinned ordinary difference is the same recursive occurrence
mass that is read at an arbitrary placement by an allocated child. -/
theorem addressRemainderChange_ordinary_eq_pinned (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) {n : ℕ}
    (a : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → Pt) :
    let r : Item5OrdinaryRow := ⟨n, a, ⟨fun i => x i - x 0, sub_self _⟩⟩
    (X.addressRemainderChange Y j ⟨[], n + 1, a, x⟩).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep) =
      (X.addressRemainderChange Y j r.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep) := by
  simpa only [Item5OrdinaryRow.slot, sub_add_cancel] using
    X.addressRemainderChange_ordinary_recenter Y j F τ keep a (fun i => x i - x 0) (x 0)

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
