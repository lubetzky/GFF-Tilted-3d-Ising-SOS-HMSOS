-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressTransport

import Mathlib.Tactic

/-! # Identity columns of the positive recursive trim -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5RemainderSlot

/-- The addressed trim used at a successor, with the unchanged finite
column window and with predecessor occurrences kept in each column. -/
noncomputable def trimFamily (D : KernelChart) (j : ℕ)
    (A : Item5RemainderSlot → Item5AddressFamily) (s : Item5RemainderSlot) : Item5AddressFamily :=
  .bind (fun F => s.probeWindow F.1 j) fun i =>
    let p := s.canonicalProbe D j i
    .scale p.weight (A p.slot)

/-- The forward inclusion of the identity column has exactly the
predecessor's occurrence weight when the original positive trim has
only this column. -/
theorem trimFamily_identity_row (D : KernelChart) (j : ℕ)
    (A : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (e : CoefficientRgEdge) (es : List CoefficientRgEdge) (n : ℕ) (l : Fin n → JetLeg)
    (x : Fin n → Pt) (h : ¬ (es = [] ∧ n = 2))
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (i : (A ⟨e :: es, n, l, x⟩).Ix) :
    let s : Item5RemainderSlot := ⟨e :: es, n, l, x⟩
    let B := s.trimFamily D j A
    (if (⟨Sum.inl (), i⟩ : B.Ix) ∈ B.select F then
        ‖B.coefficient ⟨Sum.inl (), i⟩‖ₑ *
          w (B.ordinaryEndpoints ⟨Sum.inl (), i⟩) (B.wickLinks ⟨Sum.inl (), i⟩)
            (B.endpointLinks ⟨Sum.inl (), i⟩)
      else 0) =
      if i ∈ (A s).select F then ‖(A s).coefficient i‖ₑ *
        w ((A s).ordinaryEndpoints i) ((A s).wickLinks i) ((A s).endpointLinks i) else 0 := by
  intro s B
  have hselect : (⟨Sum.inl (), i⟩ : B.Ix) ∈ B.select F ↔ i ∈ (A s).select F := by
    change (⟨Sum.inl (), i⟩ : B.Ix) ∈
      (Item5SourceTrimAddress.window (F.1.sourceTrim j) (e, es) n).sigma _ ↔ _
    rw [Finset.mem_sigma, Item5SourceTrimAddress.window, ite_eq_right h]
    exact ⟨And.right, fun hi => ⟨Finset.mem_singleton_self _, hi⟩⟩
  simp only [hselect]
  simp only [B, s, trimFamily, Item5AddressFamily.bind, canonicalProbe,
    Item5SourceTrimAddress.probe, Item5AddressFamily.scale, one_mul]

/-- Every nonidentity column outside the localized sector is killed
by the actual trim window. This also applies to degrees with repeated
or coincident field positions. -/
theorem trimFamily_only_identity (D : KernelChart) (j : ℕ)
    (A : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (e : CoefficientRgEdge) (es : List CoefficientRgEdge) (n : ℕ) (l : Fin n → JetLeg)
    (x : Fin n → Pt) (h : ¬ (es = [] ∧ n = 2)) :
    let s : Item5RemainderSlot := ⟨e :: es, n, l, x⟩
    let B := s.trimFamily D j A
    ∀ i : B.Ix, i ∈ B.select F → i.1 = Sum.inl () := by
  intro s B i hi
  change i ∈ (Item5SourceTrimAddress.window (F.1.sourceTrim j) (e, es) n).sigma _ at hi
  exact Finset.mem_singleton.mp
    (by simpa only [Item5SourceTrimAddress.window, ite_eq_right h] using (Finset.mem_sigma.mp hi).1)

end Item5RemainderSlot

namespace Item5PrimitivePrefix

/-- The signed marked remainder uses exactly the canonical probe
family applied to its actual predecessor field. -/
theorem addressRemainderChange_succ_eq_trimFamily {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (s : Item5RemainderSlot) :
    X.addressRemainderChange Y (j + 1) s =
      s.trimFamily D j (fun p => X.addressFieldChange Y j p
        (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)) := by
  rw [addressRemainderChange]
  rfl

/-- The untouched recurrence uses the same trim-family constructor. -/
theorem addressRemainder_succ_eq_trimFamily {D : KernelChart}
    (X : Item5PrimitivePrefix D) (j : ℕ) (s : Item5RemainderSlot) :
    X.addressRemainder (j + 1) s =
      s.trimFamily D j (fun p => X.addressField j p (X.addressRemainder j)) := by
  rw [addressRemainder]
  rfl

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
