-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TranslateField
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5EndpointEnvelope

/-! # Canonical address transport for the positive-shell induction -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5RemainderSlot

/-- Reindex each trim column by its original label. Ordinary correction
columns already query a relative input, while their identity column
and the sourced columns query translated inputs. -/
noncomputable def translateTrimAddresses (D : KernelChart) (j : ℕ)
    {A : Item5RemainderSlot → Item5AddressFamily} {t : Pt}
    (h : Item5SlotTransport A t) (s : Item5RemainderSlot) :
    (Σ i : s.ProbeIx, (A (s.canonicalProbe D j i).slot).Ix) ≃
      (Σ i : (s.translateSources t).ProbeIx,
        (A ((s.translateSources t).canonicalProbe D j i).slot).Ix) := by
  rcases s with ⟨e, n, a, x⟩
  cases e with
  | nil =>
    refine Equiv.sigmaCongrRight (α := Item5OrdinaryTrimAddress) fun i => ?_
    cases i
    · exact h ⟨[], n, a, x⟩
    · exact Equiv.refl _
  | cons e es =>
    refine Equiv.sigmaCongrRight (α := Item5SourceTrimAddress) fun i => ?_
    let p := Item5SourceTrimAddress.probe D (j + 1) (e, es) n a x i
    let p' := Item5SourceTrimAddress.probe D (j + 1)
      (item5TranslateSource t e, es.map (item5TranslateSource t)) n a (fun k => x k + t) i
    have hp : p'.slot = p.slot.translateSources t :=
      congrArg Item5WeightedProbe.slot
        (Item5SourceTrimAddress.probe_translate D (j + 1) (e, es) n a x t i)
    exact (h p.slot).trans (Equiv.cast (congrArg (fun s => (A s).Ix) hp.symm))

end Item5RemainderSlot

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- Recenter an untouched recursive occurrence at every shell. The base
occurrence is the actual endpoint and each step follows its trim column
and original carry or Wick request. -/
noncomputable def translateRemainder (X : Item5PrimitivePrefix D) (t : Pt) (j : ℕ) :
    Item5SlotTransport (X.addressRemainder j) t := by
  induction j with
  | zero =>
    intro s
    unfold addressRemainder
    have hword : (s.translateSources t).word = [] ↔ s.word = [] :=
      List.map_eq_nil_iff
    by_cases h : s.word = []
    · rw [ite_eq_left h, ite_eq_left (hword.mpr h)]
      exact Equiv.refl Unit
    · rw [ite_eq_right h, ite_eq_right (hword.not.mpr h)]
      exact Equiv.refl Unit
  | succ j ih =>
    intro s
    rw [addressRemainder, addressRemainder]
    exact s.translateTrimAddresses D j (X.translateField j t ih)

/-- Recenter a marked remainder using the same chronological occurrence
and the two untouched transports at each predecessor scale. -/
noncomputable def translateRemainderChange (X Y : Item5PrimitivePrefix D) (t : Pt) (j : ℕ) :
    Item5SlotTransport (X.addressRemainderChange Y j) t := by
  induction j with
  | zero => intro s; exact Equiv.refl Unit
  | succ j ih =>
    intro s
    rw [addressRemainderChange, addressRemainderChange]
    exact s.translateTrimAddresses D j
      (X.translateFieldChange Y j t (X.translateRemainder t j) (Y.translateRemainder t j) ih)

/-- The unary/branch filter acts only on selection, so both parts use
the original translated Wick address equivalence. -/
noncomputable def translateSourceWickAddresses (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (unary : Bool) (t : Pt) : Item5SlotTransport (X.sourceWickAddresses Y j unary) t :=
  X.translateFieldMarks Y j t (X.translateRemainder t j) (Y.translateRemainder t j)
    (X.translateRemainderChange Y t j)

end Item5PrimitivePrefix

/-- Restoring a relative source query at an absolute anchor is translation
of the same query restored at zero, including every repeated edge. -/
theorem Item5RelativeSourceSlot.atAnchor_eq_translate_zero {m : ℕ}
    (r : Item5RelativeSourceSlot m) (u : Pt) :
    r.atAnchor u = (r.atAnchor 0).translateSources u := by
  rw [r.atAnchor_eq_translate u, r.atAnchor_eq_translate 0]
  have h (s : Item5RemainderSlot) : s.translateSources 0 = s := by
    rcases s with ⟨e, n, a, x⟩
    simp [Item5RemainderSlot.translateSources, item5SourceAt_reconstruct]
  rw [h]

/-- The occurrence transports required by the internal positive-Wick
estimate come from the actual recursive queries and are independent
of the prescribed coefficients and common cutoff. -/
noncomputable def KernelChart.item5PositiveAddressTransport (D : KernelChart) :
    Item5PositiveAddressTransport D where
  remainder X j _ u r :=
    (X.translateRemainder u j (r.atAnchor 0)).trans
      (Equiv.cast (congrArg (fun s => (X.addressRemainder j s).Ix)
        (r.atAnchor_eq_translate_zero u).symm))
  marked X Y j _ u r :=
    (X.translateRemainderChange Y u j (r.atAnchor 0)).trans
      (Equiv.cast (congrArg (fun s => (X.addressRemainderChange Y j s).Ix)
        (r.atAnchor_eq_translate_zero u).symm))
  wick X Y j unary _ u r :=
    (X.translateSourceWickAddresses Y j unary u (r.atAnchor 0)).trans
      (Equiv.cast (congrArg (fun s => (X.sourceWickAddresses Y j unary s).Ix)
        (r.atAnchor_eq_translate_zero u).symm))

end TiltedIsing.Impl.RG.Packet3
