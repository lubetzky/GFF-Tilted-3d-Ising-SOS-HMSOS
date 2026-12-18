-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimStep

import Mathlib.Tactic

/-! # Selected positive trim columns in the canonical occurrence family -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5RemainderSlot

/-- A column and its predecessor, in the full positive trim index. -/
abbrev SourceTrimIx (D : KernelChart) (j : ℕ)
    (A : Item5RemainderSlot → Item5AddressFamily) (e : PosWord) (n : ℕ)
    (l : Fin n → JetLeg) (x : Fin n → Pt) :=
  Σ i : Item5SourceTrimAddress, (A (Item5SourceTrimAddress.probe D (j + 1) e n l x i).slot).Ix

/-- The canonical trim occurrence equivalence at a nonempty word acts
on the second coordinate, retaining the original column label. -/
theorem translateTrimAddresses_cons_apply (D : KernelChart) (j : ℕ)
    {A : Item5RemainderSlot → Item5AddressFamily} {u : Pt} (h : Item5SlotTransport A u)
    (e : PosWord) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (i : SourceTrimIx D j A e n l x) :
    let p := Item5SourceTrimAddress.probe D (j + 1) e n l x i.1
    let eq := congrArg Item5WeightedProbe.slot
      (Item5SourceTrimAddress.probe_translate D (j + 1) e n l x u i.1)
    translateTrimAddresses D j h ⟨e.1 :: e.2, n, l, x⟩ i =
      ⟨i.1, Equiv.cast (congrArg (fun s => (A s).Ix) eq.symm) (h p.slot i.2)⟩ := by
  rfl

/-- The actual row on an absolute trimmed address, before the outer
degree and positional weights are summed. -/
noncomputable def trimOccurrenceMass (T : Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (i : T.Ix) : ENNReal :=
  if i ∈ T.select F then
    W * (‖T.coefficient i‖ₑ * w (T.ordinaryEndpoints i) (T.wickLinks i) (T.endpointLinks i))
  else 0

/-- The coefficient and weights of a selected trim occurrence are read directly
from its original probe and predecessor occurrence. -/
theorem trimFamily_cons_row (D : KernelChart) (j : ℕ)
    (A : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (e : PosWord) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (i : SourceTrimIx D j A e n l x) :
    let s : Item5RemainderSlot := ⟨e.1 :: e.2, n, l, x⟩
    let T := s.trimFamily D j A
    let p := Item5SourceTrimAddress.probe D (j + 1) e n l x i.1
    let B := A p.slot
    trimOccurrenceMass T F w W i =
    if i.1 ∈ Item5SourceTrimAddress.window (F.1.sourceTrim j) e n ∧ i.2 ∈ B.select F then
      W * (‖p.weight * B.coefficient i.2‖ₑ *
        w (B.ordinaryEndpoints i.2) (B.wickLinks i.2) (B.endpointLinks i.2))
    else 0 := by
  intro s T p B
  have hmem : i ∈ T.select F ↔
      i.1 ∈ Item5SourceTrimAddress.window (F.1.sourceTrim j) e n ∧ i.2 ∈ B.select F := by
    let sel (a : Item5SourceTrimAddress) :=
      (A (Item5SourceTrimAddress.probe D (j + 1) e n l x a).slot).select F
    change i ∈ (Item5SourceTrimAddress.window (F.1.sourceTrim j) e n).sigma sel ↔ _
    exact Finset.mem_sigma
  unfold trimOccurrenceMass
  exact @ite_cond_congr _ _ _ _ _ _ _ (propext hmem)

end Item5RemainderSlot

end TiltedIsing.Impl.RG.Packet3
