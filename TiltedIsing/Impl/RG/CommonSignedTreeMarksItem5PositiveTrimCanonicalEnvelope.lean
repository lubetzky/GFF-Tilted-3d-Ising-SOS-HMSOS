-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimCanonicalRow

import Mathlib.Tactic

/-! # Canonical occurrence envelope after the positive trim -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5RelativeSourceSlot

variable {m : ℕ}

/-- The selected predecessor occurrence at its relative input query. -/
noncomputable def trimPredecessor (r : Item5RelativeSourceSlot m)
    (D : KernelChart) (j : ℕ) (A : Item5RemainderSlot → Item5AddressFamily)
    (Z : Item5SamplingWindow) (i : Item5RemainderSlot.SourceTrimIx D j A
      r.posWord (r.1 + 2) r.2.2 r.2.1.1)
    (hi : i.1 ∈ Item5SourceTrimAddress.window Z r.posWord (r.1 + 2)) :
    (A ((r.trimInput D j i.1).atAnchor 0)).Ix :=
  Equiv.cast (congrArg (fun s => (A s).Ix) (r.trimInput_atAnchor_zero D j i.1 Z hi).symm) i.2

/-- Keep the selection certificate and the predecessor in the
relative column coordinates. -/
noncomputable def selectedTrimOccurrence (r : Item5RelativeSourceSlot m)
    (D : KernelChart) (j : ℕ) (A : Item5RemainderSlot → Item5AddressFamily)
    (Z : Item5SamplingWindow) (i : Item5RemainderSlot.SourceTrimIx D j A
      r.posWord (r.1 + 2) r.2.2 r.2.1.1)
    (hi : i.1 ∈ Item5SourceTrimAddress.window Z r.posWord (r.1 + 2)) :
    Item5PositiveTrimOccurrence D j m Z A :=
  ⟨⟨r, ⟨i.1, hi⟩⟩, r.trimPredecessor D j A Z i hi⟩

/-- A selected column at the origin is the canonical address of the
same original probe and predecessor. -/
noncomputable def trimEmbed (D : KernelChart) (j : ℕ)
    (A : Item5RemainderSlot → Item5AddressFamily) (Z : Item5SamplingWindow)
    (o : Item5PositiveTrimOccurrence D j m Z A) :
    Σ r : Item5RelativeSourceSlot m, ((r.atAnchor 0).trimFamily D j A).Ix :=
  let r := o.1.1
  let J := r.trimOrigin D j A
  ⟨r, J.symm ⟨o.1.2.val, Equiv.cast (congrArg (fun s => (A s).Ix)
      (r.trimInput_atAnchor_zero D j o.1.2.val Z o.1.2.property)) o.2⟩⟩

end Item5RelativeSourceSlot

open Item5RemainderSlot Item5RelativeSourceSlot

/-- Restoring an anchor commutes with the selected-column inclusion.
An unselected column has zero row at every physical anchor. -/
theorem item5RelativeOccurrenceRow_trimFamily_eq {m : ℕ}
    (D : KernelChart) (j : ℕ) (A : Item5RemainderSlot → Item5AddressFamily)
    (h : ∀ u, Item5SlotTransport A u) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b t : ℝ) (u : Pt) (r : Item5RelativeSourceSlot m) (v : ((r.atAnchor 0).trimFamily D j A).Ix) :
    let Z := F.1.sourceTrim j
    let T s := s.trimFamily D j A
    let pull : Item5RelativeOccurrenceTransport T := fun _ u s =>
      ((s.atAnchor 0).translateTrimAddresses D j (h u)).trans
        (Equiv.cast (congrArg (fun s => (T s).Ix) (s.atAnchor_eq_translate_zero u).symm))
    let inputPull : Item5RelativeOccurrenceTransport A := fun _ u s =>
      (h u (s.atAnchor 0)).trans
        (Equiv.cast (congrArg (fun s => (A s).Ix) (s.atAnchor_eq_translate_zero u).symm))
    let i := r.trimOrigin D j A v
    item5RelativeOccurrenceRow T (pull m) F w κ b t t u ⟨r, v⟩ =
      if hi : i.1 ∈ Item5SourceTrimAddress.window Z r.posWord (r.1 + 2) then
        item5PositiveTrimRow D j F A inputPull w κ b t u
          (r.selectedTrimOccurrence D j A Z i hi)
      else 0 := by
  intro Z T pull inputPull i
  change trimOccurrenceMass _ _ _ _ _ = _
  refine (trimOccurrenceMass_translate_cons D j A F w _ u (h u) r.posWord (r.1 + 2)
    r.2.2 r.2.1.1 _ _ r.atAnchor_zero (r.atAnchor_eq_translate_zero u) v).trans ?_
  change (if i.1 ∈ _ then _ else 0) = _
  by_cases hi : i.1 ∈ Item5SourceTrimAddress.window Z r.posWord (r.1 + 2)
  · refine (ite_eq_left hi).trans (Eq.trans ?_ (dite_eq_left hi).symm)
    let p := r.relativeTrimProbe D j i.1
    let W := r.weight κ b t t u
    let eq := congrArg Item5WeightedProbe.slot
      (Item5SourceTrimAddress.probe_translate D (j + 1) r.posWord (r.1 + 2) r.2.2 r.2.1.1 u i.1)
    let v' := Equiv.cast (congrArg (fun s => (A s).Ix) eq.symm) (h u p.slot i.2)
    refine (trimOccurrenceMass_probe_cast A F w W (r.trimInput_translate D j u i.1 Z hi) v').trans ?_
    exact congrArg (trimOccurrenceMass ((A ((r.trimInput D j i.1).atAnchor u)).scale p.weight) F w W)
      (r.trimPredecessor_transport D j A u (h u) Z i.1 hi i.2)
  · refine (ite_eq_right hi).trans ?_
    rw [dite_eq_right hi]

/-- Extend the selected column envelope to the whole canonical
relative occurrence family. Both index sets preserve the signed
probe coefficient prior to taking its absolute value. -/
theorem item5RelativeOccurrenceRow_trimFamily_env_of_selected {m : ℕ}
    (D : KernelChart) (j : ℕ) (A : Item5RemainderSlot → Item5AddressFamily)
    (h : ∀ u, Item5SlotTransport A u) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b t : ℝ) {cap : ENNReal} :
    let T s := s.trimFamily D j A
    let pull : Item5RelativeOccurrenceTransport T := fun _ u s =>
      ((s.atAnchor 0).translateTrimAddresses D j (h u)).trans
        (Equiv.cast (congrArg (fun s => (T s).Ix) (s.atAnchor_eq_translate_zero u).symm))
    let inputPull : Item5RelativeOccurrenceTransport A := fun _ u s =>
      (h u (s.atAnchor 0)).trans
        (Equiv.cast (congrArg (fun s => (A s).Ix) (s.atAnchor_eq_translate_zero u).symm))
    Env (item5PositiveTrimRow (m := m) D j F A inputPull w κ b t) cap →
      Env (item5RelativeOccurrenceRow T (pull m) F w κ b t t) cap := by
  intro T pull inputPull H
  let Z := F.1.sourceTrim j
  refine H.fiber (trimEmbed D j A Z) ?_
  rintro u ⟨r, v⟩
  rw [item5RelativeOccurrenceRow_trimFamily_eq D j A h F w κ b t u r v]
  let i := r.trimOrigin D j A v
  by_cases hi : i.1 ∈ Item5SourceTrimAddress.window Z r.posWord (r.1 + 2)
  · rw [dite_eq_left hi]
    let o := r.selectedTrimOccurrence D j A Z i hi
    have ho : trimEmbed D j A Z o = ⟨r, v⟩ := by
      have hh :
          Equiv.cast (congrArg (fun s => (A s).Ix) (r.trimInput_atAnchor_zero D j i.1 Z hi))
            (r.trimPredecessor D j A Z i hi) = i.2 := by
        exact (Equiv.cast (congrArg (fun s => (A s).Ix)
          (r.trimInput_atAnchor_zero D j i.1 Z hi))).apply_symm_apply i.2
      change (⟨r, (r.trimOrigin D j A).symm ⟨i.1, _⟩⟩ : Σ r : Item5RelativeSourceSlot m,
        ((r.atAnchor 0).trimFamily D j A).Ix) = ⟨r, v⟩
      let embed : (A (r.relativeTrimProbe D j i.1).slot).Ix →
          Σ r : Item5RelativeSourceSlot m, ((r.atAnchor 0).trimFamily D j A).Ix :=
        fun vk => ⟨r, (r.trimOrigin D j A).symm ⟨i.1, vk⟩⟩
      exact (congrArg embed hh).trans
        (congrArg (Sigma.mk r) ((r.trimOrigin D j A).symm_apply_apply v))
    exact ENNReal.le_tsum (f := fun a : {o // trimEmbed D j A Z o = ⟨r, v⟩} =>
      item5PositiveTrimRow D j F A inputPull w κ b t u a.val) ⟨o, ho⟩
  · rw [dite_eq_right hi]
    exact zero_le

end TiltedIsing.Impl.RG.Packet3
