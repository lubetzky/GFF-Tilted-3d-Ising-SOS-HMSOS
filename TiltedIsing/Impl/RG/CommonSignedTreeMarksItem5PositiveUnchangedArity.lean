-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedInput

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickFieldSelection
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeWickOccurrenceMass

/-! # Arity selection for the untouched positive Wick input -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- Select one arity class in the original exterior and complete-label
windows of the untouched Wick family. -/
noncomputable def unchangedWickAddresses (X : Item5PrimitivePrefix D) (j : ℕ) (unary : Bool)
    (p : Item5RemainderSlot) : Item5AddressFamily :=
  let H : Hist j := fun k => X.history k.val
  .bind (fun _ => Finset.univ) fun π =>
    let q := p.exteriorProbe D π
    .scale q.weight (.bind (fun F =>
      (Item5UnmarkedFieldAddress.window (e := q.slot.word)
        D j (F.1.lattice j) q.slot.positions).filter fun i => decide (i.1.siblings = 0) = unary)
      fun i => i.2.addressChildren (D := D) H (X.source j) i.1.datum.mask (X.paired j).value
        (fun k => q.slot.legs (Fin.cast i.1.external_eq k))
        (fun k => q.slot.positions (Fin.cast i.1.external_eq k)) (X.addressRemainder j))

private theorem unchangedWickMass_le_arity (X : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (v : (X.addressFieldRows j p (X.addressRemainder j)).Ix) :
    Item5RemainderSlot.trimOccurrenceMass (X.addressFieldRows j p (X.addressRemainder j)) F w W v ≤
      Item5RemainderSlot.trimOccurrenceMass (X.unchangedWickAddresses j true p) F w W v +
      Item5RemainderSlot.trimOccurrenceMass (X.unchangedWickAddresses j false p) F w W v := by
  obtain ⟨π, i, v⟩ := v
  let q (π : Equiv.Perm (Fin p.degree)) := (p.exteriorProbe D π).slot
  let I (π : Equiv.Perm (Fin p.degree)) := Item5UnmarkedFieldAddress (q π).degree (q π).word
  let H : Hist j := fun k => X.history k.val
  let A (π : Equiv.Perm (Fin p.degree)) (i : I π) :=
    i.2.addressChildren (D := D) H (X.source j) i.1.datum.mask (X.paired j).value
      (fun k => (q π).legs (Fin.cast i.1.external_eq k))
      (fun k => (q π).positions (Fin.cast i.1.external_eq k)) (X.addressRemainder j)
  exact Item5AddressFamily.trimOccurrenceMass_splitLabels (L := I) (fun _ => Finset.univ)
    (fun π G => Item5UnmarkedFieldAddress.window D j (G.1.lattice j) (q π).positions)
    (fun _ i => decide (i.1.siblings = 0)) (fun π => (p.exteriorProbe D π).weight) A F w W π i v

/-- The two untouched arity envelopes control the complete Wick part of the
original sampler input, with the same recursive cutoff and segment weights. -/
theorem unchangedWick_env_of_arity (X : Item5PrimitivePrefix D)
    (j m : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    {κ b : ℝ} {unary branch : ENNReal} :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    Env (item5RelativeOccurrenceRow (m := m) (X.unchangedWickAddresses j true)
      (X.unchangedWickTransport j m) F w κ b s t) unary →
    Env (item5RelativeOccurrenceRow (m := m) (X.unchangedWickAddresses j false)
      (X.unchangedWickTransport j m) F w κ b s t) branch →
    Env (item5RelativeOccurrenceRow (m := m) (fun p => X.addressFieldRows j p (X.addressRemainder j))
      (X.unchangedWickTransport j m) F w κ b s t) (unary + branch) := by
  intro s t w hU hB
  let A (p : Item5RemainderSlot) := X.addressFieldRows j p (X.addressRemainder j)
  let I := Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix
  let pull := X.unchangedWickTransport j m
  let left : Pt → I → ENNReal :=
    item5RelativeOccurrenceRow (m := m) (X.unchangedWickAddresses j true) pull F w κ b s t
  let right : Pt → I → ENNReal :=
    item5RelativeOccurrenceRow (m := m) (X.unchangedWickAddresses j false) pull F w κ b s t
  let out : Pt → I → ENNReal := item5RelativeOccurrenceRow A pull F w κ b s t
  have hAdd := @Env.add Pt I left right unary branch hU hB
  refine @Env.of_le Pt I out _ _ _ hAdd ?_ le_rfl
  rintro u ⟨r, v⟩
  have hO := relativeOccurrenceRow_trimOccurrenceMass A pull F w κ b s t u r v
  have hU := relativeOccurrenceRow_trimOccurrenceMass
    (X.unchangedWickAddresses j true) pull F w κ b s t u r v
  have hB := relativeOccurrenceRow_trimOccurrenceMass
    (X.unchangedWickAddresses j false) pull F w κ b s t u r v
  have h := X.unchangedWickMass_le_arity j (r.atAnchor u) F w (r.weight κ b s t u) (pull u r v)
  exact hO.trans_le (h.trans_eq (congrArg₂ (· + ·) hU.symm hB.symm))

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
