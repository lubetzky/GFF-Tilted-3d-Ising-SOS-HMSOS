-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MarkedFieldParts
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RatioBirthCarry
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LocalBirthCarry

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MarkedFieldParts
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressTransport
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthVanishing

/-! # Fresh carry at the original marked sampler addresses -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

private theorem carryPart_cast_ratio (X Y : Item5PrimitivePrefix D) (j : ℕ)
    {p q : Item5RemainderSlot} (h : p = q) (k : Fin (p.degree / 2))
    (v : (X.addressRemainder j p).Ix) :
    Equiv.cast (congrArg (fun r => (X.markedFieldPart Y j false r).Ix) h)
        ⟨.inr (.inl k), v⟩ =
      ⟨.inr (.inl (Fin.cast (congrArg (fun r => r.degree / 2) h) k)),
        Equiv.cast (congrArg (fun r => (X.addressRemainder j r).Ix) h) v⟩ := by
  subst q
  rfl

private theorem carryPart_cast_local (X Y : Item5PrimitivePrefix D) (j : ℕ)
    {p q : Item5RemainderSlot} (h : p = q) :
    Equiv.cast (congrArg (fun r => (X.markedFieldPart Y j false r).Ix) h)
        ⟨.inr (.inr ()), ()⟩ =
      ⟨.inr (.inr ()), ()⟩ := by
  subst q
  rfl

private theorem carryPart_cast_inherited (X Y : Item5PrimitivePrefix D) (j : ℕ)
    {p q : Item5RemainderSlot} (h : p = q) (v : (X.addressRemainderChange Y j p).Ix) :
    Equiv.cast (congrArg (fun r => (X.markedFieldPart Y j false r).Ix) h)
        ⟨.inl (), v⟩ =
      ⟨.inl (), Equiv.cast (congrArg (fun r => (X.addressRemainderChange Y j r).Ix) h) v⟩ := by
  subst q
  rfl

private theorem carryPartTransport_ratio (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (u : Pt) (r : Item5RelativeSourceSlot m) (k : Fin ((r.1 + 2) / 2))
    (v : (X.addressRemainder j (r.atAnchor 0)).Ix) :
    X.markedFieldPartTransport Y j false m u r ⟨.inr (.inl k), v⟩ =
      ⟨.inr (.inl k), D.item5PositiveAddressTransport.remainder X j m u r v⟩ := by
  let p := r.atAnchor 0
  have he : X.translateMarkedFieldPart Y j u false p ⟨.inr (.inl k), v⟩ =
      ⟨.inr (.inl k), X.translateRemainder u j p v⟩ := rfl
  let h := (r.atAnchor_eq_translate_zero u).symm
  let castIndex := Equiv.cast (congrArg (fun q => (X.markedFieldPart Y j false q).Ix) h)
  have hcast := carryPart_cast_ratio X Y j h k (X.translateRemainder u j p v)
  have hk : Fin.cast (congrArg (fun q : Item5RemainderSlot => q.degree / 2) h) k = k :=
    Fin.ext rfl
  have hlabel := congrArg (fun i : Fin ((r.1 + 2) / 2) =>
    (⟨.inr (.inl i), D.item5PositiveAddressTransport.remainder X j m u r v⟩ :
      (X.markedFieldPart Y j false (r.atAnchor u)).Ix)) hk
  exact (congrArg castIndex he).trans (hcast.trans hlabel)

private theorem carryPartTransport_local (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (u : Pt) (r : Item5RelativeSourceSlot m) :
    X.markedFieldPartTransport Y j false m u r ⟨.inr (.inr ()), ()⟩ =
      ⟨.inr (.inr ()), ()⟩ := by
  let p := r.atAnchor 0
  have he : X.translateMarkedFieldPart Y j u false p ⟨.inr (.inr ()), ()⟩ =
      ⟨.inr (.inr ()), ()⟩ := rfl
  let h := (r.atAnchor_eq_translate_zero u).symm
  let castIndex := Equiv.cast (congrArg (fun q => (X.markedFieldPart Y j false q).Ix) h)
  exact (congrArg castIndex he).trans (carryPart_cast_local X Y j h)

private theorem carryPartTransport_inherited (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (u : Pt) (r : Item5RelativeSourceSlot m) (v : (X.addressRemainderChange Y j (r.atAnchor 0)).Ix) :
    X.markedFieldPartTransport Y j false m u r ⟨.inl (), v⟩ =
      ⟨.inl (), D.item5PositiveAddressTransport.marked X Y j m u r v⟩ := by
  let p := r.atAnchor 0
  have he : X.translateMarkedFieldPart Y j u false p ⟨.inl (), v⟩ =
      ⟨.inl (), X.translateRemainderChange Y u j p v⟩ := rfl
  let h := (r.atAnchor_eq_translate_zero u).symm
  let castIndex := Equiv.cast (congrArg (fun q => (X.markedFieldPart Y j false q).Ix) h)
  exact (congrArg castIndex he).trans
    (carryPart_cast_inherited X Y j h (X.translateRemainderChange Y u j p v))

/-- At a chronological birth the inherited carry coefficient vanishes.
The two remaining labels use the original old-side ratio fibre and the
local singleton fibre, with the common cutoff and segment weight. -/
theorem markedFieldCarry_birth_env_of_predecessor
    (P Q : Item5PrimitivePrefix D) (j m : ℕ) (F : Item5Cutoff)
    (τ : ℝ) (keep : List (Option ℕ) → Prop) {κ b C : ℝ} (hb : 0 ≤ b) (cap : ENNReal) :
    let X := P.replaceBefore Q j
    let Y := P.replaceBefore Q (j + 1)
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    1 + (X.history j).2 ≠ 0 →
    1 + (Y.history j).2 ≠ 0 →
    ‖(1 + (X.history j).2)⁻¹‖ ≤ 4 / 3 →
    ‖(1 + (Y.history j).2)⁻¹‖ ≤ 4 / 3 →
    (∀ e v w, ‖Y.source j e v w - X.source j e v w‖ ≤ C) →
    Env (item5RelativeOccurrenceRow (X.addressRemainder j)
      (D.item5PositiveAddressTransport.remainder X j m) F w κ b s s) cap →
    Env (item5RelativeOccurrenceRow (X.markedFieldPart Y j false)
      (X.markedFieldPartTransport Y j false m) F w κ b s t)
      (ENNReal.ofReal (3 * ‖(Y.history j).2 - (X.history j).2‖) * cap +
        if m = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
          (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) := by
  intro X Y s t w hX hY hIX hIY hC hPred
  let O := Σ r : Item5RelativeSourceSlot m, (X.markedFieldPart Y j false (r.atAnchor 0)).Ix
  let R := Σ r : Item5RelativeSourceSlot m, Fin ((r.1 + 2) / 2) ×
    (X.addressRemainder j (r.atAnchor 0)).Ix
  let ratio (a : R) : O := ⟨a.1, .inr (.inl a.2.1), a.2.2⟩
  let localTerm (r : Item5RelativeSourceSlot m) : O := ⟨r, .inr (.inr ()), ()⟩
  let row := item5RelativeOccurrenceRow (X.markedFieldPart Y j false)
    (X.markedFieldPartTransport Y j false m) F w κ b s t
  have hratio := X.ratioCarry_env_of_predecessor Y j m F w hb hX hY hIX hIY hPred
  have hlocal := X.localCarry_env_of_activity Y j m F τ keep (κ := κ) hb hC
  have hscale : t = s / 2 := infraredScale_succ D.shell j
  have hr : Env (fun u a => row u (ratio a))
      (ENNReal.ofReal (3 * ‖(Y.history j).2 - (X.history j).2‖) * cap) := by
    refine hratio.of_le (fun u ⟨r, k, v⟩ => ?_) le_rfl
    unfold row item5RelativeOccurrenceRow
    dsimp only [ratio]
    rw [carryPartTransport_ratio, hscale]
    exact le_rfl
  have hl : Env (fun u r => row u (localTerm r))
      (if m = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
        (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) := by
    refine hlocal.of_le (fun u r => ?_) le_rfl
    unfold row item5RelativeOccurrenceRow
    dsimp only [localTerm]
    rw [carryPartTransport_local, hscale]
    exact le_rfl
  have hr' := hr.fiber (out := fun u a =>
    ∑' i : {i // ratio i = a}, row u (ratio i.val)) ratio (fun _ _ => le_rfl)
  have hl' := hl.fiber (out := fun u a =>
    ∑' i : {i // localTerm i = a}, row u (localTerm i.val)) localTerm (fun _ _ => le_rfl)
  refine (hr'.add hl').of_le ?_ le_rfl
  rintro u ⟨r, (c | (k | l)), v⟩
  · cases c
    have he : row u ⟨r, .inl (), v⟩ = 0 := by
      let A := X.markedFieldPart Y j false (r.atAnchor u)
      let mass := Item5RemainderSlot.trimOccurrenceMass A F w (r.weight κ b s t u)
      let i : A.Ix := ⟨.inl (), D.item5PositiveAddressTransport.marked X Y j m u r v⟩
      have hz := P.coefficient_addressRemainderChange_eq_zero_at_birth Q j (r.atAnchor u)
        (D.item5PositiveAddressTransport.marked X Y j m u r v)
      have hc : A.coefficient i = 0 := by
        change _ * (X.addressRemainderChange Y j (r.atAnchor u)).coefficient _ = 0
        rw [hz, mul_zero]
      have hm : mass i = 0 := by
        unfold mass Item5RemainderSlot.trimOccurrenceMass
        simp only [hc, enorm_zero, zero_mul, mul_zero, ite_self]
      exact (congrArg mass (carryPartTransport_inherited X Y j m u r v)).trans hm
    exact he.le.trans zero_le
  · exact (ENNReal.le_tsum (f := fun i : {i // ratio i = ⟨r, .inr (.inl k), v⟩} =>
      row u (ratio i.val)) ⟨⟨r, k, v⟩, rfl⟩).trans (le_add_of_nonneg_right zero_le)
  · cases l
    cases v
    exact (ENNReal.le_tsum (f := fun i : {i // localTerm i = ⟨r, .inr (.inr ()), ()⟩} =>
      row u (localTerm i.val)) ⟨r, rfl⟩).trans (le_add_of_nonneg_left zero_le)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
