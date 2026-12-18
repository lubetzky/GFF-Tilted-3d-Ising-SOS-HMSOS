-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredRemainderAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredRegularChild

import Mathlib.Tactic

/-! # The chronological addresses of the carried input

The carried term has exactly one earlier coefficient query for an
inherited difference or a marked incoming normalization. A local mark
terminates at its prescribed coefficient.
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5CenteredState

variable {D : KernelChart} {j : ℕ}

/-- The identity input separates into its normalized remainder and its
prescribed local part on either chart, including the ordinary empty word. -/
theorem prepared_eq_remainder_add_local (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (slot : Item5RemainderSlot) :
    V.prepared H Γ slot.word slot.degree slot.legs slot.positions =
      (1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2) * slot.read V +
        (localState D).prepared H Γ slot.word slot.degree slot.legs slot.positions := by
  rcases slot with ⟨e, n, a, x⟩
  cases e with
  | nil =>
    by_cases hj : j = 0 <;>
      simp only [prepared, KernelChart.sourceInput, KernelChart.input, ordinaryInput,
        Item5RemainderSlot.read, remainder, localState, hj, ite_true, ite_false,
        JetKernel.add, JetKernel.normalize, JetKernel.smul, JetKernel.zero] <;> ring
  | cons e es =>
    simp only [prepared, KernelChart.sourceInput, Item5RemainderSlot.read, localState, remainder,
      sourceRGRawAdd, sourceRGRawNormalize, mul_zero, zero_add]

end Item5CenteredState

/-- An unchanged identity input descends to the earlier coefficient or
terminates at the prescribed local part. -/
abbrev Item5CarryPart := Unit ⊕ Unit

namespace Item5CarryPart

variable {D : KernelChart} {j : ℕ}

/-- Evaluate either contribution of the carried input. -/
noncomputable def coefficient (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (slot : Item5RemainderSlot) :
    Item5CarryPart → ℂ
  | .inl _ => (1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2) * slot.read V
  | .inr _ => (Item5CenteredState.localState D).prepared H Γ
      slot.word slot.degree slot.legs slot.positions

/-- The two addresses recover the corresponding ordinary or sourced
identity input, before applying a remainder probe. -/
theorem sum_coefficient (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (slot : Item5RemainderSlot) :
    (∑ i : Item5CarryPart, coefficient V H Γ slot i) =
      V.prepared H Γ slot.word slot.degree slot.legs slot.positions := by
  rw [Fintype.sum_sum_type, V.prepared_eq_remainder_add_local]
  simp only [Fintype.sum_unique, coefficient]

end Item5CarryPart

/-- The inherited carry, a selected factor of the incoming denominator,
or the direct change of local coefficients. -/
abbrev Item5CarryMark (slot : Item5RemainderSlot) := Unit ⊕ (Fin (slot.degree / 2) ⊕ Unit)

namespace Item5CarryMark

variable {D : KernelChart} {j : ℕ}

/-- The incoming ratio term multiplies the old earlier query. At a later
shell its distinguished denominator factor vanishes with the ratio change. -/
noncomputable def coefficient (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (slot : Item5RemainderSlot) :
    Item5CarryMark slot → ℂ
  | .inl _ =>
    (1 + KernelChart.z H')⁻¹ ^ (slot.degree / 2) * (slot.read W - slot.read V)
  | .inr (.inl i) =>
    item5ProductMark (fun _ => (1 + KernelChart.z H)⁻¹)
      (fun _ => (1 + KernelChart.z H')⁻¹) i * slot.read V
  | .inr (.inr _) =>
    let L := Item5CenteredState.localState D
    L.prepared H' Γ' slot.word slot.degree slot.legs slot.positions -
      L.prepared H Γ slot.word slot.degree slot.legs slot.positions

/-- The marked carry reassembles as an exact chronological difference.
No division by the selected remainder or a marked activity enters. -/
theorem sum_coefficient (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (slot : Item5RemainderSlot) :
    (∑ i : Item5CarryMark slot, coefficient V W H H' Γ Γ' slot i) =
      W.prepared H' Γ' slot.word slot.degree slot.legs slot.positions -
        V.prepared H Γ slot.word slot.degree slot.legs slot.positions := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
    W.prepared_eq_remainder_add_local, V.prepared_eq_remainder_add_local]
  simp only [Fintype.sum_unique, coefficient, ← Finset.sum_mul]
  rw [← item5_product_sub_eq, Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

end Item5CarryMark

end TiltedIsing.Impl.RG.Packet3
