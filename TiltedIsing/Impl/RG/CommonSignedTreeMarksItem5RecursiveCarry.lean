-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteExpansion

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Telescope

/-! # Recursive substitution at the identity carry and its ratio mark -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5CarryPart

variable {D : KernelChart} {j : ℕ}

/-- Expand the earlier remainder in the identity input, with the
prescribed local term on its own address. -/
noncomputable def expand (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (slot : Item5RemainderSlot) (earlier : Item5RemainderSlot → Item5FiniteExpansion) :
    Item5FiniteExpansion :=
  .bind (Finset.univ : Finset Item5CarryPart) fun
    | .inl _ => .scale ((1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2)) (earlier slot)
    | .inr _ => .single ((Item5CenteredState.localState D).prepared H Γ
        slot.word slot.degree slot.legs slot.positions)

/-- The recursive carry evaluates to the prepared input in outgoing field
units, also for an empty allocated word. -/
theorem value_expand (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (slot : Item5RemainderSlot)
    (earlier : Item5RemainderSlot → Item5FiniteExpansion)
    (he : (earlier slot).value = slot.read V) :
    (expand (D := D) H Γ slot earlier).value =
      V.prepared H Γ slot.word slot.degree slot.legs slot.positions := by
  rw [← sum_coefficient V H Γ slot, expand, Item5FiniteExpansion.value_bind]
  apply Finset.sum_congr rfl
  intro i _
  cases i <;> simp only [coefficient, he, Item5FiniteExpansion.value_scale,
    Item5FiniteExpansion.value_single]

end Item5CarryPart

namespace Item5CarryMark

variable {D : KernelChart} {j : ℕ}

/-- The earlier mark, the selected incoming inverse ratio, and the
local change remain distinct addresses under substitution. -/
noncomputable def expand (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (slot : Item5RemainderSlot) (old marked : Item5RemainderSlot → Item5FiniteExpansion) :
    Item5FiniteExpansion :=
  .bind (Finset.univ : Finset (Item5CarryMark slot)) fun
    | .inl _ => .scale ((1 + KernelChart.z H')⁻¹ ^ (slot.degree / 2)) (marked slot)
    | .inr (.inl i) =>
      .scale (item5ProductMark (fun _ => (1 + KernelChart.z H)⁻¹)
        (fun _ => (1 + KernelChart.z H')⁻¹) i) (old slot)
    | .inr (.inr _) =>
      let L := Item5CenteredState.localState D
      .single (L.prepared H' Γ' slot.word slot.degree slot.legs slot.positions -
        L.prepared H Γ slot.word slot.degree slot.legs slot.positions)

/-- The sum over the substituted carry family is the signed input difference.
The ratio mark is charged on the earlier old family, without division by an
activity or by a remainder coefficient. -/
theorem value_expand (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (slot : Item5RemainderSlot)
    (old marked : Item5RemainderSlot → Item5FiniteExpansion)
    (ho : (old slot).value = slot.read V)
    (hm : (marked slot).value = slot.read W - slot.read V) :
    (expand (D := D) H H' Γ Γ' slot old marked).value =
      W.prepared H' Γ' slot.word slot.degree slot.legs slot.positions -
        V.prepared H Γ slot.word slot.degree slot.legs slot.positions := by
  rw [← sum_coefficient V W H H' Γ Γ' slot, expand, Item5FiniteExpansion.value_bind]
  apply Finset.sum_congr rfl
  intro i _
  rcases i with _ | (_ | _) <;> simp only [coefficient, ho, hm, Item5FiniteExpansion.value_scale,
    Item5FiniteExpansion.value_single]

end Item5CarryMark

end TiltedIsing.Impl.RG.Packet3
