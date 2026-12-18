-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainRotation
import Mathlib.Tactic

/-! # Contracted and receiving labels of the reference correction chains -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The slots carrying the colour of the leg, from the primitive's
initial slot through the final receiving slot. -/
@[expose] def physicalT3ChainMovingSlot (length : Fin 4 → ℕ) (black : Fin 4 → Bool)
    (l : Fin 4) (j : Fin (length l + 1)) : PhysicalT3CorrectionPairSlots length :=
  Fin.cases (Sum.inl l) (fun k => Sum.inr (⟨l,k⟩, black l)) j

/-- The terminal moving slot is the slot on which the original upper
test is evaluated. -/
@[expose] def physicalT3ChainReceivingSlot (length : Fin 4 → ℕ) (black : Fin 4 → Bool)
    (l : Fin 4) : PhysicalT3CorrectionPairSlots length :=
  physicalT3ChainMovingSlot length black l (Fin.last (length l))

/-- Each selected pair has its predecessor's moving slot and the
opposite-colour slot on the next child. Keep black first. -/
@[expose] def physicalT3ChainContractedSlot (length : Fin 4 → ℕ) (black : Fin 4 → Bool)
    (s : Σ l : Fin 4, Fin (length l)) (c : Bool) : PhysicalT3CorrectionPairSlots length :=
  if c = black s.1 then physicalT3ChainMovingSlot length black s.1 s.2.castSucc
  else Sum.inr (s,c)

/-- The unrotated role labels are primitive positions and, at each
insertion, two distinct slots in their black–white order. Turning those
reference labels into native endpoints uses the inverse of the
receiving rotation. -/
@[expose] def physicalT3ChainOccurrenceSlots (length : Fin 4 → ℕ) (black : Fin 4 → Bool) :
    (Fin 4 ⊕ ((Σ l : Fin 4, Fin (length l)) × Bool)) ≃ PhysicalT3CorrectionPairSlots length :=
  physicalT3CorrectionPairRotation length black

private theorem movingSlot_eq {length : Fin 4 → ℕ} {black : Fin 4 → Bool}
    (l : Fin 4) (j : Fin (length l + 1)) :
    (physicalT3_correctionPairSlotsEquiv length black)
        (physicalT3ChainMovingSlot length black l j) = ⟨l, Sum.inl j⟩ := by
  induction j using Fin.cases with
  | zero => rfl
  | succ j => simp [physicalT3ChainMovingSlot, physicalT3_correctionPairSlotsEquiv]

private theorem occurrenceSlots_conj (length : Fin 4 → ℕ) (black : Fin 4 → Bool)
    (k : PhysicalT3CorrectionPairSlots length) :
    physicalT3_correctionPairSlotsEquiv length black
        (physicalT3ChainOccurrenceSlots length black k) =
      (physicalT3CorrectionChainRotation length).symm
        (physicalT3_correctionPairSlotsEquiv length black k) := by
  simp only [physicalT3ChainOccurrenceSlots, physicalT3CorrectionPairRotation,
    Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- Native receiving labels specify the last moving slot on each leg,
including the unattached primitive slot of a length-zero chain. -/
theorem physicalT3_chainOccurrenceSlots_receiving (length : Fin 4 → ℕ) (black : Fin 4 → Bool)
    (l : Fin 4) :
    physicalT3ChainOccurrenceSlots length black (Sum.inl l) =
      physicalT3ChainReceivingSlot length black l := by
  let e := physicalT3_correctionPairSlotsEquiv length black
  apply e.injective
  rw [physicalT3ChainReceivingSlot, show e (physicalT3ChainMovingSlot length black l
    (Fin.last (length l))) = ⟨l, Sum.inl (Fin.last (length l))⟩ from movingSlot_eq ..]
  apply (physicalT3CorrectionChainRotation length).injective
  rw [physicalT3_chainRotation_apply_last]
  dsimp only [e]
  rw [occurrenceSlots_conj, Equiv.apply_symm_apply]
  rfl

/-- The two labels at an insertion are exactly the selected pair's
original black and white occurrences. -/
theorem physicalT3_chainOccurrenceSlots_contracted (length : Fin 4 → ℕ) (black : Fin 4 → Bool)
    (s : Σ l : Fin 4, Fin (length l)) (c : Bool) :
    physicalT3ChainOccurrenceSlots length black (Sum.inr (s,c)) =
      physicalT3ChainContractedSlot length black s c := by
  let e := physicalT3_correctionPairSlotsEquiv length black
  obtain ⟨l,j⟩ := s
  apply e.injective
  apply (physicalT3CorrectionChainRotation length).injective
  dsimp only [e]
  rw [occurrenceSlots_conj, Equiv.apply_symm_apply]
  by_cases hc : c = black l
  · subst c
    have h : e (Sum.inr (⟨l,j⟩,black l)) = ⟨l,Sum.inl j.succ⟩ := by
      simp [e, physicalT3_correctionPairSlotsEquiv]
    rw [h]
    change _ = (physicalT3CorrectionChainRotation length)
      (e (if black l = black l then physicalT3ChainMovingSlot length black l j.castSucc
        else Sum.inr (⟨l,j⟩,black l)))
    rw [if_pos rfl, show e (physicalT3ChainMovingSlot length black l j.castSucc) =
      ⟨l,Sum.inl j.castSucc⟩ from movingSlot_eq .., physicalT3_chainRotation_apply_link]
  · have h : e (Sum.inr (⟨l,j⟩,c)) = ⟨l,Sum.inr j⟩ := by
      simp [e, physicalT3_correctionPairSlotsEquiv, hc]
    change _ = (physicalT3CorrectionChainRotation length)
      (e (if c = black l then physicalT3ChainMovingSlot length black l j.castSucc
        else Sum.inr (⟨l,j⟩,c)))
    rw [if_neg hc, h]
    rfl

/-- All original slots are recovered uniquely from the two slots on
each selected edge together with the four receiving labels. -/
theorem physicalT3_chainOccurrenceSlots_bijective (length : Fin 4 → ℕ) (black : Fin 4 → Bool) :
    Function.Bijective
      (Sum.elim (physicalT3ChainReceivingSlot length black)
        (fun k : (Σ l : Fin 4, Fin (length l)) × Bool =>
          physicalT3ChainContractedSlot length black k.1 k.2)) := by
  convert (physicalT3ChainOccurrenceSlots length black).bijective using 1
  funext k
  cases k with
  | inl l => exact (physicalT3_chainOccurrenceSlots_receiving length black l).symm
  | inr p => exact (physicalT3_chainOccurrenceSlots_contracted length black p.1 p.2).symm

end TiltedIsing.Impl.RG.Packet3
