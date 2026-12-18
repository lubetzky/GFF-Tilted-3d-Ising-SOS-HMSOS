-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainLabels
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainTree
import Mathlib.Tactic

/-! # Arrangement of reference chain labels in native child words -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- Contracted labels use separate black and white blocks. Receiving
labels follow those blocks in the original order of the upper slots. -/
@[expose] def physicalT3ChainGroupedLabels {length : Fin 4 → ℕ} {n : ℕ}
    (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n) :
    PhysicalT3CorrectionPairSlots length ≃ Fin (n+n+4) where
  toFun
    | .inl l => Fin.natAdd (n+n) l
    | .inr (s, true) => Fin.castAdd 4 (Fin.castAdd n (edge s))
    | .inr (s, false) => Fin.castAdd 4 (Fin.natAdd n (edge s))
  invFun k := Fin.addCases
    (Fin.addCases (fun j => Sum.inr (edge.symm j, true))
      (fun j => Sum.inr (edge.symm j, false))) Sum.inl k
  left_inv := by
    rintro (l | ⟨s,c⟩)
    · exact Fin.addCases_right l
    · cases c <;> simp only [Fin.addCases_left, Fin.addCases_right, Equiv.symm_apply_apply]
  right_inv := by
    intro k
    refine Fin.addCases (m := n+n) (n := 4) ?_ ?_ k
    · intro j
      refine Fin.addCases ?_ ?_ j <;> intro i <;>
        simp only [Fin.addCases_left, Fin.addCases_right, Equiv.apply_symm_apply]
    · intro l
      simp only [Fin.addCases_right]

/-- Native grouped labels decode to their actual child slots through
the reference receiving rotation. The numbering of selected edges
is independent of the order of the children. -/
@[expose] def physicalT3ChainGroupedSlots {length : Fin 4 → ℕ} {n : ℕ}
    (black : Fin 4 → Bool) (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n) :
    Fin (n+n+4) ≃ PhysicalT3CorrectionPairSlots length :=
  (physicalT3ChainGroupedLabels edge).symm.trans (physicalT3ChainOccurrenceSlots length black)

/-- The four receiving labels decode in upper order. -/
theorem physicalT3_chainGroupedSlots_receiving {length : Fin 4 → ℕ} {n : ℕ}
    (black : Fin 4 → Bool) (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n) (l : Fin 4) :
    physicalT3ChainGroupedSlots black edge (Fin.natAdd (n+n) l) =
      physicalT3ChainReceivingSlot length black l := by
  rw [← physicalT3_chainOccurrenceSlots_receiving]
  exact congrArg (physicalT3ChainOccurrenceSlots length black)
    ((physicalT3ChainGroupedLabels edge).symm_apply_apply (.inl l))

/-- Both original occurrences of a step decode from the same edge index. -/
theorem physicalT3_chainGroupedSlots_contracted {length : Fin 4 → ℕ} {n : ℕ}
    (black : Fin 4 → Bool) (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n)
    (s : Σ l : Fin 4, Fin (length l)) (c : Bool) :
    physicalT3ChainGroupedSlots black edge (Fin.castAdd 4
      (if c then Fin.castAdd n (edge s) else Fin.natAdd n (edge s))) =
      physicalT3ChainContractedSlot length black s c := by
  rw [← physicalT3_chainOccurrenceSlots_contracted]
  cases c
  · rw [if_neg Bool.false_ne_true]
    exact congrArg (physicalT3ChainOccurrenceSlots length black)
      ((physicalT3ChainGroupedLabels edge).symm_apply_apply (.inr (s,false)))
  · rw [if_pos rfl]
    exact congrArg (physicalT3ChainOccurrenceSlots length black)
      ((physicalT3ChainGroupedLabels edge).symm_apply_apply (.inr (s,true)))

/-- The owner of an original slot. Qualification by the reference
step keeps the two slots distinct even at coinciding coordinates. -/
@[expose] def physicalT3ChainSlotOwner {length : Fin 4 → ℕ} :
    PhysicalT3CorrectionPairSlots length → PhysicalT3ReferenceChainVertex length
  | .inl _ => none
  | .inr (s,_) => some s

private theorem movingSlot_owner {length : Fin 4 → ℕ} (black : Fin 4 → Bool)
    (l : Fin 4) (j : Fin (length l + 1)) :
    physicalT3ChainSlotOwner (physicalT3ChainMovingSlot length black l j) =
      Fin.cases none (fun k => some ⟨l,k⟩) j := by
  induction j using Fin.cases <;> rfl

private theorem map_cases {A : Type*} {k : ℕ}
    (f : Fin k → A) (j : Fin (k+1)) :
    (Fin.cases (motive := fun _ => Option (Fin k)) none (fun i => some i) j).map f =
      Fin.cases (motive := fun _ => Option A) none (fun i => some (f i)) j := by
  induction j using Fin.cases <;> rfl

private theorem castSucc_cases {k : ℕ} (j : Fin k) :
    Fin.cases none (fun i : Fin k => some i) j.castSucc =
      if h : j.val = 0 then none else some (⟨j.val-1, by have := j.isLt; omega⟩ : Fin k) := by
  cases k with
  | zero => exact j.elim0
  | succ k =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [show (Fin.succ j).castSucc = Fin.succ j.castSucc from Fin.ext rfl]
      simp only [Fin.cases_succ, Fin.val_succ, Nat.succ_ne_zero, dite_false]
      rfl

/-- The selected moving occurrence belongs to the parent child and the
opposite-colour occurrence belongs to the insertion itself. -/
theorem physicalT3_chainContractedSlot_owner {length : Fin 4 → ℕ}
    (black : Fin 4 → Bool) (s : Σ l : Fin 4, Fin (length l)) (c : Bool) :
    physicalT3ChainSlotOwner (physicalT3ChainContractedSlot length black s c) =
      if c = black s.1 then physicalT3ReferenceChainParent (some s) else some s := by
  rw [physicalT3ChainContractedSlot]
  split_ifs
  · obtain ⟨l,j⟩ := s
    rw [movingSlot_owner]
    simp only [physicalT3ReferenceChainParent]
    rw [← map_cases (fun k : Fin (length l) => (⟨l,k⟩ : Σ l : Fin 4, Fin (length l))), castSucc_cases]
    split_ifs <;> rfl
  · rfl

/-- The selected upper occurrence is owned by the last child of a chain
or by the primitive when the length is zero. -/
theorem physicalT3_chainReceivingSlot_owner {length : Fin 4 → ℕ}
    (black : Fin 4 → Bool) (l : Fin 4) :
    physicalT3ChainSlotOwner (physicalT3ChainReceivingSlot length black l) =
      physicalT3ReferenceChainReceiving length l := by
  rw [physicalT3ChainReceivingSlot, movingSlot_owner, physicalT3ReferenceChainReceiving]
  have hlast (k : ℕ) :
      Fin.cases none (fun j : Fin k => some j) (Fin.last k) =
        (if h : 0 < k then some (⟨k-1, by omega⟩ : Fin k) else none) := by
    cases k with
    | zero => rfl
    | succ k =>
      rw [show Fin.last (k+1) = (Fin.last k).succ from Fin.ext rfl, Fin.cases_succ,
        dif_pos (Nat.succ_pos _)]
      rfl
  rw [← map_cases (fun k : Fin (length l) => (⟨l,k⟩ : Σ l : Fin 4, Fin (length l))), hlast]
  split_ifs <;> rfl

end TiltedIsing.Impl.RG.Packet3
