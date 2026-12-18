-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainLayout
import Mathlib.Tactic

/-! # The labelled orbit as an ordered family of original chain slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The original complete degree is four at the primitive and two at
each insertion. The datum records the complete degree minus two. -/
@[expose] def physicalT3ChainChildDegree {length : Fin 4 → ℕ}
    {n : ℕ} (label : PhysicalT3ReferenceChainVertex length ≃ Fin (n+1))
    (i : Fin (n+1)) : ℕ :=
  (label.symm i).elim 2 (fun _ => 0)

/-- Original child slots before the within-child permutations. -/
@[expose] def physicalT3ChainOwnerSlots (length : Fin 4 → ℕ) :
    (Σ v : PhysicalT3ReferenceChainVertex length, Fin (v.elim 2 (fun _ => 0) + 2))
      ≃ PhysicalT3CorrectionPairSlots length where
  toFun
    | ⟨.none, j⟩ => .inl j
    | ⟨.some s, j⟩ => .inr (s, decide (j = 0))
  invFun
    | .inl l => ⟨none, l⟩
    | .inr (s, c) => ⟨some s, if c then 0 else 1⟩
  left_inv := by
    rintro ⟨v,j⟩
    cases v with
    | none => rfl
    | some s =>
      change Fin 2 at j
      fin_cases j <;> rfl
  right_inv := by
    rintro (l | ⟨s,c⟩)
    · rfl
    · cases c <;> rfl

/-- The within-child permutation of the original slots at a reference role. -/
@[expose] def physicalT3ChainRolePerm {length : Fin 4 → ℕ} {n : ℕ}
    (orb : PhysicalT3LabelledCorrectionOrbit length n) :
    (v : PhysicalT3ReferenceChainVertex length) → Equiv.Perm (Fin (v.elim 2 (fun _ => 0) + 2))
  | none => orb.2.1
  | some s => orb.2.2 s

/-- Child placements and within-child permutations give the order
of all distinct original slots in the native child words. -/
@[expose] def physicalT3ChainChildSlots {length : Fin 4 → ℕ} {n : ℕ}
    (orb : PhysicalT3LabelledCorrectionOrbit length n) :
    (Σ i : Fin (n+1), Fin (physicalT3ChainChildDegree orb.1 i + 2)) ≃
      PhysicalT3CorrectionPairSlots length :=
  let Slots (v : PhysicalT3ReferenceChainVertex length) := Fin (v.elim 2 (fun _ => 0) + 2)
  (Equiv.sigmaCongrLeft (β := Slots) orb.1.symm).trans
    ((Equiv.sigmaCongrRight (physicalT3ChainRolePerm orb)).trans (physicalT3ChainOwnerSlots length))

/-- Read a placed slot in its reference child. -/
theorem physicalT3_chainChildSlots_apply {length : Fin 4 → ℕ} {n : ℕ}
    (orb : PhysicalT3LabelledCorrectionOrbit length n)
    (i : Fin (n+1)) (j : Fin (physicalT3ChainChildDegree orb.1 i + 2)) :
    physicalT3ChainChildSlots orb ⟨i,j⟩ = physicalT3ChainOwnerSlots length
      ⟨orb.1.symm i, physicalT3ChainRolePerm orb (orb.1.symm i) j⟩ :=
  rfl

/-- A child slot in the orbit is still owned by the corresponding
reference vertex. -/
theorem physicalT3_chainChildSlots_owner {length : Fin 4 → ℕ} {n : ℕ}
    (orb : PhysicalT3LabelledCorrectionOrbit length n)
    (i : Σ i : Fin (n+1), Fin (physicalT3ChainChildDegree orb.1 i + 2)) :
    physicalT3ChainSlotOwner (physicalT3ChainChildSlots orb i) = orb.1.symm i.1 := by
  obtain ⟨i,j⟩ := i
  have h (v : PhysicalT3ReferenceChainVertex length)
      (k : Fin (v.elim 2 (fun _ => 0) + 2)) :
      physicalT3ChainSlotOwner (physicalT3ChainOwnerSlots length ⟨v,k⟩) = v := by
    cases v <;> rfl
  let Slots (v : PhysicalT3ReferenceChainVertex length) := Fin (v.elim 2 (fun _ => 0) + 2)
  change physicalT3ChainSlotOwner
    (physicalT3ChainOwnerSlots length ⟨orb.1.symm i, physicalT3ChainRolePerm orb (orb.1.symm i) j⟩) = _
  exact h _ _

/-- The complete order on grouped occurrence labels can be passed
directly to the canonical native datum constructor. -/
@[expose] def physicalT3ChainChildOrder {length : Fin 4 → ℕ} {n : ℕ}
    (black : Fin 4 → Bool) (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n)
    (orb : PhysicalT3LabelledCorrectionOrbit length n) :
    (Σ i : Fin (n+1), Fin (physicalT3ChainChildDegree orb.1 i + 2)) ≃ Fin (n+n+4) :=
  (physicalT3ChainChildSlots orb).trans (physicalT3ChainGroupedSlots black edge).symm

/-- Passing through grouped labels recovers the child label even if
several original occurrences have identical field coordinates. -/
theorem physicalT3_chainChildOrder_owner {length : Fin 4 → ℕ} {n : ℕ}
    (black : Fin 4 → Bool) (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n)
    (orb : PhysicalT3LabelledCorrectionOrbit length n) (k : Fin (n+n+4)) :
    ((physicalT3ChainChildOrder black edge orb).symm k).1 =
      orb.1 (physicalT3ChainSlotOwner (physicalT3ChainGroupedSlots black edge k)) := by
  let v := (physicalT3ChainChildSlots orb).symm (physicalT3ChainGroupedSlots black edge k)
  change v.1 = _
  have hv := physicalT3_chainChildSlots_owner orb v
  rw [show physicalT3ChainChildSlots orb v = physicalT3ChainGroupedSlots black edge k from
    Equiv.apply_symm_apply _ _] at hv
  rw [hv, Equiv.apply_symm_apply]

end TiltedIsing.Impl.RG.Packet3
