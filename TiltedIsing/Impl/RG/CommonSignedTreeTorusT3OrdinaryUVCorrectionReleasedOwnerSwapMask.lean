-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionReleasedOwnerSwap

/-! # The original native fast and external masks under the owner swap -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Equiv

/-- Moving the original fast mask with the two owner words preserves
all three labelled role fibres. In particular the reordered native
row still has a balanced mask with the same number of receivers. -/
theorem uvBinaryOwnerSwapSlots_mask {X : Type*} (W : Fin 2 → List X)
    (colour : X → Bool) (M : Finset (Fin (Fintype.card (FirstTreeInputSlot W)))) :
    let U := W ∘ swap 0 1
    let s := uvBinaryOwnerSwapSlots W
    let old := firstTreeChoiceRole (colour ∘ firstTreeInputSlotLabel W) M
    let new := firstTreeChoiceRole (colour ∘ firstTreeInputSlotLabel U) (M.map s.symm.toEmbedding)
    (∀ j, new (s.symm j) = old j) ∧
      ∀ role, firstTreeRoleCount new role = firstTreeRoleCount old role := by
  intro U s old new
  have hlabel (j : _) : firstTreeInputSlotLabel U (s.symm j) = firstTreeInputSlotLabel W j :=
    (uvBinaryOwnerSwapSlots_readout W (Equiv.refl _)).1 j
  have hrole (j : _) : new (s.symm j) = old j := by
    have hmem : s.symm j ∈ M.map s.symm.toEmbedding ↔ j ∈ M := by
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, s.symm.injective.eq_iff, exists_eq_right]
    simp only [new, old, firstTreeChoiceRole, Function.comp_apply, hmem, hlabel]
  refine ⟨hrole, fun role => ?_⟩
  have equiv : {j // old j = role} ≃ {j // new j = role} :=
    s.symm.subtypeEquiv fun j => Iff.of_eq (congrArg (· = role) (hrole j).symm)
  exact Fintype.card_congr equiv.symm

end TiltedIsing.Impl.RG.Packet3
