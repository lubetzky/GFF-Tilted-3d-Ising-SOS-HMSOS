-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionReleasedOwnerSwapMask

/-! # Transport the canonical role blocks of the native owner swap -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Equiv

/-- An occurrence equivalence that preserves roles induces the reordering
of each canonical role block. The common index size is the old role count. -/
@[expose] noncomputable def uvRoleFibreTransport {N M n : ℕ}
    (a : Fin N → FirstTreeFieldRole) (b : Fin M → FirstTreeFieldRole)
    (e : Fin N ≃ Fin M) (he : ∀ i, b (e i) = a i) (r : FirstTreeFieldRole)
    (ha : firstTreeRoleCount a r = n) (hb : firstTreeRoleCount b r = n) :
    Perm (Fin n) :=
  ((firstTreeRoleFibreEnum a r ha).trans
    (e.subtypeEquiv (fun i => Iff.of_eq (congrArg (· = r) (he i).symm)))).trans
      (firstTreeRoleFibreEnum b r hb).symm

/-- In the original slot carrier each block permutation is the given
occurrence transport, even when several slots read the same label. -/
theorem uvRoleFibreTransport_slot {N M n : ℕ}
    (a : Fin N → FirstTreeFieldRole) (b : Fin M → FirstTreeFieldRole)
    (e : Fin N ≃ Fin M) (he : ∀ i, b (e i) = a i) (r : FirstTreeFieldRole)
    (ha : firstTreeRoleCount a r = n) (hb : firstTreeRoleCount b r = n) (i : Fin n) :
    (firstTreeRoleFibreEnum b r hb (uvRoleFibreTransport a b e he r ha hb i)).val =
      e (firstTreeRoleFibreEnum a r ha i).val := by
  simp [uvRoleFibreTransport]

/-- The transported slots retain their labels and exchange their owners
under the actual binary mask. Each clause applies to any of the three
roles, using the canonical enumeration of the corresponding fibre. -/
theorem uvBinaryOwnerSwapSlots_roleFibre {X : Type*} (W : Fin 2 → List X)
    (colour : X → Bool) (mask : Finset (Fin (Fintype.card (FirstTreeInputSlot W))))
    (r : FirstTreeFieldRole) :
    let U := W ∘ swap 0 1
    let s := uvBinaryOwnerSwapSlots W
    let old := firstTreeChoiceRole (colour ∘ firstTreeInputSlotLabel W) mask
    let new := firstTreeChoiceRole (colour ∘ firstTreeInputSlotLabel U) (mask.map s.symm.toEmbedding)
    let h := uvBinaryOwnerSwapSlots_mask W colour mask
    let p := uvRoleFibreTransport old new s.symm h.1 r rfl (h.2 r)
    ∀ i, let x := (firstTreeRoleFibreEnum old r rfl i).val
         let y := (firstTreeRoleFibreEnum new r (h.2 r) (p i)).val
         firstTreeInputSlotLabel U y = firstTreeInputSlotLabel W x ∧
           swap 0 1 ((firstTreeInputSlotEnum U y).1) = (firstTreeInputSlotEnum W x).1 := by
  intro U s old new h p i x y
  have hy : y = s.symm x := uvRoleFibreTransport_slot old new s.symm h.1 r rfl (h.2 r) i
  have hs := uvBinaryOwnerSwapSlots_readout W (Equiv.refl _)
  rw [hy]
  exact ⟨hs.1 x, hs.2.1 x⟩

end TiltedIsing.Impl.RG.Packet3
