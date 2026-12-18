-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesRoleSupport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWickBlocks

/-! # Signed Wick block transport in the native history's finite coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The transported black, white and external slots determine the
permutation between the canonical balanced enumerations. -/
theorem physicalT3_wickBlockPerm_eq_of_roleSlots
    {N M : ℕ} (r : Fin N → FirstTreeFieldRole) (s : Fin M → FirstTreeFieldRole)
    (hr : firstTreeRoleCount r .fastWhite = firstTreeRoleCount r .fastBlack)
    (hs : firstTreeRoleCount s .fastWhite = firstTreeRoleCount s .fastBlack)
    (F : Fin N ≃ Fin M)
    (B W : Fin (firstTreeRoleCount r .fastBlack) ≃ Fin (firstTreeRoleCount s .fastBlack))
    (A : Fin (firstTreeRoleCount r .external) ≃ Fin (firstTreeRoleCount s .external))
    (hB : ∀ j, F (firstTreeRoleBlackSlot r hr j) = firstTreeRoleBlackSlot s hs (B j))
    (hW : ∀ j, F (firstTreeRoleWhiteSlot r hr j) = firstTreeRoleWhiteSlot s hs (W j))
    (hA : ∀ j, F (firstTreeRoleExternalSlot r hr j) = firstTreeRoleExternalSlot s hs (A j))
    (hq : firstTreeRoleCount r .fastBlack = firstTreeRoleCount s .fastBlack)
    (hn : firstTreeRoleCount r .external = firstTreeRoleCount s .external) :
    let counts := congrArg₂ (fun q n : ℕ => q + q + n) hq hn
    let target := (finCongr counts).trans (firstTreeBalancedRoleEnum s hs)
    let b := B.trans (finCongr hq.symm)
    let w := W.trans (finCongr hq.symm)
    let a := A.trans (finCongr hn.symm)
    (firstTreeBalancedRoleEnum r hr).trans (F.trans target.symm) =
      finSumFinEquiv.permCongr ((finSumFinEquiv.permCongr (b.sumCongr w)).sumCongr a) := by
  intro counts target b w a
  apply physicalT3_wickBlockPerm_eq_of_slots
  · intro j
    apply target.injective
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [show firstTreeBalancedRoleEnum r hr _ = firstTreeRoleBlackSlot r hr j from rfl, hB]
    apply congrArg (firstTreeBalancedRoleEnum s hs)
    apply Fin.ext
    simp only [finCongr_apply, b, Equiv.trans_apply, Fin.val_cast, Fin.val_castAdd]
  · intro j
    apply target.injective
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [show firstTreeBalancedRoleEnum r hr _ = firstTreeRoleWhiteSlot r hr j from rfl, hW]
    apply congrArg (firstTreeBalancedRoleEnum s hs)
    apply Fin.ext
    simp only [finCongr_apply, w, Equiv.trans_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, hq]
  · intro j
    apply target.injective
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [show firstTreeBalancedRoleEnum r hr _ = firstTreeRoleExternalSlot r hr j from rfl, hA]
    apply congrArg (firstTreeBalancedRoleEnum s hs)
    apply Fin.ext
    simp only [finCongr_apply, a, Equiv.trans_apply, Fin.val_cast, Fin.val_natAdd, hq]

end TiltedIsing.Impl.RG.Packet3
