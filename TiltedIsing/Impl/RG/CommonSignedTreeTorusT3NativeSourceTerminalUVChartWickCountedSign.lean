-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWickCountedBlocks
import Mathlib.GroupTheory.Perm.Fin

/-! # Wick signs in the original native and planar block orders -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

private theorem wickSign_finCongr_trans
    {V : Type*} [Fintype V] [LinearOrder V] {q q' n n' L : ℕ}
    (a : GaussianOccurrenceFamily V L) (hq : q = q') (hn : n = n')
    (e : Fin (q' + q' + n') ≃ Fin L) :
    (firstTreeOccurrenceRelabel a ((finCongr (congrArg₂ (fun q n : ℕ => q + q + n) hq hn)).trans e)).wickSign =
      (firstTreeOccurrenceRelabel a e).wickSign := by
  subst q' n'
  have he : (finCongr rfl).trans e = e := Equiv.ext fun _ => rfl
  rw [he]

/-- A transported Wick sign factors into the signs of the three
occurrence blocks in the respective canonical enumerations. -/
theorem physicalT3_wickSign_eq_of_roleSlots
    {V : Type*} [Fintype V] [LinearOrder V] {N M : ℕ}
    (x : GaussianOccurrenceFamily V N) (y : GaussianOccurrenceFamily V M)
    (r : Fin N → FirstTreeFieldRole) (s : Fin M → FirstTreeFieldRole)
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
    let source := firstTreeBalancedRoleEnum r hr
    let counts := congrArg₂ (fun q n : ℕ => q + q + n) hq hn
    let target := (finCongr counts).trans (firstTreeBalancedRoleEnum s hs)
    let e := source.trans (F.trans target.symm)
    let b := B.trans (finCongr hq.symm)
    let w := W.trans (finCongr hq.symm)
    let p := A.trans (finCongr hn.symm)
    (firstTreeOccurrenceRelabel x source).wickSign =
      (Equiv.Perm.sign e : ℂ) * (firstTreeOccurrenceRelabel y target).wickSign →
    (firstTreeOccurrenceRelabel x source).wickSign =
      (Equiv.Perm.sign b : ℂ) * (Equiv.Perm.sign w : ℂ) * (Equiv.Perm.sign p : ℂ) *
        (firstTreeOccurrenceRelabel y (firstTreeBalancedRoleEnum s hs)).wickSign := by
  intro source counts target e b w p hWick
  have he : e = finSumFinEquiv.permCongr
      ((finSumFinEquiv.permCongr (b.sumCongr w)).sumCongr p) :=
    physicalT3_wickBlockPerm_eq_of_roleSlots r s hr hs F B W A hB hW hA hq hn
  have hTarget : (firstTreeOccurrenceRelabel y target).wickSign =
      (firstTreeOccurrenceRelabel y (firstTreeBalancedRoleEnum s hs)).wickSign :=
    wickSign_finCongr_trans y hq hn (firstTreeBalancedRoleEnum s hs)
  rw [hWick, he, hTarget]
  simp only [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Units.val_mul, Int.cast_mul]

end TiltedIsing.Impl.RG.Packet3
