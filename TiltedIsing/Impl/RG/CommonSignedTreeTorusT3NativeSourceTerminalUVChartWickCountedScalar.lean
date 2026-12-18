-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWickDeletionOrder

/-! # Signed fast factors with distinct native and planar count indices -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- Reindex the original fast factors at their own black and white
counts. The signs of the transported deletion lists cancel the signs
of the two contracted blocks. -/
theorem physicalT3_outerBBFProduct_reindex_of_countedSlots
    {V : Type*} [Fintype V] [LinearOrder V] {q q' n n' k : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + n))
    (a' : GaussianOccurrenceFamily V (q' + q' + n'))
    (hq : q = q') (hn : n = n')
    (B W : Fin q ≃ Fin q') (A : Fin n ≃ Fin n')
    (hb : a.blackVertex = a'.blackVertex ∘ B)
    (hw : a.whiteVertex = a'.whiteVertex ∘ W)
    (C : Matrix (Fin q') (Fin q') ℂ) (S S' : Finset (ForestPair V)) (hS : S' = S)
    (h : ContractionHistory q S.toList.length) (H : ContractionHistory q' S'.toList.length)
    (hBlack : contractionHistoryBlack H = (contractionHistoryBlack h).map B)
    (hWhite : contractionHistoryWhite H = (contractionHistoryWhite h).map W)
    (z : ℂ) (amp : Fin k → ℂ) :
    let b := B.trans (finCongr hq.symm)
    let w := W.trans (finCongr hq.symm)
    let p := A.trans (finCongr hn.symm)
    a.wickSign = (Equiv.Perm.sign b : ℂ) * (Equiv.Perm.sign w : ℂ) * (Equiv.Perm.sign p : ℂ) * a'.wickSign →
    outerBBFProduct S a.blackVertex a.whiteVertex h
      (z * a.wickSign * (contractionHistorySign h : ℂ)) amp (C.submatrix B W) =
      (Equiv.Perm.sign p : ℂ) * outerBBFProduct S' a'.blackVertex a'.whiteVertex H
        (z * a'.wickSign * (contractionHistorySign H : ℂ)) amp C := by
  subst q' n' S'
  intro b w p hs
  have hb' : b = B := Equiv.ext fun _ => rfl
  have hw' : w = W := Equiv.ext fun _ => rfl
  have hp' : p = A := Equiv.ext fun _ => rfl
  rw [hb', hw', hp'] at hs
  rw [hp']
  exact physicalT3_outerBBFProduct_reindex_of_selectedSlots a' a B W A hb hw hs C S h H
    hBlack hWhite z amp

end TiltedIsing.Impl.RG.Packet3
