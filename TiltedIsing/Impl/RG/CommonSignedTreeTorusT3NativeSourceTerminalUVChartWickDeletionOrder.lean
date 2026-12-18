-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWickScalar
import TiltedIsing.Impl.RG.JetKernelOneStepHistorySlots

/-! # Readback of the planar deletion history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- Use the original planar deletion history in the signed scalar
transport by checking its two selected lists in their given order. -/
theorem physicalT3_outerBBFProduct_reindex_of_selectedSlots
    {V : Type*} [Fintype V] [LinearOrder V] {q n k : ℕ}
    (a a' : GaussianOccurrenceFamily V (q + q + n))
    (b w : Equiv.Perm (Fin q)) (p : Equiv.Perm (Fin n))
    (hb : a'.blackVertex = a.blackVertex ∘ b)
    (hw : a'.whiteVertex = a.whiteVertex ∘ w)
    (hs : a'.wickSign = (b.sign : ℂ) * (w.sign : ℂ) * (p.sign : ℂ) * a.wickSign)
    (C : Matrix (Fin q) (Fin q) ℂ) (S : Finset (ForestPair V))
    (h H : ContractionHistory q S.toList.length)
    (hBlack : contractionHistoryBlack H = (contractionHistoryBlack h).map b)
    (hWhite : contractionHistoryWhite H = (contractionHistoryWhite h).map w)
    (z : ℂ) (amp : Fin k → ℂ) :
    outerBBFProduct S a'.blackVertex a'.whiteVertex h (z * a'.wickSign * (contractionHistorySign h : ℂ))
      amp (C.submatrix b w) =
      (p.sign : ℂ) * outerBBFProduct S a.blackVertex a.whiteVertex H
        (z * a.wickSign * (contractionHistorySign H : ℂ)) amp C := by
  let H₀ := physicalT3DeletionRelabel S.toList.length q b w h
  have hSelected := physicalT3DeletionRelabel_selected b w h
  have hH : H = H₀ :=
    jetKernelOneStep_history_slots_injective
      (Prod.ext (hBlack.trans hSelected.1.symm) (hWhite.trans hSelected.2.symm))
  rw [hH]
  exact physicalT3_outerBBFProduct_reindex_of_wickSign a a' b w p hb hw hs C S h z amp

end TiltedIsing.Impl.RG.Packet3
