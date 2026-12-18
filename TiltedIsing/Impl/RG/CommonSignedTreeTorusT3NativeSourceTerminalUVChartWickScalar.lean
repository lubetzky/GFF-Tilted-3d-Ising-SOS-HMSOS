-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3DeletionChannel
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterWinding
import Mathlib.Tactic.Ring

/-! # Signed BBF factors before exterior alternation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- Transport the allocated scalar before multiplying by the ordered
receiving word. The two fast permutation signs cancel with those of
the deletion channel. The exterior permutation sign remains. -/
theorem physicalT3_outerBBFProduct_reindex_of_wickSign
    {V : Type*} [Fintype V] [LinearOrder V] {q n k : ℕ}
    (a a' : GaussianOccurrenceFamily V (q + q + n))
    (b w : Equiv.Perm (Fin q)) (p : Equiv.Perm (Fin n))
    (hb : a'.blackVertex = a.blackVertex ∘ b)
    (hw : a'.whiteVertex = a.whiteVertex ∘ w)
    (hs : a'.wickSign = (b.sign : ℂ) * (w.sign : ℂ) * (p.sign : ℂ) * a.wickSign)
    (C : Matrix (Fin q) (Fin q) ℂ) (S : Finset (ForestPair V))
    (h : ContractionHistory q S.toList.length) (z : ℂ) (amp : Fin k → ℂ) :
    let H := physicalT3DeletionRelabel S.toList.length q b w h
    outerBBFProduct S a'.blackVertex a'.whiteVertex h (z * a'.wickSign * (contractionHistorySign h : ℂ))
      amp (C.submatrix b w) =
      (p.sign : ℂ) * outerBBFProduct S a.blackVertex a.whiteVertex H
        (z * a.wickSign * (contractionHistorySign H : ℂ)) amp C := by
  intro H
  have sign_sq (s : ℤˣ) : (s : ℂ) * (s : ℂ) = 1 := by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  let B : ℂ := b.sign
  let W : ℂ := w.sign
  let P : ℂ := p.sign
  let old : ℂ := contractionHistorySign h
  let new : ℂ := contractionHistorySign H
  let X := contractionCovarianceProduct (C.submatrix b w) h *
    outerResidualIntegral S (a.blackVertex ∘ b) (a.whiteVertex ∘ w) h (C.submatrix b w)
  let Y := contractionCovarianceProduct C H * outerResidualIntegral S a.blackVertex a.whiteVertex H C
  have hc : new * X = old * B * W * Y := by
    simpa only [H, X, Y, new, old, B, W, mul_assoc] using
      physicalT3DeletionRelabel_signed_channel S b w a.blackVertex a.whiteVertex C h
  have hn : new * new = 1 := sign_sq _
  have ho : old * old = 1 := sign_sq _
  have hB : B * B = 1 := sign_sq _
  have hW : W * W = 1 := sign_sq _
  have hf : B * W * old * X = new * Y := by
    calc
      _ = B * W * old * (new * X) * new := by
        calc
          _ = (B * W * old * X) * (new * new) := by rw [hn, mul_one]
          _ = _ := by ring
      _ = new * Y * (old * old) * (B * B) * (W * W) := by rw [hc]; ring
      _ = _ := by rw [ho, hB, hW]; simp
  unfold outerBBFProduct
  rw [hb, hw, hs]
  calc
    _ = P * (z * a.wickSign * ∏ j, amp j) * (B * W * old * X) := by
      dsimp only [P, B, W, old, X]
      ring
    _ = _ := by
      rw [hf]
      dsimp only [P, new, Y]
      ring

end TiltedIsing.Impl.RG.Packet3
