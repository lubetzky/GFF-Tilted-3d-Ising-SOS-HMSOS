-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBAllOrderSourceScale

import all TiltedIsing.Impl.RG.RouteBSourceScale
import Mathlib.Tactic

/-! # Prepared input under the all-order route B rescaling -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Item5PrimitivePrefix in
/-- The prepared table on the same ordinary history is homogeneous in the
number of ordered source labels. -/
theorem Item5PrescribedExpansion.routeBAllOrderScale_sourcePrepared {D : KernelChart}
    (X : Item5PrescribedExpansion D) (ell : ℂ) (j : ℕ) (e : SourceWord) :
    (X.routeBAllOrderScale ell).toPrimitive.sourcePrepared j e =
      fun n a x => ell ^ e.length * X.toPrimitive.sourcePrepared j e n a x := by
  let Y := X.routeBAllOrderScale ell
  let U (t : ℕ) (w : SourceWord) : Raw :=
    routeBRawMul (ell ^ w.length) (X.toPrimitive.sourcePrepared t w)
  have hOrd (t : ℕ) : Y.toPrimitive.ordinaryPrefix t = X.toPrimitive.ordinaryPrefix t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [ordinaryPrefix, ih]
      rfl
  have hState (t : ℕ) : Y.toPrimitive.state t = X.toPrimitive.state t :=
    Prod.ext rfl (hOrd t)
  have hLocal (t : ℕ) (a : CoefficientRgEdge) :
      Y.toPrimitive.source t a = fun v w => ell * X.toPrimitive.source t a v w := rfl
  have hPrep (t : ℕ)
      (h : ∀ f : PosWord,
        Y.toPrimitive.sourcePrefix t f =
          routeBRawMul (ell ^ (f.2.length + 1)) (X.toPrimitive.sourcePrefix t f))
      (w : SourceWord) : Y.toPrimitive.sourcePrepared t w = U t w := by
    cases w with
    | nil =>
      funext n a x
      simp [sourcePrepared, hState, KernelChart.sourceInput, U, routeBRawMul]
    | cons a as =>
      funext n b x
      simp only [sourcePrepared, hState, hLocal, KernelChart.sourceInput, h (a, as),
        routeB_local_mul, U, List.length_cons, sourceRGRawAdd, sourceRGRawNormalize, routeBRawMul]
      split
      · rename_i ht
        rw [ht.2]
        simp only [List.length_nil, zero_add, pow_one, routeBRawMul]
        ring
      · simp only [add_zero]
        ring
  have hPrefix (t : ℕ) : ∀ f : PosWord,
      Y.toPrimitive.sourcePrefix t f =
        routeBRawMul (ell ^ (f.2.length + 1)) (X.toPrimitive.sourcePrefix t f) := by
    induction t with
    | zero =>
      intro f
      rfl
    | succ t ih =>
      intro f
      have hField := routeB_orderedField_congr (Y.toPrimitive.paired t) (f.1 :: f.2)
        (fun w _ => hPrep t ih w)
      have hPair : Y.toPrimitive.paired t = X.toPrimitive.paired t := rfl
      rw [hPair, show U t = _ from rfl, routeB_orderedField_mul, List.length_cons] at hField
      rw [sourcePrefix, sourcePrefix]
      change (if f.2 = [] then D.sourceR (t + 1) f.1
          (orderedField (Y.toPrimitive.paired t) (Y.toPrimitive.sourcePrepared t) (f.1 :: f.2))
        else orderedField (Y.toPrimitive.paired t) (Y.toPrimitive.sourcePrepared t) (f.1 :: f.2)) =
          routeBRawMul (ell ^ (f.2.length + 1))
            (if f.2 = [] then D.sourceR (t + 1) f.1
              (orderedField (X.toPrimitive.paired t) (X.toPrimitive.sourcePrepared t) (f.1 :: f.2))
            else orderedField (X.toPrimitive.paired t) (X.toPrimitive.sourcePrepared t) (f.1 :: f.2))
      rw [hPair, hField]
      split_ifs
      · exact routeB_sourceR_mul _ _ _ _ _
      · rfl
  exact hPrep j (hPrefix j) e

end TiltedIsing.Impl.RG.Packet3
end
