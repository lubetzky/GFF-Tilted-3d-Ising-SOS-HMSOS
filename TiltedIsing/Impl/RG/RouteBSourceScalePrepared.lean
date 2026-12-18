-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSourceScale

import all TiltedIsing.Impl.RG.RouteBSourceScale
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedCover
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceSubwordDependence
import Mathlib.Tactic

/-! # Homogeneity of the prepared input under the route-B rescaling (source orders one and two)

This theorem was added to the module `RouteBSourceScale` ; existing
modules are not edited, so it lives here, with the proof unchanged. -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open Item5PrimitivePrefix in
/-- The prepared input in each of the first two source orders is
homogeneous under rescaling both the endpoint and the local contacts. -/
theorem Item5PrescribedExpansion.routeBScale_sourcePrepared {D : KernelChart}
    (X : Item5PrescribedExpansion D) (ell : ℂ) (j : ℕ) (e : SourceWord)
    (he : e.length ≤ 2) :
    (X.routeBScale ell).toPrimitive.sourcePrepared j e =
      fun n a x => ell ^ e.length * X.toPrimitive.sourcePrepared j e n a x := by
  let Y := X.routeBScale ell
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
  have hPair (t : ℕ) : Y.toPrimitive.paired t = X.toPrimitive.paired t := rfl
  have hLocal (t : ℕ) (a : CoefficientRgEdge) :
      Y.toPrimitive.source t a = fun v w => ell * X.toPrimitive.source t a v w := rfl
  have hPrep (t : ℕ)
      (h : ∀ f : PosWord, (f.1 :: f.2).Sublist e →
        Y.toPrimitive.sourcePrefix t f =
          routeBRawMul (ell ^ (f.2.length + 1)) (X.toPrimitive.sourcePrefix t f))
      (w : SourceWord) (hw : w.Sublist e) : Y.toPrimitive.sourcePrepared t w = U t w := by
    cases w with
    | nil =>
      funext n a x
      simp [sourcePrepared, hState, KernelChart.sourceInput, U, routeBRawMul]
    | cons a as =>
      funext n b x
      simp only [sourcePrepared, hState, hLocal, KernelChart.sourceInput, h (a, as) hw,
        routeB_local_mul, U, List.length_cons, sourceRGRawAdd, sourceRGRawNormalize, routeBRawMul]
      split
      · rename_i ht
        rw [ht.2]
        simp only [List.length_nil, zero_add, pow_one, routeBRawMul]
        ring
      · simp only [add_zero]
        ring
  have hPrefix (t : ℕ) : ∀ f : PosWord, (f.1 :: f.2).Sublist e →
      Y.toPrimitive.sourcePrefix t f =
        routeBRawMul (ell ^ (f.2.length + 1)) (X.toPrimitive.sourcePrefix t f) := by
    induction t with
    | zero =>
      intro f hf
      have h := hf.length_le.trans he
      simp only [List.length_cons] at h
      change routeBSourceEndpoint ell X.initial f = routeBRawMul (ell ^ (f.2.length + 1)) (X.initial f)
      funext n a x
      simp [routeBSourceEndpoint, routeBRawMul, show f.2.length ≤ 1 by omega]
    | succ t ih =>
      intro f hf
      have hField := routeB_orderedField_congr (Y.toPrimitive.paired t) (f.1 :: f.2)
        (fun w hw => hPrep t ih w (hw.trans hf))
      rw [hPair t, show U t = _ from rfl, routeB_orderedField_mul, List.length_cons] at hField
      rw [sourcePrefix, sourcePrefix]
      change (if f.2 = [] then D.sourceR (t + 1) f.1
          (orderedField (Y.toPrimitive.paired t) (Y.toPrimitive.sourcePrepared t) (f.1 :: f.2))
        else orderedField (Y.toPrimitive.paired t) (Y.toPrimitive.sourcePrepared t) (f.1 :: f.2)) =
          routeBRawMul (ell ^ (f.2.length + 1))
            (if f.2 = [] then D.sourceR (t + 1) f.1
              (orderedField (X.toPrimitive.paired t) (X.toPrimitive.sourcePrepared t) (f.1 :: f.2))
            else orderedField (X.toPrimitive.paired t) (X.toPrimitive.sourcePrepared t) (f.1 :: f.2))
      rw [hPair t, hField]
      split_ifs
      · exact routeB_sourceR_mul _ _ _ _ _
      · rfl
  exact hPrep j (hPrefix j) e (List.Sublist.refl e)

end TiltedIsing.Impl.RG.Packet3
