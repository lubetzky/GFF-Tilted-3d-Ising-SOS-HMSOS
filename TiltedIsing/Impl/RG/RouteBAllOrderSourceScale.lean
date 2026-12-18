-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSourceScale

import all TiltedIsing.Impl.RG.RouteBSourceScale
import Mathlib.Tactic

/-! # Route B rescaling of ordered sources at every order -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Scale each seed by one factor per ordered source occurrence and each
prescribed singleton by one factor, as used in the calibration of the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]. The ordinary data are inherited from the same expansion. -/
@[expose] noncomputable def Item5PrescribedExpansion.routeBAllOrderScale {D : KernelChart}
    (X : Item5PrescribedExpansion D) (ell : ℂ) : Item5PrescribedExpansion D :=
  { X.routeBScale ell with
      initial := fun e n a x => ell ^ (e.2.length + 1) * X.initial e n a x }

open Item5PrimitivePrefix in
/-- The full prescribed connected output is homogeneous in the number of
labelled source occurrences, including repeated edges. -/
theorem Item5PrescribedExpansion.routeBAllOrderScale_connectedOutput {D : KernelChart}
    (X : Item5PrescribedExpansion D) (ell : ℂ) (j : ℕ) (e : SourceWord)
    (hpos : e ≠ []) :
    (X.routeBAllOrderScale ell).connectedOutput j e =
      fun n a x => ell ^ e.length * X.connectedOutput j e n a x := by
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
      intro f _
      rfl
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
  have hScalar : connectedScalar (Y.toPrimitive.paired j) (Y.toPrimitive.sourcePrepared j) e =
      connectedScalar (X.toPrimitive.paired j) (U j) e := by
    have hA {r : ℕ} (R : (Fin r → Raw) → ℂ) :
        allocate e (Y.toPrimitive.sourcePrepared j) R = allocate e (U j) R := by
      unfold allocate
      congr 1
      apply Finset.sum_congr rfl
      intro owner _
      simp only [hPrep j (hPrefix j) _ (item5_subword_sublist e owner _)]
    simp only [connectedScalar, hpos, false_and, ite_false, hPair, hA]
  change Y.connectedOutput j e = _
  funext n a x
  simp only [connectedOutput, hScalar, U, routeB_connectedScalar_mul _ _ e hpos,
    sourceRGRawSector]
  split <;> simp

/-- The inverse source units in an ordered scalar readout undo the
common rescaling at every positive order. -/
theorem Item5PrescribedExpansion.routeBAllOrderScale_restore {D : KernelChart}
    (X : Item5PrescribedExpansion D) {ell : ℝ} (hell : 0 < ell)
    (j : ℕ) (e : SourceWord) (he : e ≠ []) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    (((ell ^ e.length)⁻¹ : ℝ) : ℂ) * (X.routeBAllOrderScale ell).connectedOutput j e n a x =
      X.connectedOutput j e n a x := by
  rw [X.routeBAllOrderScale_connectedOutput ell j e he]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hell.ne')), one_mul]

/-- Homogeneous rescaling preserves the seed support, signed permutation and
translation laws on every ordered word. -/
theorem Item5PrescribedExpansion.routeBAllOrderScale_initial_laws {D : KernelChart}
    (X : Item5PrescribedExpansion D) (ell : ℂ)
    (hLaw : SourceLaw X.initial) (hSym : KernelChart.sourceSymmetry X.initial)
    (hTrans : SourceTranslation D.p X.initial) :
    SourceLaw (X.routeBAllOrderScale ell).initial ∧
      KernelChart.sourceSymmetry (X.routeBAllOrderScale ell).initial ∧
      SourceTranslation D.p (X.routeBAllOrderScale ell).initial := by
  refine ⟨?_, ?_, ?_⟩
  · intro e n a x
    obtain ⟨ha, hb⟩ := hLaw e n a x
    refine ⟨fun σ => ?_, fun h => ?_⟩
    · simp only [routeBAllOrderScale, ha σ]
      ring
    · simp only [routeBAllOrderScale, hb h, mul_zero]
  · intro m e π
    funext n a x
    have h := congrFun (congrFun (congrFun (hSym m e π) n) a) x
    simp only [routeBAllOrderScale, List.length_ofFn, h]
  · intro m e f t ht n a x
    simp only [routeBAllOrderScale, List.length_ofFn, hTrans m e f t ht n a x, mul_assoc]

/-- A scale in the unit disc spends at most one factor of its norm on the
complete positive-word seed mass, at the same spatial and degree prices. -/
theorem Item5PrescribedExpansion.routeBAllOrderScale_initial_mass_le {D : KernelChart}
    (X : Item5PrescribedExpansion D) (ell : ℂ) (hEll : ‖ell‖ ≤ 1)
    {κ b s ρ : ℝ} (hb : 0 ≤ b) (hs : 0 < s) :
    item5EndpointMass (Item5Expansion.positiveWords (X.routeBAllOrderScale ell).initial) κ b s ρ ≤
      ENNReal.ofReal ‖ell‖ * item5EndpointMass (Item5Expansion.positiveWords X.initial) κ b s ρ := by
  let q := ENNReal.ofReal ‖ell‖
  unfold item5EndpointMass
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun m => ?_
  rw [mul_left_comm q, ← ENNReal.tsum_mul_left (a := q)]
  refine mul_le_mul_right (ENNReal.tsum_le_tsum fun n => ?_) _
  unfold jointSectorMass
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun y => ?_
  simp only [← ENNReal.tsum_mul_left (a := q)]
  refine ENNReal.tsum_le_tsum fun e => ENNReal.tsum_le_tsum fun a =>
    ENNReal.tsum_le_tsum fun x => ?_
  dsimp only [q]
  rw [← ENNReal.ofReal_mul (norm_nonneg ell)]
  apply ENNReal.ofReal_le_ofReal
  have h (w : SourceWord) :
      ‖Item5Expansion.positiveWords (X.routeBAllOrderScale ell).initial w n a x‖ ≤
        ‖ell‖ * ‖Item5Expansion.positiveWords X.initial w n a x‖ := by
    cases w with
    | nil => simp [Item5Expansion.positiveWords]
    | cons f fs =>
      simp only [Item5Expansion.positiveWords, routeBAllOrderScale, norm_mul, norm_pow]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hEll)
  rw [← mul_assoc ‖ell‖, ← mul_assoc ‖ell‖, ← mul_assoc ‖ell‖, ← mul_assoc ‖ell‖]
  gcongr
  exact h _

end TiltedIsing.Impl.RG.Packet3
end
