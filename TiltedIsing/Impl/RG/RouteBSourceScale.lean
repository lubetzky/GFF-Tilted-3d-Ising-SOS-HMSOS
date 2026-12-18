-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSourceEndpoints

import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedCover
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceSubwordDependence
import Mathlib.Tactic

/-! # Homogeneity in labelled source occurrences for the comparison -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private def routeBRawMul (c : ℂ) (U : Raw) : Raw := fun n a x => c * U n a x

private theorem routeB_alternatingContraction_mul {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin r → Raw) (c : Fin r → ℂ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    jetKernelOneStepAlternatingContraction a g
        (sourceRGRawMaskedInput a mask (fun i => routeBRawMul (c i) (K i))) α x =
      (∏ i, c i) * jetKernelOneStepAlternatingContraction a g
        (sourceRGRawMaskedInput a mask K) α x := by
  have h (y : Fin (q + q + n) → JetLeg × Pt) :
      jetKernelOneStepInputProduct a
          (sourceRGRawMaskedInput a mask (fun i => routeBRawMul (c i) (K i))) y =
        (∏ i, c i) * jetKernelOneStepInputProduct a (sourceRGRawMaskedInput a mask K) y := by
    unfold jetKernelOneStepInputProduct
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp only [sourceRGRawMaskedInput, routeBRawMul]
    split <;> simp
  unfold jetKernelOneStepAlternatingContraction jetKernelOneStepAlternating
    jetKernelOneStepNormalizedContraction jetKernelOneStepContraction
  simp only [h, mul_assoc, tsum_mul_left]
  simp only [mul_left_comm _ (∏ i, c i), ← Finset.mul_sum]

private theorem routeB_colorContraction_mul {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (K : Fin r → Raw) (c : Fin r → ℂ) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    sourceRGRawColorContraction g r d (fun i => routeBRawMul (c i) (K i)) n α x =
      (∏ i, c i) * sourceRGRawColorContraction g r d K n α x := by
  unfold sourceRGRawColorContraction sourceRGRawSector
  split
  · exact routeB_alternatingContraction_mul _ _ _ K c _ _
  · simp

private theorem routeB_allocate_mul {r : ℕ} (e : SourceWord) (U : SourceWord → Raw)
    (R : (Fin r → Raw) → ℂ) (c : ℂ)
    (hR : ∀ (K : Fin r → Raw) (z : Fin r → ℂ),
      R (fun i => routeBRawMul (z i) (K i)) = (∏ i, z i) * R K) :
    allocate e (fun w => routeBRawMul (c ^ w.length) (U w)) R =
      c ^ e.length * allocate e U R := by
  unfold allocate
  rw [mul_left_comm (c ^ e.length) ((e.length.factorial : ℂ)⁻¹)]
  apply congrArg (fun u : ℂ => (e.length.factorial : ℂ)⁻¹ * u)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro owner _
  rw [hR, Finset.prod_pow_eq_pow_sum, item5_sum_subword_length]
  ring

private theorem routeB_orderedField_mul {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) (e : SourceWord) (c : ℂ) :
    orderedField g (fun w => routeBRawMul (c ^ w.length) (U w)) e =
      routeBRawMul (c ^ e.length) (orderedField g U e) := by
  funext n a x
  have hs (d : JetKernelOneStepCanonicalSelfIndex) :
      sourceRGRawColorContraction g 1 d.datum
          (fun _ => routeBRawMul (c ^ e.length) (U e)) n a x =
        c ^ e.length * sourceRGRawColorContraction g 1 d.datum (fun _ => U e) n a x := by
    simpa using routeB_colorContraction_mul g d.datum (fun _ => U e)
      (fun _ => c ^ e.length) n a x
  have hb (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) :=
    routeB_allocate_mul e U (fun K => sourceRGRawColorContraction g (r+2) d K n a x)
      c (fun K z => routeB_colorContraction_mul g d K z n a x)
  simp only [orderedField, hs, hb, routeBRawMul, mul_add, mul_left_comm _ (c ^ e.length),
    tsum_mul_left]

private theorem routeB_connectedScalar_mul {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) (e : SourceWord)
    (he : e ≠ []) (c : ℂ) :
    connectedScalar g (fun w => routeBRawMul (c ^ w.length) (U w)) e =
      c ^ e.length * connectedScalar g U e := by
  have hb (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) :=
    routeB_allocate_mul e U (sourceRGVacuumContraction g (r+1) d) c
      (fun K z => routeB_alternatingContraction_mul _ _ _ K z _ _)
  simp only [connectedScalar, he, false_and, ite_false, hb,
    mul_left_comm _ (c ^ e.length), tsum_mul_left]

private theorem routeB_sourceR_mul (D : KernelChart) (j : ℕ) (e : CoefficientRgEdge)
    (U : Raw) (c : ℂ) : D.sourceR j e (routeBRawMul c U) =
      routeBRawMul c (D.sourceR j e U) := by
  have h (K : (Fin 2 → JetMultiIndex) → (Fin 2 → Pt) → ℂ) (m : Fin 2 → JetMultiIndex)
      (x : Fin 2 → Pt) :
      @sourceBilinearSpatialRemainder D.sampler D.shell j (fun a y => c * K a y) m x =
        c * @sourceBilinearSpatialRemainder D.sampler D.shell j K m x := by
    simpa only [mul_comm c] using
      (@physicalT2_bilinearRemainder_mul D.sampler D.shell j K c m x)
  have hB : bilinear e (routeBRawMul c U) = fun a m x => c * bilinear e U a m x := rfl
  have hR (K : SourceBilinearKernel) : sourceBilinearAlternating (fun a =>
        @sourceBilinearSpatialRemainder D.sampler D.shell j (fun m x => c * K a m x)) =
      fun a m x => c * sourceBilinearAlternating (fun a =>
        @sourceBilinearSpatialRemainder D.sampler D.shell j (K a)) a m x := by
    funext a m x
    simp only [sourceBilinearAlternating, jetKernelOneStepAlternating, h,
      mul_left_comm _ c, ← Finset.mul_sum]
  funext n a x
  simp only [KernelChart.sourceR, hB, hR, routeBRawMul, liftBilinear,
    sourceRGRawAdd, sourceRGRawSub, sourceRGRawSector]
  split <;> ring

/-- Scale the one- and two-source seed and the prescribed singleton insertions
by the same source unit, keeping the ordinary evolution fixed. -/
@[expose] noncomputable def Item5PrescribedExpansion.routeBScale {D : KernelChart}
    (X : Item5PrescribedExpansion D) (ell : ℂ) : Item5PrescribedExpansion D :=
  { X with initial := routeBSourceEndpoint ell X.initial
           source := fun t e v w => ell * X.source t e v w }

private theorem routeB_local_mul (e : CoefficientRgEdge) (f : Fin 2 → Fin 2 → ℂ) (c : ℂ) :
    sourceLocal e (fun v w => c * f v w) = routeBRawMul c (sourceLocal e f) := by
  funext n a x
  simp only [sourceLocal, liftBilinear, sourceRGRawSector, routeBRawMul]
  split
  · simp only [sourceBilinearAlternating, jetKernelOneStepAlternating]
    rw [mul_left_comm c ((Nat.factorial 2 : ℂ)⁻¹)]
    apply congrArg (fun z : ℂ => (Nat.factorial 2 : ℂ)⁻¹ * z)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    split <;> ring
  · simp

private theorem routeB_orderedField_congr {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) {U V : SourceWord → Raw} (e : SourceWord)
    (h : ∀ f : SourceWord, f.Sublist e → U f = V f) :
    orderedField g U e = orderedField g V e := by
  have hA {r : ℕ} (R : (Fin r → Raw) → ℂ) :
      allocate e U R = allocate e V R := by
    unfold allocate
    congr 1
    apply Finset.sum_congr rfl
    intro owner _
    simp only [h _ (item5_subword_sublist e owner _)]
  funext n a x
  simp only [orderedField, h e (List.Sublist.refl e), hA]

open Item5PrimitivePrefix in
/-- The full prescribed connected output is homogeneous in the number of
labelled source occurrences at orders one and two. -/
theorem Item5PrescribedExpansion.routeBScale_connectedOutput {D : KernelChart}
    (X : Item5PrescribedExpansion D) (ell : ℂ) (j : ℕ) (e : SourceWord)
    (hpos : e ≠ []) (he : e.length ≤ 2) :
    (X.routeBScale ell).connectedOutput j e =
      fun n a x => ell ^ e.length * X.connectedOutput j e n a x := by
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

/-- Restoring the two labelled source directions multiplies by the inverse
square of the common positive source scale. -/
theorem Item5PrescribedExpansion.routeBScale_restore_pair {D : KernelChart}
    (X : Item5PrescribedExpansion D) {ell : ℝ} (hell : 0 < ell) (j : ℕ)
    (e f : CoefficientRgEdge) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    ((ell : ℂ) ^ 2)⁻¹ * (X.routeBScale ell).connectedOutput j [e, f] n a x =
      X.connectedOutput j [e, f] n a x := by
  rw [X.routeBScale_connectedOutput ell j [e, f] (by simp) (by simp)]
  simp only [List.length_cons, List.length_nil]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hell.ne')), one_mul]

end TiltedIsing.Impl.RG.Packet3
