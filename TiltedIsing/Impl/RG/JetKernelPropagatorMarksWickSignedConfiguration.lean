-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksWickIntegratedHistory
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksWickSpatial
import TiltedIsing.Impl.RG.RenormalizedTreeExternalCost
import TiltedIsing.Impl.RG.FirstTreesCumulant
import Mathlib.Tactic

/-! # Signed marks of the complete spatial contraction at fixed positions -/

public section
open Classical MeasureTheory
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

open Grassmann

/-- Signed derivative contribution on exactly the configuration and
compatible-history carrier of `jetWickCompleteAbsoluteMarks`. -/
@[expose] noncomputable def jetWickCompleteSignedMarks
    {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g dg : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (y : Fin (q + q + n) → L × X) : ℂ :=
  let z := fun i : Fin (q + q) => y (Fin.castAdd n i)
  let C := jetKernelOneStepCovariance g z
  let dC := jetKernelOneStepCovariance dg z
  (jetKernelOneStepInputProduct a K y * a.wickSign) *
    ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
      (contractionHistorySign h.2.val : ℂ) *
        ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
          jetWickHistorySignedMarks h.1.val a.blackVertex a.whiteVertex C dC t h.2.val

/-- Each complete coefficient in the original spatial sum differentiates
to these signed marks, including the retained occurrence sign and all
the unchanged input activities. -/
theorem jetWickComplete_hasDerivAt_signedMarks
    {L X : Type*} {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g dg : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (y : Fin (q + q + n) → L × X) :
    let z := fun i : Fin (q + q) => y (Fin.castAdd n i)
    HasDerivAt (fun θ : ℝ =>
      jetKernelOneStepInputProduct a K y *
        renormalizedVertexCumulant a
          (jetKernelOneStepCovariance (fun l m => g l m + (θ : ℂ) * dg l m) z))
      (jetWickCompleteSignedMarks a g dg K y) 0 := by
  dsimp only
  let z := fun i : Fin (q + q) => y (Fin.castAdd n i)
  let C := jetKernelOneStepCovariance g z
  let dC := jetKernelOneStepCovariance dg z
  have hc (θ : ℝ) : jetKernelOneStepCovariance (fun l m => g l m + (θ : ℂ) * dg l m) z =
      C + (θ : ℂ) • dC := rfl
  have h (A : Matrix (Fin q) (Fin q) ℂ) :
      renormalizedVertexCumulant a A = a.wickSign * gaussianReplicaConnectedMoment
        a.blackVertex a.whiteVertex A := by
    rw [renormalizedVertexCumulant, a.physical_cumulant id id (renormalizedExternalVectors n) A heven,
      Matrix.submatrix_id_id, renormalizedExternalVectors_monomial, map_smul]
    change (a.wickSign * gaussianReplicaConnectedMoment a.blackVertex a.whiteVertex A) *
      (monomialBasis n).coord (renormalizedExternalMonomial n)
        (monomialBasis n (renormalizedExternalMonomial n)) = _
    simp [Module.Basis.coord_apply]
  let P := jetKernelOneStepInputProduct a K y
  have hfun : (fun θ : ℝ => P *
      renormalizedVertexCumulant a
        (jetKernelOneStepCovariance (fun l m => g l m + (θ : ℂ) * dg l m) z)) =
      fun θ : ℝ => (P * a.wickSign) *
        gaussianReplicaConnectedMoment a.blackVertex a.whiteVertex (C + (θ : ℂ) • dC) := by
    funext θ
    rw [hc θ, h, mul_assoc]
  change HasDerivAt (fun θ : ℝ => P *
      renormalizedVertexCumulant a
        (jetKernelOneStepCovariance (fun l m => g l m + (θ : ℂ) * dg l m) z))
    (jetWickCompleteSignedMarks a g dg K y) 0
  rw [hfun]
  let T (S : Finset (ForestPair (Fin s))) (h : ContractionHistory q S.toList.length) :=
    (contractionHistorySign h : ℂ) *
      ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        jetWickHistorySignedMarks S a.blackVertex a.whiteVertex C dC t h
  have hsum :
      (∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex, T h.1.val h.2.val) =
      ∑ S ∈ wickSpanningTrees (V := Fin s),
        ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex, T S h := by
    rw [Fintype.sum_sigma]
    change (∑ S : {S : Finset (ForestPair (Fin s)) // S ∈ wickSpanningTrees},
      ∑ h : {h : ContractionHistory q S.val.toList.length //
        h ∈ compatibleContractionHistories S.val.toList a.blackVertex a.whiteVertex},
        T S.val h.val) = _
    simp_rw [Finset.sum_coe_sort]
    exact Finset.sum_coe_sort (wickSpanningTrees (V := Fin s))
      (fun S => ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex, T S h)
  have heq : jetWickCompleteSignedMarks a g dg K y =
      (P * a.wickSign) * ∑ S ∈ wickSpanningTrees (V := Fin s),
        ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex, T S h :=
    congrArg (fun u => (P * a.wickSign) * u) hsum
  rw [heq]
  exact (jetWickConnectedMoment_hasDerivAt_signedMarks a.blackVertex a.whiteVertex C dC).const_mul
    (P * a.wickSign)

/-- The weighted signed derivative is bounded by the mass of the original
individual marks before cancellations within or across histories. -/
theorem jetWickCompleteSignedMarks_le
    {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g dg : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (weight : (Fin n → L) → (Fin n → X) → ℝ)
    (hw : ∀ α x, 0 ≤ weight α x)
    (y : Fin (q + q + n) → L × X) :
    ENNReal.ofReal (weight (fun i => (y (Fin.natAdd (q + q) i)).1)
      (fun i => (y (Fin.natAdd (q + q) i)).2) * ‖jetWickCompleteSignedMarks a g dg K y‖) ≤
        jetWickCompleteAbsoluteMarks a g dg K weight 0 y := by
  obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
  unfold jetWickCompleteSignedMarks jetWickCompleteAbsoluteMarks
  simp only [pow_zero, one_mul, norm_mul, hε, firstTree_unitSign_norm, mul_one]
  rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (hw _ _) (norm_nonneg _))]
  refine mul_le_mul_right ?_ _
  apply (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  apply Finset.sum_le_sum
  intro h hh
  rw [norm_mul, firstTree_unitSign_norm, one_mul, ofReal_norm]
  apply (enorm_integral_le_lintegral_enorm _).trans
  apply lintegral_mono
  intro t
  dsimp only
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (jetWickHistorySignedMarks_norm_le _ _ _ _ _ _ _)

end TiltedIsing.Impl.RG
