-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesEndpointMajorant
public import TiltedIsing.Impl.RG.FirstTreesExternalRoot
public import TiltedIsing.Impl.RG.FirstTreesPatternConvolution
public import TiltedIsing.Impl.RG.FirstTreesWindowCumulants
import Mathlib.Tactic

/-! # Marked connected coefficients with weighted contraction histories

The geometry is expressed as a covering inequality for an actual tree
history and an assignment of external labels. This allows the weight
to be the quotient spatial distance. The determinant is bounded using
the original Gram matrix (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section
open Classical
open scoped BigOperators InnerProductSpace ENNReal

namespace TiltedIsing.Impl.RG
open Grassmann

/-- Contraction cost with the original row and column deletions. -/
noncomputable def torusFirstTreesHistoryLength : {q r : ℕ} →
    (Fin q → Fin q → ℝ) → ContractionHistory q r → ℝ
  | _, 0, _, _ => 0
  | 0, _+1, _, h => nomatch h
  | _+1, _+1, cost, (i,j,h) =>
    cost i j + torusFirstTreesHistoryLength (fun s t => cost (i.succAbove s) (j.succAbove t)) h

/-- Weighting tree entries pays their actual spatial cost once. -/
theorem torusFirstTrees_weightedHistory_norm {q r : ℕ}
    (C : Matrix (Fin q) (Fin q) ℂ) (cost : Fin q → Fin q → ℝ)
    (h : ContractionHistory q r) :
    ‖contractionCovarianceProduct
      (fun i j => (Real.exp (cost i j) : ℂ) * C i j) h‖ =
        ‖contractionCovarianceProduct C h‖ * Real.exp (torusFirstTreesHistoryLength cost h) := by
  induction r generalizing q with
  | zero => simp [contractionCovarianceProduct, torusFirstTreesHistoryLength]
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i,j,h⟩
      change ‖((Real.exp (cost i j) : ℂ) * C i j) * contractionCovarianceProduct
        (fun s t => (Real.exp (cost (i.succAbove s) (j.succAbove t)) : ℂ) *
          C.submatrix i.succAbove j.succAbove s t) h‖ = _
      rw [norm_mul, ih (C.submatrix i.succAbove j.succAbove)
        (fun s t => cost (i.succAbove s) (j.succAbove t)) h]
      simp only [contractionCovarianceProduct, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), torusFirstTreesHistoryLength, Real.exp_add]
      ring

private theorem history_product_le {q r : ℕ}
    (M : Matrix (Fin q) (Fin q) ℂ) (cost : Fin q → Fin q → ℝ)
    (h : ContractionHistory q r) (E G L internal residual : ℝ)
    (hE : 0 ≤ E) (hG : 0 ≤ G) (hres : residual ≤ G)
    (hL : E ≤ Real.exp (internal + torusFirstTreesHistoryLength cost h) * L) :
    ‖contractionCovarianceProduct M h‖ * residual * E ≤
      ‖contractionCovarianceProduct (fun i j => (Real.exp (cost i j) : ℂ) * M i j) h‖ *
        (G * Real.exp internal * L) := by
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul hres hL hE hG)
    (norm_nonneg (contractionCovarianceProduct M h))
  rw [torusFirstTrees_weightedHistory_norm M cost h]
  rw [Real.exp_add] at hmul
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hmul

private theorem weightedCumulant_le_of_historyCover
    {m q r d t : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (u v : Fin q → H) (heven : ∀ i, Even (a.words i).length)
    (hgram : ∀ i j, C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (keep : Finset (Fin (2*d)) → Prop) [DecidablePred keep]
    (weight : Finset (Fin (2*d)) → ℝ) (hw : ∀ U, 0 ≤ weight U)
    (cost : Fin q → Fin q → ℝ) (internal L : ℝ) (hL : 0 ≤ L)
    (hword : ∀ S ∈ wickSpanningTrees (V := Fin (r+1)),
      ∀ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
      (∑ U, if keep U then
        ‖(monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t e)‖ * weight U else 0) ≤
        Real.exp (internal + torusFirstTreesHistoryLength cost h) * L) :
    (∑ U, if keep U then
      ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (a.insertion (gaussianPhysicalSourceVectors b w e)))‖ * weight U else 0) ≤
      firstTreeEndpointSum a.blackVertex a.whiteVertex
        (fun i j => (Real.exp (cost i j) : ℂ) * C (b i) (w j)) *
        (((∏ i, max 1 ‖u i‖) * ∏ j, max 1 ‖v j‖) * Real.exp internal * L) := by
  let E := ∑ U : Finset (Fin (2*d)), if keep U then
    ‖(monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t e)‖ * weight U else 0
  let G := (∏ i, max 1 ‖u i‖) * ∏ j, max 1 ‖v j‖
  let B := G * Real.exp internal * L
  let M := C.submatrix b w
  let weighted : Matrix (Fin q) (Fin q) ℂ := fun i j => (Real.exp (cost i j) : ℂ) * M i j
  have hE : 0 ≤ E := by
    apply Finset.sum_nonneg
    intro U _
    split_ifs
    · exact mul_nonneg (norm_nonneg _) (hw U)
    · exact le_rfl
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (by dsimp [G]; positivity) (Real.exp_pos _).le) hL
  calc
    _ ≤ firstTreeMarkedMajorant a.blackVertex a.whiteVertex M u v * E := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro U _
      by_cases hr : keep U
      · simp only [hr, ite_true]
        exact (mul_le_mul_of_nonneg_right
          (firstTreeExternalCoefficient_norm_le C a b w e heven u v hgram U)
          (hw U)).trans_eq (mul_assoc _ _ _)
      · simp [hr]
    _ ≤ ∑ S ∈ wickSpanningTrees (V := Fin (r+1)),
        ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          ‖contractionCovarianceProduct weighted h‖ * B := by
      unfold firstTreeMarkedMajorant
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro S hS
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro h hh
      have hext : E ≤ Real.exp (internal + torusFirstTreesHistoryLength cost h) * L :=
        hword S hS h hh
      have hg := firstTreeResidualGramWeight_le_completed u v h
      have hG : 0 ≤ G := by dsimp [G]; positivity
      have hp := history_product_le M cost h E G L internal _ hE hG hg hext
      change _ ≤ ‖contractionCovarianceProduct
        (fun i j => (Real.exp (cost i j) : ℂ) * M i j) h‖ * (G * Real.exp internal * L)
      exact hp
    _ ≤ firstTreeEndpointSum a.blackVertex a.whiteVertex weighted * B := by
      rw [firstTreeEndpointSum, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro S _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (firstTreeHistoryNormSum_le S.toList _ _ _) hB
    _ = _ := rfl

/-- A weighted output root is paid by a marked external leg and by the
original contraction history. The coverage is needed only for compatible
histories, before endpoints are relaxed to the positive tree series. -/
theorem torusFirstTrees_markedCumulant_le_of_historyCover
    {m q r d t : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (u v : Fin q → H) (heven : ∀ i, Even (a.words i).length)
    (hgram : ∀ i j, C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (root : Fin (2*d)) (weight : Finset (Fin (2*d)) → ℝ)
    (hw : ∀ U, 0 ≤ weight U)
    (leg : Fin t → Fin (2*d) → ℝ) (hl : ∀ i y, 0 ≤ leg i y)
    (cost : Fin q → Fin q → ℝ) (internal : ℝ)
    (hcover : ∀ S ∈ wickSpanningTrees (V := Fin (r+1)),
      ∀ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
      ∀ f : Fin t → Fin (2*d),
      weight (Finset.univ.image f) ≤
        Real.exp (internal + torusFirstTreesHistoryLength cost h) * ∏ i, leg i (f i)) :
    (∑ U, if root ∈ U then
      ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (a.insertion (gaussianPhysicalSourceVectors b w e)))‖ * weight U else 0) ≤
      firstTreeEndpointSum a.blackVertex a.whiteVertex
        (fun i j => (Real.exp (cost i j) : ℂ) * C (b i) (w j)) *
        (((∏ i, max 1 ‖u i‖) * ∏ j, max 1 ‖v j‖) * Real.exp internal *
          ∑ i : Fin t, (‖e i root‖ * leg i root) *
            ∏ j ∈ Finset.univ.erase i, ∑ y, ‖e j y‖ * leg j y) := by
  apply weightedCumulant_le_of_historyCover C a b w e u v heven hgram
    (fun U => root ∈ U) weight hw cost internal
    (∑ i : Fin t, (‖e i root‖ * leg i root) *
      ∏ j ∈ Finset.univ.erase i, ∑ y, ‖e j y‖ * leg j y)
    (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (norm_nonneg _) (hl _ _))
      (Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (norm_nonneg _) (hl _ _)))
  intro S hS h hh
  exact firstTreeExternalWord_rooted_bound e root weight hw leg hl _ (Real.exp_pos _).le
    (hcover S hS h hh)

/-- When a source endpoint supplies the root, sum all output legs. The
weight can retain the source vertices even for a scalar output. -/
theorem torusFirstTrees_sourceInputCumulant_le_of_historyCover
    {m q r d t : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (u v : Fin q → H) (heven : ∀ i, Even (a.words i).length)
    (hgram : ∀ i j, C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (weight : Finset (Fin (2*d)) → ℝ)
    (hw : ∀ U, 0 ≤ weight U)
    (leg : Fin t → Fin (2*d) → ℝ) (hl : ∀ i y, 0 ≤ leg i y)
    (cost : Fin q → Fin q → ℝ) (internal : ℝ)
    (hcover : ∀ S ∈ wickSpanningTrees (V := Fin (r+1)),
      ∀ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
      ∀ f : Fin t → Fin (2*d),
      weight (Finset.univ.image f) ≤
        Real.exp (internal + torusFirstTreesHistoryLength cost h) * ∏ i, leg i (f i)) :
    (∑ U, ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (a.insertion (gaussianPhysicalSourceVectors b w e)))‖ * weight U) ≤
      firstTreeEndpointSum a.blackVertex a.whiteVertex
        (fun i j => (Real.exp (cost i j) : ℂ) * C (b i) (w j)) *
        (((∏ i, max 1 ‖u i‖) * ∏ j, max 1 ‖v j‖) * Real.exp internal *
          ∏ i : Fin t, ∑ y, ‖e i y‖ * leg i y) := by
  simpa only [ite_true] using
    weightedCumulant_le_of_historyCover C a b w e u v heven hgram
      (fun _ => True) weight hw cost internal (∏ i : Fin t, ∑ y, ‖e i y‖ * leg i y)
      (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun y _ => mul_nonneg (norm_nonneg _) (hl i y))
      (fun S hS h hh => by
        simpa only [ite_true] using firstTreeExternalWord_product_bound e weight hw leg
          (Real.exp (internal + torusFirstTreesHistoryLength cost h)) (hcover S hS h hh))

/-- Summing a marked tuple comparison keeps exactly one output convolution.
The logarithmic factorial pays for moving the mark to the first input. -/
theorem torusFirstTrees_absoluteMarkedSeries_le_of_tupleBound
    {P X Y : Type*} (support : P → Finset X) (activity : P → ℝ≥0∞)
    (k : X → X → ℝ≥0∞) (hsymm : ∀ x y, k x y = k y x)
    (leg : X → ℝ≥0∞) (coefficient : FirstTreeInputTupleIndex P → Y → ℂ)
    (weight : Y → ℝ≥0∞) (δ : ℝ≥0∞)
    (hroot : ∀ x, firstTreePatternSeries support activity k x ≤ δ)
    (hfinite : ∀ (r : ℕ) (p : Fin (r+1) → P),
      (∑' y, ENNReal.ofReal ‖coefficient ⟨r, p⟩ y‖ * weight y) ≤
        firstTreePatternTupleWeight support activity k p *
        ∑ i : Fin (r+1), ∑ x ∈ support (p i), leg x) :
    (∑' i : FirstTreeInputTupleIndex P, ∑' y,
      ENNReal.ofReal ‖coefficient i y / ((i.1+1).factorial : ℂ)‖ * weight y) ≤
      δ * ∑' x, leg x := by
  rw [ENNReal.tsum_sigma']
  apply le_trans _ (firstTreePatternMarkedSeries_bound support activity k hsymm leg δ hroot)
  apply ENNReal.tsum_le_tsum
  intro r
  simp only [div_eq_mul_inv]
  rw [← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro p
  have he (y : Y) :
      ENNReal.ofReal ‖coefficient ⟨r, p⟩ y * ((r+1).factorial : ℂ)⁻¹‖ * weight y =
        (ENNReal.ofReal ‖coefficient ⟨r, p⟩ y‖ * weight y) *
          (((r+1).factorial : ℝ≥0∞)⁻¹) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast,
      ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < (r+1).factorial by positivity),
      ENNReal.ofReal_natCast, mul_right_comm]
  simp_rw [he]
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (hfinite r p) bot_le

end TiltedIsing.Impl.RG
