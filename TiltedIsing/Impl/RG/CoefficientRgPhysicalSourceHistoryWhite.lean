-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryDifference
import Mathlib.Tactic

/-! # Moving a marked white occurrence in the signed BBF history -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Matrix

/-- Exchange the black and white slots in every deletion of the same
ordered contraction history. The order of selected lines is fixed. -/
@[expose] def sourceHistorySwap : {q r : ℕ} → ContractionHistory q r → ContractionHistory q r
  | _, 0, h => h
  | 0, _ + 1, h => h
  | _ + 1, _ + 1, (b, w, h) => (w, b, sourceHistorySwap h)

/-- The original selected occurrence lists exchange colors. -/
theorem sourceHistorySwap_selected {q r : ℕ} (h : ContractionHistory q r) :
    contractionHistoryBlack (sourceHistorySwap h) = contractionHistoryWhite h ∧
    contractionHistoryWhite (sourceHistorySwap h) = contractionHistoryBlack h := by
  induction r generalizing q with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      obtain ⟨b, w, h⟩ := h
      have hs := ih h
      simp [sourceHistorySwap, contractionHistoryBlack, contractionHistoryWhite, hs.1, hs.2]

/-- The original residual occurrences exchange colors in the same order. -/
theorem sourceHistorySwap_residual {q r : ℕ} (h : ContractionHistory q r) :
    contractionResidualBlack (sourceHistorySwap h) = contractionResidualWhite h ∧
    contractionResidualWhite (sourceHistorySwap h) = contractionResidualBlack h := by
  induction r generalizing q with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      obtain ⟨b, w, h⟩ := h
      have hs := ih h
      constructor <;> ext j <;>
        simp [sourceHistorySwap, contractionResidualBlack, contractionResidualWhite, hs.1, hs.2]

/-- The selected black and white slot embeddings exchange colors. -/
theorem sourceHistorySwap_embeddings {q r : ℕ} (h : ContractionHistory q r) :
    jetKernelOneStepHistoryBlackEmbedding (sourceHistorySwap h) =
      jetKernelOneStepHistoryWhiteEmbedding h ∧
    jetKernelOneStepHistoryWhiteEmbedding (sourceHistorySwap h) =
      jetKernelOneStepHistoryBlackEmbedding h := by
  have hs := sourceHistorySwap_selected h
  constructor <;> ext j <;>
    simp [jetKernelOneStepHistoryBlackEmbedding, jetKernelOneStepHistoryWhiteEmbedding,
      List.get_eq_getElem, hs.1, hs.2]

/-- On the transposed covariance a color swap preserves the whole selected
line product. -/
theorem sourceHistorySwap_covarianceProduct {q r : ℕ}
    (C : Matrix (Fin q) (Fin q) ℂ) (h : ContractionHistory q r) :
    contractionCovarianceProduct Cᵀ (sourceHistorySwap h) =
      contractionCovarianceProduct C h := by
  simp only [jetKernelOneStep_history_covariance_prod, (sourceHistorySwap_embeddings h).1,
    (sourceHistorySwap_embeddings h).2, Matrix.transpose_apply]

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The forest interpolation is symmetric, so swapping the residual
occurrences transposes the actual residual matrix. -/
theorem sourceHistorySwap_residualMatrix {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (C : Matrix (Fin q) (Fin q) ℂ) (t : S → ℝ)
    (h : ContractionHistory q S.toList.length) :
    wickResidualMatrix S w b Cᵀ t (sourceHistorySwap h) =
      (wickResidualMatrix S b w C t h)ᵀ := by
  ext i j
  simp only [wickResidualMatrix, (sourceHistorySwap_residual h).1,
    (sourceHistorySwap_residual h).2, Matrix.transpose_apply]
  rw [forestInterpolation_symm _ _ (w _) (b _)]

/-- Every original white slot is on a selected line or survives in the
residual determinant (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceHistoryWhite_mem_or_residual {q r : ℕ}
    (h : ContractionHistory q r) (i : Fin q) :
    i ∈ contractionHistoryWhite h ∨ ∃ j, contractionResidualWhite h j = i := by
  simpa only [(sourceHistorySwap_selected h).1, (sourceHistorySwap_residual h).1] using
    sourceHistoryBlack_mem_or_residual (sourceHistorySwap h) i

/-- If a white occurrence moves along a selected line, the change puts the
covariance difference on that line and retains the original residual minor. -/
theorem sourceHistory_sub_updateCol_selected {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (C : Matrix (Fin q) (Fin q) ℂ) (t : S → ℝ)
    (h : ContractionHistory q S.toList.length) (e : Fin S.toList.length)
    (col : Fin q → ℂ) :
    let i := jetKernelOneStepHistoryBlackEmbedding h e
    let j := jetKernelOneStepHistoryWhiteEmbedding h e
    let C' := C.updateCol j col
    contractionCovarianceProduct C' h * (wickResidualMatrix S b w C' t h).det -
        contractionCovarianceProduct C h * (wickResidualMatrix S b w C t h).det =
      (col i - C i j) *
        (∏ f ∈ Finset.univ.erase e, C (jetKernelOneStepHistoryBlackEmbedding h f)
          (jetKernelOneStepHistoryWhiteEmbedding h f)) *
        (wickResidualMatrix S b w C t h).det := by
  simpa only [(sourceHistorySwap_embeddings h).1, (sourceHistorySwap_embeddings h).2,
    Matrix.updateRow_transpose, Matrix.transpose_apply, sourceHistorySwap_covarianceProduct,
    sourceHistorySwap_residualMatrix, Matrix.det_transpose] using
      sourceHistory_sub_updateRow_selected S w b Cᵀ t (sourceHistorySwap h) e col

/-- If a white occurrence survives, the exact difference is a single
column update of the interpolated residual determinant. -/
theorem sourceHistory_sub_updateCol_residual {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (C : Matrix (Fin q) (Fin q) ℂ) (t : S → ℝ)
    (h : ContractionHistory q S.toList.length) (e : Fin (q - S.toList.length))
    (col : Fin q → ℂ) :
    let j := contractionResidualWhite h e
    let C' := C.updateCol j col
    contractionCovarianceProduct C' h * (wickResidualMatrix S b w C' t h).det -
        contractionCovarianceProduct C h * (wickResidualMatrix S b w C t h).det =
      contractionCovarianceProduct C h *
        (wickResidualMatrix S b w (C.updateCol j (col - fun k => C k j)) t h).det := by
  have hcol (j : Fin q) : Cᵀ j = fun k => C k j :=
    funext fun k => Matrix.transpose_apply C j k
  simpa only [(sourceHistorySwap_residual h).1, Matrix.updateRow_transpose,
    sourceHistorySwap_covarianceProduct, sourceHistorySwap_residualMatrix,
    Matrix.det_transpose, hcol] using
      sourceHistory_sub_updateRow_residual S w b Cᵀ t (sourceHistorySwap h) e col

/-! ## Statement

Swapping the deleted black and white slots preserves the signed history's
covariance product after transposing its input. The minimum-path forest
factor is symmetric and the residual minor transposes with the same
occurrence order. The black identities therefore give the two exact white
identities, corresponding to the selected-line and residual-column terms
of a first difference in the proof of Proposition 5.31 [`prop:source-flow-bound`].
-/

end TiltedIsing.Impl.RG
