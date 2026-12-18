-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryWhite
public import TiltedIsing.Impl.RG.FirstTreesGram
import Mathlib.Tactic

/-! # Positive marked bounds for a single signed BBF history -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators InnerProductSpace

variable {V E : Type*} [LinearOrder V] [Fintype V]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Moving a black occurrence on the selected tree replaces the spatial
line cost of that occurrence by the single covariance difference. Every
other line keeps its spatial cost and the interpolated residual minor keeps
its original Gram budget (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem norm_sourceHistory_sub_updateRow_selected_le {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (A B : Fin q → E) (t : S → ℝ)
    (h : ContractionHistory q S.toList.length) (e : Fin S.toList.length)
    (row : Fin q → ℂ) :
    let i := jetKernelOneStepHistoryBlackEmbedding h e
    let j := jetKernelOneStepHistoryWhiteEmbedding h e
    let C : Matrix (Fin q) (Fin q) ℂ := fun k l => ⟪A k, B l⟫_ℂ
    let C' := C.updateRow i row
    ‖contractionCovarianceProduct C' h * (wickResidualMatrix S b w C' t h).det -
        contractionCovarianceProduct C h * (wickResidualMatrix S b w C t h).det‖ ≤
      ‖row j - C i j‖ *
        (∏ f ∈ Finset.univ.erase e, ‖C (jetKernelOneStepHistoryBlackEmbedding h f)
          (jetKernelOneStepHistoryWhiteEmbedding h f)‖) *
        firstTreeResidualGramWeight A B h := by
  classical
  intro i j C C'
  rw [sourceHistory_sub_updateRow_selected S b w C t h e row, norm_mul, norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_left (firstTreeResidualDeterminant_le S b w A B t h) (by positivity)

/-- Moving a black occurrence in the residual determinant preserves all
selected tree lines and puts the single vector difference inside the actual
Gram bound, with the original interpolation and determinant size. -/
theorem norm_sourceHistory_sub_updateRow_residual_le {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (A B : Fin q → E) (t : S → ℝ)
    (h : ContractionHistory q S.toList.length) (e : Fin (q - S.toList.length))
    (a : E) :
    let i := contractionResidualBlack h e
    let C : Matrix (Fin q) (Fin q) ℂ := fun k l => ⟪A k, B l⟫_ℂ
    let C' := C.updateRow i (fun j => ⟪a, B j⟫_ℂ)
    ‖contractionCovarianceProduct C' h * (wickResidualMatrix S b w C' t h).det -
        contractionCovarianceProduct C h * (wickResidualMatrix S b w C t h).det‖ ≤
      ‖contractionCovarianceProduct C h‖ *
        firstTreeResidualGramWeight (Function.update A i (a - A i)) B h := by
  classical
  intro i C C'
  rw [sourceHistory_sub_updateRow_residual S b w C t h e (fun j => ⟪a, B j⟫_ℂ), norm_mul]
  have hC :
      C.updateRow i ((fun j => ⟪a, B j⟫_ℂ) - C i) =
        (fun k l => ⟪Function.update A i (a - A i) k, B l⟫_ℂ) := by
    ext k l
    rw [Matrix.updateRow_apply]
    by_cases hk : k = i
    · subst k
      simp [C]
    · simp [C, hk, Function.update_of_ne]
  rw [hC]
  exact mul_le_mul_of_nonneg_left
    (firstTreeResidualDeterminant_le S b w (Function.update A i (a - A i)) B t h)
    (norm_nonneg _)

/-- The corresponding selected-line bound when the white endpoint moves.
The same residual Gram weight applies (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem norm_sourceHistory_sub_updateCol_selected_le {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (A B : Fin q → E) (t : S → ℝ)
    (h : ContractionHistory q S.toList.length) (e : Fin S.toList.length)
    (col : Fin q → ℂ) :
    let i := jetKernelOneStepHistoryBlackEmbedding h e
    let j := jetKernelOneStepHistoryWhiteEmbedding h e
    let C : Matrix (Fin q) (Fin q) ℂ := fun k l => ⟪A k, B l⟫_ℂ
    let C' := C.updateCol j col
    ‖contractionCovarianceProduct C' h * (wickResidualMatrix S b w C' t h).det -
        contractionCovarianceProduct C h * (wickResidualMatrix S b w C t h).det‖ ≤
      ‖col i - C i j‖ *
        (∏ f ∈ Finset.univ.erase e, ‖C (jetKernelOneStepHistoryBlackEmbedding h f)
          (jetKernelOneStepHistoryWhiteEmbedding h f)‖) *
        firstTreeResidualGramWeight A B h := by
  classical
  intro i j C C'
  rw [sourceHistory_sub_updateCol_selected S b w C t h e col, norm_mul, norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_left (firstTreeResidualDeterminant_le S b w A B t h) (by positivity)

/-- A moved residual white occurrence consumes only the norm of its Gram
vector difference, at the original matrix size (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem norm_sourceHistory_sub_updateCol_residual_le {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (A B : Fin q → E) (t : S → ℝ)
    (h : ContractionHistory q S.toList.length) (e : Fin (q - S.toList.length))
    (y : E) :
    let j := contractionResidualWhite h e
    let C : Matrix (Fin q) (Fin q) ℂ := fun k l => ⟪A k, B l⟫_ℂ
    let C' := C.updateCol j (fun i => ⟪A i, y⟫_ℂ)
    ‖contractionCovarianceProduct C' h * (wickResidualMatrix S b w C' t h).det -
        contractionCovarianceProduct C h * (wickResidualMatrix S b w C t h).det‖ ≤
      ‖contractionCovarianceProduct C h‖ *
        firstTreeResidualGramWeight A (Function.update B j (y - B j)) h := by
  classical
  intro j C C'
  rw [sourceHistory_sub_updateCol_residual S b w C t h e (fun i => ⟪A i, y⟫_ℂ), norm_mul]
  have hC :
      C.updateCol j ((fun i => ⟪A i, y⟫_ℂ) - fun k => C k j) =
        (fun k l => ⟪A k, Function.update B j (y - B j) l⟫_ℂ) := by
    ext k l
    rw [Matrix.updateCol_apply]
    by_cases hl : l = j
    · subst l
      simp [C]
    · simp [C, hl, Function.update_of_ne]
  rw [hC]
  exact mul_le_mul_of_nonneg_left
    (firstTreeResidualDeterminant_le S b w A (Function.update B j (y - B j)) t h)
    (norm_nonneg _)

/-! ## Statement

The covariance entries and residual Gram row vectors refer to the same
occurrence indices of a single BBF term. A selected mark consumes its
difference line and leaves all other line and vector budgets unchanged.
A residual mark consumes the vector difference and leaves the entire tree
line product unchanged. These local bounds hold at each forest interpolation
point. A weighted spatial sum still requires the difference-row envelope
for the physical shell and treatment of any retained leg of the centered
bilinear.
-/

end TiltedIsing.Impl.RG
