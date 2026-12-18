-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveRows
import Mathlib.Tactic

/-! # Moving a marked black occurrence in the signed BBF history -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- A black occurrence is used on a selected line or survives as a residual
row. This is a statement about occurrence indices, so coincident sites or
coincident jet labels do not affect the alternatives (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceHistoryBlack_mem_or_residual {q r : ℕ}
    (h : ContractionHistory q r) (i : Fin q) :
    i ∈ contractionHistoryBlack h ∨ ∃ j, contractionResidualBlack h j = i := by
  induction r generalizing q with
  | zero =>
    exact Or.inr ⟨Fin.cast (Nat.sub_zero q).symm i, rfl⟩
  | succ r ih =>
    cases q with
    | zero => exact i.elim0
    | succ q =>
      obtain ⟨b, w, h⟩ := h
      by_cases hi : i = b
      · exact Or.inl (by simp [contractionHistoryBlack, hi])
      · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hi
        rcases ih h u with hu | ⟨v, hv⟩
        · exact Or.inl (by simp [contractionHistoryBlack, hu])
        · exact Or.inr ⟨Fin.cast (Nat.succ_sub_succ_eq_sub q r).symm v, by
            simp [contractionResidualBlack, hv]⟩

private theorem historyBlackEmbedding_mem {q r : ℕ}
    (h : ContractionHistory q r) (j : Fin r) :
    jetKernelOneStepHistoryBlackEmbedding h j ∈ contractionHistoryBlack h :=
  List.get_mem _ _

variable {V : Type*} [LinearOrder V]

/-- When the moved black occurrence lies on a selected line, the residual
matrix is identical. The signed difference places the changed covariance in
that line and keeps every other line at its original value. -/
theorem sourceHistory_sub_updateRow_selected {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (C : Matrix (Fin q) (Fin q) ℂ) (t : S → ℝ)
    (h : ContractionHistory q S.toList.length) (e : Fin S.toList.length)
    (row : Fin q → ℂ) :
    let i := jetKernelOneStepHistoryBlackEmbedding h e
    let j := jetKernelOneStepHistoryWhiteEmbedding h e
    let C' := C.updateRow i row
    contractionCovarianceProduct C' h * (wickResidualMatrix S b w C' t h).det -
        contractionCovarianceProduct C h * (wickResidualMatrix S b w C t h).det =
      (row j - C i j) *
        (∏ f ∈ Finset.univ.erase e, C (jetKernelOneStepHistoryBlackEmbedding h f)
          (jetKernelOneStepHistoryWhiteEmbedding h f)) *
        (wickResidualMatrix S b w C t h).det := by
  classical
  intro i j C'
  have hM : wickResidualMatrix S b w C' t h = wickResidualMatrix S b w C t h := by
    ext k l
    have hk : contractionResidualBlack h k ≠ i := fun he =>
      contractionResidualBlack_not_mem h k (he ▸ historyBlackEmbedding_mem h e)
    simp [wickResidualMatrix, C', Matrix.updateRow_apply, hk]
  rw [hM, jetKernelOneStep_history_covariance_prod, jetKernelOneStep_history_covariance_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
  have hprod :
      (∏ f ∈ Finset.univ.erase e, C' (jetKernelOneStepHistoryBlackEmbedding h f)
        (jetKernelOneStepHistoryWhiteEmbedding h f)) =
      ∏ f ∈ Finset.univ.erase e, C (jetKernelOneStepHistoryBlackEmbedding h f)
        (jetKernelOneStepHistoryWhiteEmbedding h f) := by
    apply Finset.prod_congr rfl
    intro f hf
    have hne : jetKernelOneStepHistoryBlackEmbedding h f ≠ i := fun he =>
      (Finset.ne_of_mem_erase hf) ((jetKernelOneStepHistoryBlackEmbedding h).injective he)
    simp [C', Matrix.updateRow_apply, hne]
  rw [hprod]
  change (C' i j * _) * _ - (C i j * _) * _ = _
  rw [show C' i j = row j by simp [C', Matrix.updateRow_apply]]
  ring

/-- When the moved black occurrence is a residual row, every selected
line is unchanged. The actual interpolated determinant uses the
difference row at that occurrence, at the same interpolation point. -/
theorem sourceHistory_sub_updateRow_residual {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (C : Matrix (Fin q) (Fin q) ℂ) (t : S → ℝ)
    (h : ContractionHistory q S.toList.length) (e : Fin (q - S.toList.length))
    (row : Fin q → ℂ) :
    let i := contractionResidualBlack h e
    let C' := C.updateRow i row
    contractionCovarianceProduct C' h * (wickResidualMatrix S b w C' t h).det -
        contractionCovarianceProduct C h * (wickResidualMatrix S b w C t h).det =
      contractionCovarianceProduct C h *
        (wickResidualMatrix S b w (C.updateRow i (row - C i)) t h).det := by
  classical
  intro i C'
  have hprod : contractionCovarianceProduct C' h = contractionCovarianceProduct C h := by
    simp only [jetKernelOneStep_history_covariance_prod]
    apply Finset.prod_congr rfl
    intro f _
    have hne : jetKernelOneStepHistoryBlackEmbedding h f ≠ i := fun he =>
      contractionResidualBlack_not_mem h e (by
        change i ∈ contractionHistoryBlack h
        rw [← he]
        exact historyBlackEmbedding_mem h f)
    simp [C', Matrix.updateRow_apply, hne]
  let M := wickResidualMatrix S b w C t h
  let v := wickResidualMatrix S b w C' t h e
  have hv : wickResidualMatrix S b w C' t h = M.updateRow e v := by
    ext k l
    by_cases hk : k = e
    · subst k
      simp [v, Matrix.updateRow_apply]
    · have hne : contractionResidualBlack h k ≠ i := fun he =>
        hk ((contractionResidualBlack h).injective he)
      simp [wickResidualMatrix, M, C', Matrix.updateRow_apply, hk, hne]
  have hd :
      wickResidualMatrix S b w (C.updateRow i (row - C i)) t h =
        M.updateRow e (v - M e) := by
    ext k l
    by_cases hk : k = e
    · subst k
      simp [v, M, C', wickResidualMatrix, Matrix.updateRow_apply, i, mul_sub]
    · have hne : contractionResidualBlack h k ≠ i := fun he =>
        hk ((contractionResidualBlack h).injective he)
      simp [wickResidualMatrix, M, Matrix.updateRow_apply, hk, hne]
  rw [hprod, ← mul_sub, hv, hd]
  congr 1
  have hs : v = (v - M e) + M e := (sub_add_cancel v (M e)).symm
  conv_lhs => rw [hs]
  rw [Matrix.det_updateRow_add, Matrix.updateRow_eq_self, add_sub_cancel_right]

/-! ## Statement

The black occurrence remains the same index in the ordered deletion history
of one BBF tree. Its motion updates just the corresponding covariance row;
the vertex assignments, sign, and forest interpolation are fixed. The
partition lemma accounts for every black occurrence, and the two identities
give the exact difference before taking a norm or summing histories. In a
selected line the residual determinant is unchanged. In a residual row the
selected-line product is unchanged and the difference stays inside the
determinant. These are one-history ingredients for the proof of Proposition 5.31 [`prop:source-flow-bound`].
-/

end TiltedIsing.Impl.RG
