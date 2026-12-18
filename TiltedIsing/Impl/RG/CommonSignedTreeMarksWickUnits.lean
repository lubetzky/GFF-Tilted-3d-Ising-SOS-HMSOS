-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksFiniteDerivative
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickAverage

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Row and column factors of each distinguished Wick occurrence -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

private theorem det_with_slot_factors {r : ℕ} (a b : Fin r → ℂ)
    (M : Matrix (Fin r) (Fin r) ℂ) :
    (Matrix.of fun i j => a i * b j * M i j).det =
      ((∏ i, a i) * ∏ j, b j) * M.det := by
  have hM : Matrix.of (fun i j => a i * b j * M i j) =
      Matrix.diagonal a * M * Matrix.diagonal b := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  ring

/-- The factor in the differentiated residual entry and the factors in
its signed cofactor exhaust exactly the original rows and columns. -/
theorem jetGramEntryMark_with_slot_factors {r : ℕ} (a b : Fin (r + 1) → ℂ)
    (M dM : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (i j : Fin (r + 1)) :
    jetGramEntryMark (Matrix.of fun u v => a u * b v * M u v)
      (Matrix.of fun u v => a u * b v * dM u v) i j =
        ((∏ u, a u) * ∏ v, b v) * jetGramEntryMark M dM i j := by
  have hsub : (Matrix.of fun u v => a u * b v * M u v).submatrix i.succAbove j.succAbove =
      Matrix.of fun u v =>
        (a (i.succAbove u)) * (b (j.succAbove v)) * (M.submatrix i.succAbove j.succAbove) u v := rfl
  rw [jetGramEntryMark, jetGramEntryMark, hsub, det_with_slot_factors,
    Fin.prod_univ_succAbove a i, Fin.prod_univ_succAbove b j]
  simp only [Matrix.of_apply]
  ring

/-- Every primitive insertion carries exactly the same slot factors
as the ordinary Wick term, including when the varied entry or a
different unmarked factor is zero. -/
theorem wickPrimitiveMarkValue_with_slot_factors {l r : ℕ}
    (g dg w : Fin l → ℂ) (a b : Fin r → ℂ) (M dM : Matrix (Fin r) (Fin r) ℂ)
    (o : WickPrimitiveMark l r) :
    wickPrimitiveMarkValue (fun i => w i * g i) (fun i => w i * dg i)
      (Matrix.of fun i j => a i * b j * M i j) (Matrix.of fun i j => a i * b j * dM i j) o =
      ((∏ i, w i) * ((∏ i, a i) * ∏ j, b j)) * wickPrimitiveMarkValue g dg M dM o := by
  cases o with
  | inl i =>
    simp only [wickPrimitiveMarkValue, Finset.prod_mul_distrib, det_with_slot_factors]
    rw [← Finset.mul_prod_erase _ w (Finset.mem_univ i)]
    ring
  | inr o =>
    cases r with
    | zero => exact o.1.elim0
    | succ r =>
      rcases o with ⟨i, j⟩
      simp only [wickPrimitiveMarkValue, Finset.prod_mul_distrib, jetGramEntryMark_with_slot_factors]
      ring

/-- The absolute-mark functional sums once over the original selected
line and residual entry occurrences. -/
theorem wickPrimitiveMarkValue_sum_norm_eq_absoluteMarks {l r : ℕ}
    (g dg : Fin l → ℂ) (M dM : Matrix (Fin r) (Fin r) ℂ) :
    (∑ o, ‖wickPrimitiveMarkValue g dg M dM o‖) = jetBBFAbsoluteMarks g dg M dM := by
  rw [Fintype.sum_sum_type]
  cases r with
  | zero => simp [wickPrimitiveMarkValue, jetBBFAbsoluteMarks]
  | succ r =>
    simp only [wickPrimitiveMarkValue, jetBBFAbsoluteMarks, Fintype.sum_prod_type, add_right_inj]
    rw [Finset.sum_comm]

/-- Restore the full engineering factors of a centered marked Wick
history without losing an occurrence when labels or sites coincide. -/
theorem jetWickHistoryAbsoluteMarks_with_slot_factors
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V) (t : S → ℝ)
    (h : ContractionHistory q S.toList.length)
    (C dC : Matrix (Fin q) (Fin q) ℂ) (u v : Fin q → ℂ) :
    jetWickHistoryAbsoluteMarks S b w
        (Matrix.of fun i j => u i * v j * C i j)
        (Matrix.of fun i j => u i * v j * dC i j) t h =
      ‖(∏ i, u i) * ∏ j, v j‖ * jetWickHistoryAbsoluteMarks S b w C dC t h := by
  let ib := jetKernelOneStepHistoryBlackEmbedding h
  let iw := jetKernelOneStepHistoryWhiteEmbedding h
  let rb := contractionResidualBlack h
  let rw' := contractionResidualWhite h
  let f (i : Fin S.toList.length) := u (ib i) * v (iw i)
  let a (i : Fin (q - S.toList.length)) := u (rb i)
  let a' (j : Fin (q - S.toList.length)) := v (rw' j)
  have hf : (∏ i, f i) * ((∏ i, a i) * ∏ j, a' j) = (∏ i, u i) * ∏ j, v j :=
    wickHistory_slotFactor_product h (contractionHistory_le h) u v
  have hResidual (D : Matrix (Fin q) (Fin q) ℂ) :
      wickResidualMatrix S b w (Matrix.of fun i j => u i * v j * D i j) t h =
        Matrix.of fun i j => a i * a' j * wickResidualMatrix S b w D t h i j := by
    ext i j
    simp only [wickResidualMatrix, Matrix.of_apply, a, a', rb, rw']
    ring
  unfold jetWickHistoryAbsoluteMarks
  rw [hResidual, hResidual, ← wickPrimitiveMarkValue_sum_norm_eq_absoluteMarks,
    ← wickPrimitiveMarkValue_sum_norm_eq_absoluteMarks, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [show (fun i => (Matrix.of fun x y => u x * v y * C x y) (ib i) (iw i)) =
    (fun i => f i * C (ib i) (iw i)) from rfl,
    show (fun i => (Matrix.of fun x y => u x * v y * dC x y) (ib i) (iw i)) =
    (fun i => f i * dC (ib i) (iw i)) from rfl,
    wickPrimitiveMarkValue_with_slot_factors, hf, norm_mul]

end TiltedIsing.Impl.RG.Packet3
