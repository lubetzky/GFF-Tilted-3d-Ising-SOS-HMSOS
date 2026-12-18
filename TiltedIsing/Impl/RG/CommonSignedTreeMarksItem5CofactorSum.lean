-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Wick
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ResidualEntry

import Mathlib.Tactic

/-! # Finite integrated cofactor addresses in the signed telescope -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Each entry of a nonempty residual difference has one signed
integrated cofactor address. No condition on the rank of either
endpoint appears. -/
theorem item5_det_sub_eq_sum_integrated_cofactors {d : ℕ}
    (M M' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    M'.det - M.det =
      ∑ j, ∑ i, ∫ u in (0 : ℝ)..1,
        jetGramEntryMark (M + (u : ℂ) • (M' - M)) (M' - M) i j := by
  rw [item5_det_sub_eq_integral]
  simp_rw [← jetGramEntryMark_sum_eq_variation]
  have h (i j : Fin (d + 1)) :
      Continuous (fun u : ℝ =>
        jetGramEntryMark (M + (u : ℂ) • (M' - M)) (M' - M) i j) := by
    unfold jetGramEntryMark
    apply continuous_const.mul
    apply Continuous.matrix_det
    apply continuous_matrix
    intro a b
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    exact intervalIntegral.integral_finsetSum (fun i _ => (h i j).intervalIntegrable 0 1)
  · intro j _
    exact (continuous_finsetSum Finset.univ (fun i _ => h i j)).intervalIntegrable 0 1

/-- The empty residual minor has no cofactor address. -/
theorem item5_det_empty_sub (M M' : Matrix (Fin 0) (Fin 0) ℂ) :
    M'.det - M.det = 0 := by simp

end TiltedIsing.Impl.RG.Packet3
