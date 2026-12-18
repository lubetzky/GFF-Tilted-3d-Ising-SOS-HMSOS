-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksWickOccurrence
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineSpatial

import TiltedIsing.Impl.RG.CommonSignedTreeMarksWickUnits
import TiltedIsing.Impl.RG.FirstTreesCumulant
import Mathlib.Tactic

/-! # The positive majorant of the individual signed marks -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical MeasureTheory Grassmann
open scoped BigOperators ENNReal

private theorem wickPrimitiveMarkValue_continuous {X : Type*} [TopologicalSpace X] {l k : ℕ}
    (g dg : Fin l → ℂ) (C dC : X → Matrix (Fin k) (Fin k) ℂ)
    (hC : Continuous C) (hdC : Continuous dC) (o : WickPrimitiveMark l k) :
    Continuous (fun t => wickPrimitiveMarkValue g dg (C t) (dC t) o) := by
  rcases o with i | ⟨i, j⟩
  · exact continuous_const.mul hC.matrix_det
  · cases k with
    | zero => exact i.elim0
    | succ k =>
      have he : Continuous (fun t => dC t i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp hdC)
      have hminor : Continuous (fun t => (C t).submatrix i.succAbove j.succAbove) := by
        apply continuous_matrix
        intro a b
        exact (continuous_apply (j.succAbove b)).comp ((continuous_apply (i.succAbove a)).comp hC)
      exact continuous_const.mul ((continuous_const.mul he).mul hminor.matrix_det)

private theorem wickHistoryMarkIntegrand_continuous {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (C dC : Matrix (Fin q) (Fin q) ℂ)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length)) :
    Continuous (fun t => wickHistoryMarkIntegrand d h C dC t o) := by
  have hac := (mem_forestEdgeSets _ _ _).mp (Finset.mem_filter.mp h.1.property).1
  have hres (M : Matrix (Fin q) (Fin q) ℂ) :
      Continuous (fun t => wickResidualMatrix h.1.val d.blackVertex d.whiteVertex M t h.2.val) := by
    apply continuous_matrix
    intro i j
    unfold wickResidualMatrix
    exact (Complex.continuous_ofReal.comp ((continuous_forestInterpolation hac _ _).comp
      (continuous_forestEdgeParameters _ _ h.1.val))).mul continuous_const
  exact wickPrimitiveMarkValue_continuous _ _ _ _ (hres C) (hres dC) o

/-- Summing the signed occurrence integrals gives the channel derivative.
Each mark has the same interpolation cube and the same outside sign. -/
theorem wickHistoryMarkedOccurrence_sum_eq_channel {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (C dC : Matrix (Fin q) (Fin q) ℂ) :
    (∑ o, wickHistoryMarkedOccurrence d h C dC o) = wickHistoryMarkedChannel d h C dC := by
  unfold wickHistoryMarkedOccurrence wickHistoryMarkedChannel
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun o _ =>
    (wickHistoryMarkIntegrand_continuous d h C dC o).integrableOn_Icc)]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t => wickPrimitiveMarkValue_sum_eq_signedMarks _ _ _ _)

/-- The summed norms of the actual signed occurrence coefficients are
bounded by the integrated absolute-mark mass with the same degree reserve.
The norm is taken per mark, so cancellations between marks are immaterial. -/
theorem wickHistoryMarkedOccurrence_mass_le {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (C dC : Matrix (Fin q) (Fin q) ℂ) (N : ℕ) :
    (∑ o, ENNReal.ofReal ((4 / 5 : ℝ) ^ N) * ‖wickHistoryMarkedOccurrence d h C dC o‖ₑ) ≤
      wickSineNormalizedMarkMass d h C dC N := by
  let U := Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1)
  let s := ENNReal.ofReal ((4 / 5 : ℝ) ^ N)
  let F (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length)) :=
    fun t => wickHistoryMarkIntegrand d h C dC t o
  have hsign : ‖d.wickSign * (contractionHistorySign h.2.val : ℂ)‖ₑ = 1 := by
    obtain ⟨ε, hε⟩ := d.wickSign_is_unit_sign
    rw [← ofReal_norm, norm_mul, hε, firstTree_unitSign_norm, firstTree_unitSign_norm]
    simp
  have hmeas o : Measurable (fun t => s * ‖F o t‖ₑ) :=
    measurable_const.mul (wickHistoryMarkIntegrand_continuous d h C dC o).measurable.enorm
  calc
    _ ≤ ∑ o, ∫⁻ t in U, s * ‖F o t‖ₑ := by
      apply Finset.sum_le_sum
      intro o _
      rw [lintegral_const_mul' _ _ (show s ≠ ⊤ from ENNReal.ofReal_ne_top)]
      unfold wickHistoryMarkedOccurrence
      rw [enorm_mul, hsign, one_mul]
      exact mul_le_mul_right (enorm_integral_le_lintegral_enorm (F o)) _
    _ = _ := by
      unfold wickSineNormalizedMarkMass
      rw [← lintegral_finsetSum _ (fun o _ => hmeas o)]
      apply lintegral_congr
      intro t
      rw [← Finset.mul_sum]
      rw [show (∑ o, ‖F o t‖ₑ) = ENNReal.ofReal (∑ o, ‖F o t‖) from by
        simp only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), ofReal_norm]]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (4 / 5 : ℝ) ^ N)]
      congr 2
      exact wickPrimitiveMarkValue_sum_norm_eq_absoluteMarks _ _ _ _

end TiltedIsing.Impl.RG.Packet3
