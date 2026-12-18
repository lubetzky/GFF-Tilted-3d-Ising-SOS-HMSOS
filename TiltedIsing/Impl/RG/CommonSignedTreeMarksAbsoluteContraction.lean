-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlacedBBF
import TiltedIsing.Impl.RG.RenormalizedTreeVertexBBF
import Mathlib.Tactic

/-! # Absolute contraction estimates for the placed rows -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped Classical BigOperators ENNReal

/-- The absolute cumulant row is bounded before the sum over internal
positions. The finite signed BBF formula uses the same placed family. -/
theorem placedCumulant_norm_le_bbf
    {r q n : ℕ} (f : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (heven : ∀ v, Even (f.words v).length)
    (C : Matrix (Fin q) (Fin q) ℂ) (P : ℂ) :
    ‖P * renormalizedVertexCumulant f C‖ ≤
      ∑ V ∈ wickSpanningTrees (V := Fin (r+1)),
        ∑ h ∈ compatibleContractionHistories V.toList f.blackVertex f.whiteVertex,
          ‖P * renormalizedVertexBBFChannel f C V h‖ := by
  rw [renormalizedVertexCumulant_eq_bbf f heven C, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun V _ => ?_)
  rw [Finset.mul_sum]
  exact norm_sum_le _ _

/-- A finite positive placed majorant certifies the inner complex sum
and bounds its modulus. The weight must be strictly positive at the
fixed retained word. -/
theorem contraction_summable_and_weighted_le_of_placedMajorant
    {I : Type*} (row : I → ℂ) (majorant : I → ℝ≥0∞) {weight : ℝ}
    (hw : 0 < weight) (hmajorant : ∑' i, majorant i < ⊤)
    (hrow : ∀ i, ENNReal.ofReal (‖row i‖ * weight) ≤ majorant i) :
    Summable (fun i => ‖row i‖) ∧
      ENNReal.ofReal (‖∑' i, row i‖ * weight) ≤ ∑' i, majorant i := by
  have hfinite := (ENNReal.tsum_le_tsum hrow).trans_lt hmajorant
  have hweighted : Summable (fun i => ‖row i‖ * weight) :=
    (ENNReal.summable_toReal hfinite.ne).congr (fun _ => ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) hw.le))
  have hs : Summable (fun i => ‖row i‖) := (summable_mul_right_iff hw.ne').mp hweighted
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ENNReal.ofReal ((∑' i, ‖row i‖) * weight) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hs) hw.le)
    _ = ∑' i, ENNReal.ofReal (‖row i‖ * weight) := by
      rw [← tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg
        (fun _ => mul_nonneg (norm_nonneg _) hw.le) hweighted]
    _ ≤ _ := ENNReal.tsum_le_tsum hrow

end TiltedIsing.Impl.RG.P188
