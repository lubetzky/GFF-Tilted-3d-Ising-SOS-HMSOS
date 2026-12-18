-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Telescope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5GramDifference

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # The signed difference of a canonical Wick channel -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The determinant identity in every size, including the empty residual
minor. The marked column expands into the signed entries by
`jetGramEntryMark_sum_eq_variation`. -/
theorem item5_det_sub_eq_integral {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    B.det - A.det =
      ∫ t in (0 : ℝ)..1, shortMemoryDeterminantVariation (A + (t : ℂ) • (B - A)) (B - A) := by
  let M (t : ℝ) := A + (t : ℂ) • (B - A)
  have hm (i j : Fin n) : Continuous (fun t => M t i j) := by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hder (t : ℝ) : HasDerivAt (fun u => (M u).det)
      (shortMemoryDeterminantVariation (M t) (B - A)) t := by
    apply shortMemoryDeterminant_hasDerivAt
    intro i j
    simpa only [M, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
      id_eq, one_smul] using (((hasDerivAt_id t).smul_const ((B - A) i j)).const_add (A i j))
  have hc : Continuous (fun t => shortMemoryDeterminantVariation (M t) (B - A)) := by
    simp only [shortMemoryDeterminantVariation, Matrix.det_apply', Matrix.updateCol_apply]
    exact continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun σ _ => continuous_const.mul
        (continuous_finsetProd _ fun i _ => by split_ifs <;> first | exact continuous_const | exact hm _ _)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    (hc.intervalIntegrable (0 : ℝ) 1)
  have h0 : M 0 = A := by simp [M]
  have h1 : M 1 = B := by simp [M, add_sub_cancel]
  simpa only [h0, h1] using he.symm

/-- Change a child value, a selected tree line, or the residual
determinant at a fixed forest point. All entries and lines are indexed
by the same Wick history on both sides. -/
noncomputable def item5WickDifference {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (ix : ChannelIx a) (u : ix.1.val → ℝ)
    (C C' : Matrix (Fin q) (Fin q) ℂ) (child child' : Fin (s + 1) → ℂ) : ℂ :=
  let c := ix.2.val
  let line (B : Matrix (Fin q) (Fin q) ℂ) (i : Fin ix.1.val.toList.length) :=
    B (jetKernelOneStepHistoryBlackEmbedding c i) (jetKernelOneStepHistoryWhiteEmbedding c i)
  let residual (B : Matrix (Fin q) (Fin q) ℂ) :=
    wickResidualMatrix ix.1.val a.blackVertex a.whiteVertex B u c
  let A := residual C
  let B := residual C'
  (∑ i, item5ProductMark child child' i) * (∏ i, line C i) * A.det +
    (∏ i, child' i) * (∑ i, item5ProductMark (line C) (line C') i) * A.det +
    (∏ i, child' i) * (∏ i, line C' i) *
      (∫ t in (0 : ℝ)..1, shortMemoryDeterminantVariation (A + (t : ℂ) • (B - A)) (B - A))

/-- The finite marked integrand reconstructs the signed change before the
forest integral and before any positions or source allocations are summed. -/
theorem bbfSlots_sub_eq_item5_wickDifference {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (ix : ChannelIx a) (u : ix.1.val → ℝ)
    (C C' : Matrix (Fin q) (Fin q) ℂ) (child child' : Fin (s + 1) → ℂ) :
    bbfProduct (bbfSlots a.blackVertex a.whiteVertex ix.1.val ix.2.val u child' C') -
      bbfProduct (bbfSlots a.blackVertex a.whiteVertex ix.1.val ix.2.val u child C) =
        item5WickDifference a ix u C C' child child' := by
  rw [bbfProduct_sub_eq_item5_marks]
  simp only [bbfSlots, Sum.elim_inl, Sum.elim_inr, item5WickDifference]
  rw [← item5_det_sub_eq_integral]
  rfl

/-- The forest cube is the same on both sides of the signed comparison.
The history sign, Wick sign and extraction of the external word belong
to that one row. -/
theorem decoratedChannel_none_sub_eq_item5_wickDifference {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (ix : ChannelIx a)
    (C C' : Matrix (Fin q) (Fin q) ℂ) (child child' : Fin (s + 1) → ℂ) :
    decoratedChannel a ix.1.val ix.2.val (fun _ _ => C') (fun _ _ => child') .none -
      decoratedChannel a ix.1.val ix.2.val (fun _ _ => C) (fun _ _ => child) .none =
        (a.wickSign * (contractionHistorySign ix.2.val : ℂ)) *
          (∫ u in Set.Icc (fun _ : ix.1.val => (0 : ℝ)) (fun _ => 1),
            item5WickDifference a ix u C C' child child') *
          (Grassmann.monomialBasis n).coord (renormalizedExternalMonomial n)
            (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n)) := by
  let cube := Set.Icc (fun _ : ix.1.val => (0 : ℝ)) (fun _ => 1)
  let F (B : Matrix (Fin q) (Fin q) ℂ) (K : Fin (s + 1) → ℂ) (u : ix.1.val → ℝ) :=
    bbfProduct (bbfSlots a.blackVertex a.whiteVertex ix.1.val ix.2.val u K B)
  have hF (B : Matrix (Fin q) (Fin q) ℂ) (K : Fin (s + 1) → ℂ) :
      IntegrableOn (F B K) cube := by
    have hm := integrableOn_contractionHistoryMinor ix.1.property a.blackVertex a.whiteVertex B ix.2.val
    simp only [eval_contractionHistoryMinor] at hm
    exact hm.const_mul ((∏ i, K i) *
      ∏ i, B (jetKernelOneStepHistoryBlackEmbedding ix.2.val i)
        (jetKernelOneStepHistoryWhiteEmbedding ix.2.val i))
  simp only [decoratedChannel]
  rw [← sub_mul, ← mul_sub]
  congr 2
  rw [← integral_sub (hF C' child') (hF C child)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u =>
    bbfSlots_sub_eq_item5_wickDifference a ix u C C' child child')

end TiltedIsing.Impl.RG.Packet3
