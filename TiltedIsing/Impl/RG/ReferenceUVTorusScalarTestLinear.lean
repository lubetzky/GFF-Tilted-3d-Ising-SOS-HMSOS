-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarTestNorm
import Mathlib.Tactic

/-! # Linear operations in the translated scalar test bound -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Bounded measurable translated tests are integrable on every
finite signed displacement measure. -/
theorem referenceUV_torusScalarTest_integrable
    (L : ℝ) [Fact (0 < L)] (F : ReferenceUVSquareTorus L → ℂ) (hF : Continuous F)
    (μ : VectorMeasure (ReferenceUVSquareTorus L) ℂ) [IsFiniteMeasure μ.variation]
    (z : ReferenceUVSquareTorus L) (e : Bool) :
    μ.Integrable (referenceUV_torusScalarTest L F z e) := by
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact Integrable.of_bound
    (referenceUV_torusScalarTest_measurable L F hF.measurable z e).aestronglyMeasurable K
    (Filter.Eventually.of_forall fun x => hK _ (Set.mem_univ _))

theorem referenceUV_torusScalarTestNorm_add_le
    (L : ℝ) [Fact (0 < L)] (F : ReferenceUVSquareTorus L → ℂ) (hF : Continuous F)
    (μ ν : VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation] :
    referenceUV_torusScalarTestNorm L F (μ+ν) ≤
      referenceUV_torusScalarTestNorm L F μ+referenceUV_torusScalarTestNorm L F ν := by
  refine iSup_le fun z => iSup_le fun e => ?_
  rw [VectorMeasure.integral_add_vectorMeasure
    (referenceUV_torusScalarTest_integrable L F hF μ z e)
    (referenceUV_torusScalarTest_integrable L F hF ν z e)]
  exact (enorm_add_le _ _).trans (add_le_add
    (referenceUV_torusScalarTest_pair_le L F μ z e) (referenceUV_torusScalarTest_pair_le L F ν z e))

theorem referenceUV_torusScalarTestNorm_zero
    (L : ℝ) [Fact (0 < L)] (F : ReferenceUVSquareTorus L → ℂ) :
    referenceUV_torusScalarTestNorm L F 0 = 0 := by simp [referenceUV_torusScalarTestNorm]

theorem referenceUV_torusScalarTestNorm_real_smul
    (L : ℝ) [Fact (0 < L)] (F : ReferenceUVSquareTorus L → ℂ) (c : ℝ)
    (μ : VectorMeasure (ReferenceUVSquareTorus L) ℂ) :
    referenceUV_torusScalarTestNorm L F (c • μ) = ENNReal.ofReal |c| * referenceUV_torusScalarTestNorm L F μ := by
  unfold referenceUV_torusScalarTestNorm
  simp only [VectorMeasure.integral_smul_vectorMeasure, enorm_smul, Real.enorm_eq_ofReal_abs, ENNReal.mul_iSup]

theorem referenceUV_torusScalarTestNorm_finsetSum_le
    {ι : Type*} (L : ℝ) [Fact (0 < L)] (F : ReferenceUVSquareTorus L → ℂ) (hF : Continuous F)
    (S : Finset ι) (μ : ι → VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    (hf : ∀ i ∈ S, IsFiniteMeasure (μ i).variation) :
    referenceUV_torusScalarTestNorm L F (∑ i ∈ S, μ i) ≤
      ∑ i ∈ S, referenceUV_torusScalarTestNorm L F (μ i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [referenceUV_torusScalarTestNorm_zero]
  | @insert i S hi ih =>
    have hi' := hf i (Finset.mem_insert_self i S)
    have hs' (j : ι) (hj : j ∈ S) := hf j (Finset.mem_insert_of_mem hj)
    have : IsFiniteMeasure (∑ j ∈ S, (μ j).variation) := by
      constructor
      rw [Measure.finsetSum_apply]
      exact ENNReal.sum_lt_top.mpr fun j hj => (hs' j hj).measure_univ_lt_top
    have : IsFiniteMeasure (∑ j ∈ S, μ j).variation :=
      isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le S μ)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (referenceUV_torusScalarTestNorm_add_le L F hF _ _).trans (add_le_add le_rfl (ih hs'))

end TiltedIsing.Impl.RG
