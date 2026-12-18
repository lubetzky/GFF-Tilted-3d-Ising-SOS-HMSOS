-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryPatchKernel
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryWindowLimits

/-! # Finite tiling cylinder mixtures and their errors -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section

/-- Mix a normalized code kernel against a finite reference record. -/
def sosHistoryPatchMixture {J X : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSpace X] (μ : Measure J) (K : J → PMF X) : Measure X :=
  ∑ j, μ {j} • (K j).toMeasure

/-- Real mass of a coded event is the finite scalar mixture. -/
theorem sosHistoryPatchMixture_real {J X : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSpace X] (μ : Measure J) [IsProbabilityMeasure μ] (K : J → PMF X)
    (E : Set X) :
    (sosHistoryPatchMixture μ K).real E = ∑ j, μ.real {j} * (K j).toMeasure.real E := by
  unfold sosHistoryPatchMixture
  simp only [Measure.real, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun j _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  exact Finset.sum_congr rfl fun j _ => ENNReal.toReal_mul

/-- Convergence on the finitely many tiling records controls the kernel
mixture uniformly over every event of its output alphabet. -/
theorem sosHistoryPatchMixture_error {J X : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSpace X] (μ ν : Measure J) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (K : J → PMF X) (E : Set X) :
    |(sosHistoryPatchMixture μ K).real E - (sosHistoryPatchMixture ν K).real E| ≤
      ∑ j, |μ.real {j} - ν.real {j}| := by
  rw [sosHistoryPatchMixture_real μ K E, sosHistoryPatchMixture_real ν K E,
    ← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  have h := measureReal_mono (μ := (K j).toMeasure) (Set.subset_univ E)
  rw [probReal_univ] at h
  rw [abs_mul, abs_of_nonneg measureReal_nonneg]
  exact mul_le_of_le_one_right (abs_nonneg _) h

end
end TiltedIsing.Impl.Transfer
end
