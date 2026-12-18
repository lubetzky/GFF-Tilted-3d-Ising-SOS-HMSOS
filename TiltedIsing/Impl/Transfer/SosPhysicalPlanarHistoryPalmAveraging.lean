-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryPalmKernel
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitErgodicity
import TiltedIsing.Impl.Sos.ConditionalLocalityImageAveraging

/-! # Averaging the coded Palm history error

The exact Palm error is the average under the retained physical tiling
law. Its bound uses the unconditioned SOS image-law error divided by
the probability of the horizontal face.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos
open MeasureTheory
open scoped Classical ENNReal
noncomputable section

local instance palmAveragingTilingFinite (n a b : ℕ+) :
    Fintype (RootingVolumeTorusTiling n a b) := Fintype.ofFinite _
local instance palmAveragingQuotientEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- The full history partition at a reference is its physical matching
partition. -/
theorem sosCompleteHistoryPartition_toReal {n a b : ℕ+}
    (β : ℝ) (M : RootingVolumeTorusTiling n a b) :
    (∑' h : twoStepHistory n a b (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M), ENNReal.ofReal (Real.exp (-β * h.excess))).toReal =
      physicalSosMatchingPartition β M := by
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  unfold physicalSosMatchingPartition
  rw [← (sosPhysicalMatchingFiberHistoryEquiv M).tsum_eq]
  exact tsum_congr fun h => (sosPhysicalMatchingFiberOfHistory_weight M β h).symm

/-- The diagonal normalizer is the sum of the physical matching fiber
partitions. -/
theorem sosDiagonal_normalizer_eq_matchingSum (β : ℝ) (hβ : 0 < β) (n a b : ℕ+) :
    physicalSosDiagonalPartition β n a b =
      ∑' M : RootingVolumeTorusTiling n a b, physicalSosMatchingPartition β M := by
  have hh := (physicalSos_strip_ratio β hβ n a b).2.symm.trans
    (physicalSos_partition_ratio β hβ n a b).2.2
  exact mul_left_cancel₀ (by positivity) hh

/-- A finite Palm reference atom is dominated by its original full-fiber
weight divided by the joint diagonal normalizer and the Palm probability. -/
theorem sosPhysicalConditionedHistory_referenceMass_le {n a b : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n a b β) (hβpos : 0 < β)
    (hβ : sosKernelTemperatureThreshold ≤ β)
    (decorate : SosPhysicalDiagonalHistory n a b → SosPlanarHistoryObservation)
    (M : RootingVolumeTorusTiling n a b) :
    let P := (conditionProbabilityMeasure
      (sosPhysicalDiagonalLaw β hβpos (decorate ∘ (sosPhysicalDiagonalHistoryEquiv n a b).symm))
      (physicalPalmCylinder SosPlanarHistoryObservation) :
      Measure (PhysicalPalmDiagonalData SosPlanarHistoryObservation))
    P.real ({hmsosPhysicalReferenceEdgeField M} ×ˢ Set.univ) ≤
      (physicalSosMatchingPartition β M /
        ∑' N : RootingVolumeTorusTiling n a b, physicalSosMatchingPartition β N) /
        physicalSosPalmProbability β n a b := by
  dsimp only
  let observe := decorate ∘ (sosPhysicalDiagonalHistoryEquiv n a b).symm
  let μ := sosPhysicalDiagonalLaw β hβpos observe
  let H := physicalPalmCylinder SosPlanarHistoryObservation
  let U : Set (PhysicalPalmDiagonalData SosPlanarHistoryObservation) :=
    {hmsosPhysicalReferenceEdgeField M} ×ˢ Set.univ
  let p := physicalSosPalmProbability β n a b
  have hp : 0 < p := (physicalSosPalm_probability β hβpos n a b).2
  have hH : (μ : Measure _) H = ENNReal.ofReal p :=
    sosPhysicalDiagonalMeasure_palm_mass β hβpos observe
  have hHpos : 0 < μ H := by
    apply ENNReal.coe_pos.mp
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hH]
    exact ENNReal.ofReal_pos.mpr hp
  have hμ : (μ : Measure _).real U =
      physicalSosMatchingPartition β M /
        (∑' N : RootingVolumeTorusTiling n a b, physicalSosMatchingPartition β N) := by
    have hf := sosPhysicalDiagonalMeasure_referenceFiber β B hβ decorate M
      (Set.univ : Set SosPlanarHistoryObservation) MeasurableSet.univ
    dsimp only at hf
    simp only [measure_univ, mul_one] at hf
    have hh : (μ : Measure _) U = (ENNReal.ofReal (physicalSosDiagonalPartition β n a b))⁻¹ *
        ∑' h : twoStepHistory n a b (sosPhysicalImageReference M)
          (sosPhysicalImageReference_monotone M), ENNReal.ofReal (Real.exp (-β * h.excess)) := hf
    have hZ : 0 ≤ physicalSosDiagonalPartition β n a b := tsum_nonneg fun _ => Real.exp_nonneg _
    rw [Measure.real, hh, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ,
      sosCompleteHistoryPartition_toReal, sosDiagonal_normalizer_eq_matchingSum β hβpos,
      div_eq_inv_mul]
  change (conditionProbabilityMeasure μ H : Measure _).real U ≤ _
  rw [Measure.real, hmsosConditionMeasure_eq μ H hHpos, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, hH, ENNReal.toReal_ofReal hp.le]
  have hrestrict : ((μ : Measure _).restrict H U).toReal ≤ (μ : Measure _).real U :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self U)
  simpa only [hμ, div_eq_inv_mul] using mul_le_mul_of_nonneg_left hrestrict (inv_nonneg.mpr hp.le)

/-- The source annealed locality cost bounds the sum of the absolute coded
event errors across all retained references. The event may depend on the
reference, as it does for joint tiling and history cylinders. -/
theorem sosPhysicalConditionedHistoryCodeKernel_annealedError
    {n a b : ℕ+} {β ρ : ℝ} {center : DiagonalPoint}
    (B : SosEnlargedCoefficientScales n a b β)
    (charts : ∀ M : RootingVolumeTorusTiling n a b,
      SosPhysicalRadiusHistoryChart (sosPhysicalImageReference M) β ρ center)
    (hβpos : 0 < β) (hβ : sosPlanarKernelThreshold ≤ β)
    (hβ' : sosKernelTemperatureThreshold ≤ β)
    (A : Finset HexVertex) (hA : ∀ x ∈ A, periodDistance true (triangleCenter x) center ≤ ρ+1)
    (E : RootingVolumeTorusTiling n a b → Set SosPlanarHistoryObservation) :
    let A' := A.image (quotientHex (diagonalLattice n a b))
    let decorate := sosPhysicalRadiusHistoryDecoration B charts A'
    let P := (conditionProbabilityMeasure
      (sosPhysicalDiagonalLaw β hβpos (decorate ∘ (sosPhysicalDiagonalHistoryEquiv n a b).symm))
      (physicalPalmCylinder SosPlanarHistoryObservation) :
      Measure (PhysicalPalmDiagonalData SosPlanarHistoryObservation))
    let K (M : RootingVolumeTorusTiling n a b) :=
      (sosPlanarHistoryCodeKernel hβ B (charts M).tiles
        ⟨planarHistory_reference (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M),
          (charts M).inReference⟩ A).map SosPlanarHistoryObservation.ofCodes
    ∑ M ∈ (Finset.univ : Finset (RootingVolumeTorusTiling n a b)).filter
        (fun M => hmsosPhysicalReferenceEdgeField M (blackVertex 0, whiteVertex 0) = true),
      |P.real ({hmsosPhysicalReferenceEdgeField M} ×ˢ E M) -
        P.real ({hmsosPhysicalReferenceEdgeField M} ×ˢ Set.univ) * ((K M).toMeasure (E M)).toReal| ≤
      sosImageExpectation β (sosPhysicalImageLocalTV B hβ' A'
        (flatTorusProjection n a b center) ρ) / physicalSosPalmProbability β n a b := by
  dsimp only
  let A' := A.image (quotientHex (diagonalLattice n a b))
  let decorate := sosPhysicalRadiusHistoryDecoration B charts A'
  let δ := sosPhysicalImageLocalTV B hβ' A' (flatTorusProjection n a b center) ρ
  let Z := ∑' M : RootingVolumeTorusTiling n a b, physicalSosMatchingPartition β M
  let p := physicalSosPalmProbability β n a b
  have hp : 0 < p := (physicalSosPalm_probability β hβpos n a b).2
  have hZ : 0 < Z := sosInteractingWitnessPartition_pos β hβpos n a b
  have hδ (M) : 0 ≤ δ M := ENNReal.toReal_nonneg
  let horizontal := (Finset.univ : Finset (RootingVolumeTorusTiling n a b)).filter
    (fun M => hmsosPhysicalReferenceEdgeField M (blackVertex 0, whiteVertex 0) = true)
  let g (M : RootingVolumeTorusTiling n a b) := (physicalSosMatchingPartition β M / Z / p) * δ M
  calc
    _ ≤ ∑ M ∈ horizontal, g M := by
      apply Finset.sum_le_sum
      intro M hM
      have hM' := (Finset.mem_filter.mp hM).2
      exact (sosPhysicalConditionedHistoryCodeKernel_error B charts hβpos hβ hβ' A hA M hM' (E M)).trans
        (mul_le_mul_of_nonneg_right (sosPhysicalConditionedHistory_referenceMass_le B hβpos hβ'
          decorate M) (hδ M))
    _ ≤ ∑ M, g M := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro M _ _
      exact mul_nonneg (div_nonneg (div_nonneg (sosImageWeight_nonneg β M) hZ.le) hp.le) (hδ M)
    _ = _ := by
      unfold g sosImageExpectation
      simp only [Z, p, δ, tsum_fintype, div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun M _ => by ring

end
end TiltedIsing.Impl.Transfer
end
