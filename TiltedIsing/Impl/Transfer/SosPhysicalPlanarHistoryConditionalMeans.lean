-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryWindowError
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryChartVolume
import TiltedIsing.Impl.Sos.ConditionalLocalityImageAveraging

/-! # Annealed approximation of conditional SOS event probabilities -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal
noncomputable section

local instance sosConditionalMeansMatchingFintype (n a b : ℕ+) :
    Fintype (RootingVolumeTorusTiling n a b) := Fintype.ofFinite _
local instance sosConditionalMeansTileEq (n a b : ℕ+) :
    DecidableEq (PeriodicTile n a b) := Classical.decEq _
local instance sosConditionalMeansTriangleEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

private theorem sosImageExpectation_sub (β : ℝ) {n a b : ℕ+}
    (f g : RootingVolumeTorusTiling n a b → ℝ) :
    sosImageExpectation β f - sosImageExpectation β g =
      sosImageExpectation β (fun M => f M - g M) := by
  unfold sosImageExpectation
  simp only [tsum_fintype, mul_sub, Finset.sum_sub_distrib, sub_div]

/-- The annealed locality error bounds the mean absolute error of the
conditional probabilities. Choosing the event or its complement
separately at each finite reference retains the absolute value before
averaging. -/
theorem sosPhysicalDiagonalHistoryKernel_annealedMeanError
    {n a b : ℕ+} {β r : ℝ} {o : DiagonalPoint}
    (B : SosEnlargedCoefficientScales n a b β)
    (C : SosPhysicalHistoryChartSystem n a b β r o)
    (hβpos : 0 < β) (hβ : sosPlanarKernelThreshold ≤ β)
    (hβ' : sosKernelTemperatureThreshold ≤ β)
    (A : Finset HexVertex) (hA : ∀ x ∈ A, periodDistance true (triangleCenter x) o ≤ r+1)
    (S : RootingVolumeTorusTiling n a b → Set SosPlanarHistoryObservation) :
    let p (M : RootingVolumeTorusTiling n a b) :=
      ((sosCompleteHistoryPMF B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M)
        hβ').map (fun h => (C M).completeObservation (sosPhysicalImageReference_monotone M) B A h)).toMeasure
    let k (M : RootingVolumeTorusTiling n a b) :=
      (sosPlanarNormalizedHistoryKernel hβ B (C M).tiles
        ⟨planarHistory_reference (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M),
          (C M).inReference⟩ A).toMeasure
    sosImageExpectation β (fun M => |(p M).real (S M) - (k M).real (S M)|) ≤
      sosImageExpectation β (sosPhysicalImageLocalTV B hβ'
        (A.image (quotientHex (diagonalLattice n a b))) (flatTorusProjection n a b o) r) := by
  intro p k
  let T (M : RootingVolumeTorusTiling n a b) :=
    if (k M).real (S M) ≤ (p M).real (S M) then S M else (S M)ᶜ
  let E : Set (PhysicalPalmDiagonalData SosPlanarHistoryObservation) :=
    ⋃ M : RootingVolumeTorusTiling n a b, {hmsosPhysicalReferenceEdgeField M} ×ˢ T M
  have hE : MeasurableSet E :=
    MeasurableSet.iUnion fun _ => (measurableSet_singleton _).prod MeasurableSet.of_discrete
  have hsection (M : RootingVolumeTorusTiling n a b) :
      {d | (hmsosPhysicalReferenceEdgeField M,d) ∈ E} = T M := by
    ext d
    constructor
    · intro hd
      obtain ⟨N, hn⟩ := Set.mem_iUnion.mp hd
      have he : hmsosPhysicalReferenceEdgeField M = hmsosPhysicalReferenceEdgeField N := hn.1
      exact (hmsosPhysicalReferenceEdgeField_injective he).symm ▸ hn.2
    · intro hd
      exact Set.mem_iUnion.mpr ⟨M,rfl,hd⟩
  have hL := sosPhysicalDiagonalHistoryKernel_annealedError B C hβpos hβ hβ' A hA E hE
  dsimp only at hL
  let obs (q : SosPhysicalDiagonalHistory n a b) :=
    (C q.1).completeObservation (sosPhysicalImageReference_monotone q.1) B A q.2
  have hP := sosPhysicalDiagonalMeasure_event_eq_imageExpectation B hβpos hβ' obs E hE
  change (sosPhysicalDiagonalMeasure β (obs ∘ (sosPhysicalDiagonalHistoryEquiv n a b).symm)).real E =
    sosImageExpectation β (fun M => (p M).real {d | (hmsosPhysicalReferenceEdgeField M,d) ∈ E}) at hP
  rw [hP] at hL
  change |sosImageExpectation β (fun M => (p M).real {d | (hmsosPhysicalReferenceEdgeField M,d) ∈ E}) -
    sosImageExpectation β (fun M => (k M).real {d | (hmsosPhysicalReferenceEdgeField M,d) ∈ E})| ≤ _ at hL
  simp only [hsection, sosImageExpectation_sub] at hL
  have he (M : RootingVolumeTorusTiling n a b) :
      (p M).real (T M) - (k M).real (T M) = |(p M).real (S M) - (k M).real (S M)| := by
    let : IsProbabilityMeasure (p M) := inferInstanceAs (IsProbabilityMeasure (PMF.toMeasure _))
    let : IsProbabilityMeasure (k M) := inferInstanceAs (IsProbabilityMeasure (PMF.toMeasure _))
    by_cases h : (k M).real (S M) ≤ (p M).real (S M)
    · rw [show T M = S M from if_pos h, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [show T M = (S M)ᶜ from if_neg h,
        probReal_compl_eq_one_sub MeasurableSet.of_discrete,
        probReal_compl_eq_one_sub MeasurableSet.of_discrete,
        abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
      ring
  simp only [he] at hL
  exact (le_abs_self _).trans hL

/-- On each exact finite reference fiber the common-chart readouts
agree off the failure tag of the smaller chart. The failure mass thus
bounds the conditional event comparison, uniformly over events. -/
theorem sosPhysicalHistoryVolumeChart_eventError
    {n a b : ℕ+} {β r : ℝ} {o p : DiagonalPoint}
    (hB : Nonempty (SosEnlargedCoefficientScales n a b β))
    (hC : Nonempty (SosPhysicalHistoryChartSystem n a b β
      (sosPhysicalHistoryVolumeRadius n a b β o) o))
    (C : SosPhysicalHistoryChartSystem n a b β r p)
    (hβ' : sosKernelTemperatureThreshold ≤ β) (A : Finset HexVertex)
    (hr : r + periodDistance true p o ≤ (sosPhysicalHistoryVolumeRadius n a b β o : ℝ))
    (hlarge : ∀ x ∈ A, periodDistance true (triangleCenter x) o ≤
      (sosPhysicalHistoryVolumeRadius n a b β o : ℝ) + 1)
    (M : RootingVolumeTorusTiling n a b) (S : Set SosPlanarHistoryObservation) :
    let B := hB.some
    let π := sosCompleteHistoryPMF B (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M) hβ'
    let v := (π.map (fun h => sosPhysicalHistoryVolumeObservation β o ⟨M,h⟩ A)).toMeasure
    let pM := (π.map (fun h => (C M).completeObservation
      (sosPhysicalImageReference_monotone M) B A h)).toMeasure
    |v.real S - pM.real S| ≤ pM.real {SosPlanarHistoryObservation.failed} := by
  intro B π₀ v pM
  let bad : Set SosPlanarHistoryObservation := {SosPlanarHistoryObservation.failed}
  let φ := sosPhysicalImageReference M
  let hφ := sosPhysicalImageReference_monotone M
  let H := twoStepHistory n a b φ hφ
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let π := sosCompleteHistoryPMF B φ hφ hβ'
  let f (h : H) := sosPhysicalHistoryVolumeObservation β o ⟨M,h⟩ A
  let g (h : H) := (C M).completeObservation hφ B A h
  have hf : Measurable f := fun _ _ => trivial
  have hg : Measurable g := fun _ _ => trivial
  have hbad : MeasurableSet bad := MeasurableSet.of_discrete
  have hsame : ∀ᵐ h ∂π.toMeasure, h ∉ g ⁻¹' bad → f h = g h := by
    apply ae_of_all
    intro h hh
    have hh' : g h ≠ SosPlanarHistoryObservation.failed := hh
    have hcontained : ∀ d ∈ (SosPhysicalRadiusHistoryChart.observeFamily hφ B
        (sosHistory_overlapGasEquiv B φ hφ h) A).val,
        d.1 ⊆ (C M).tiles.image (projectPeriodicTile n a b) := by
      intro d hd
      by_contra hnot
      exact hh' (((C M).completeObservation_eq_none_iff hφ B A h).mpr ⟨d, hd, hnot⟩)
    have htiles := sosPhysicalRadiusHistoryChart_tiles_subset_of_centerDistance hφ (C M) (hC.some M) hr
    unfold f sosPhysicalHistoryVolumeObservation
    dsimp only
    rw [dite_eq_left hB, dite_eq_left hC, ite_eq_left hlarge]
    exact ((C M).normalizedObservation_eq_of_contained hφ B (hC.some M) htiles _ hcontained).symm
  have h := sosHistoryWindow_eventDifference_le_of_ae_agreement π.toMeasure f g hf hg
    (g ⁻¹' bad) (hg hbad) hsame S MeasurableSet.of_discrete
  rwa [← map_measureReal_apply hg hbad, PMF.toMeasure_map f π hf, PMF.toMeasure_map g π hg] at h

/-- The conditional event probability of the growing volume readout is
within twice the annealed locality error of the fixed-radius kernel.
The first error is the probability that the complete list leaves the
smaller chart. The second is the kernel approximation on that chart. -/
theorem sosPhysicalHistoryVolumeKernel_annealedMeanError
    {n a b : ℕ+} {β r : ℝ} {o p : DiagonalPoint}
    (hB : Nonempty (SosEnlargedCoefficientScales n a b β))
    (hC : Nonempty (SosPhysicalHistoryChartSystem n a b β
      (sosPhysicalHistoryVolumeRadius n a b β o) o))
    (C : SosPhysicalHistoryChartSystem n a b β r p)
    (hβpos : 0 < β) (hβ : sosPlanarKernelThreshold ≤ β)
    (hβ' : sosKernelTemperatureThreshold ≤ β)
    (A : Finset HexVertex) (hA : ∀ x ∈ A, periodDistance true (triangleCenter x) p ≤ r + 1)
    (hr : r + periodDistance true p o ≤ (sosPhysicalHistoryVolumeRadius n a b β o : ℝ))
    (hlarge : ∀ x ∈ A, periodDistance true (triangleCenter x) o ≤
      (sosPhysicalHistoryVolumeRadius n a b β o : ℝ) + 1)
    (S : RootingVolumeTorusTiling n a b → Set SosPlanarHistoryObservation) :
    let B := hB.some
    let v (M : RootingVolumeTorusTiling n a b) :=
      ((sosCompleteHistoryPMF B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M)
        hβ').map (fun h => sosPhysicalHistoryVolumeObservation β o ⟨M,h⟩ A)).toMeasure
    let k (M : RootingVolumeTorusTiling n a b) :=
      (sosPlanarNormalizedHistoryKernel hβ B (C M).tiles
        ⟨planarHistory_reference (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M),
          (C M).inReference⟩ A).toMeasure
    sosImageExpectation β (fun M => |(v M).real (S M) - (k M).real (S M)|) ≤
      2 * sosImageExpectation β (sosPhysicalImageLocalTV B hβ'
        (A.image (quotientHex (diagonalLattice n a b))) (flatTorusProjection n a b p) r) := by
  intro B v k
  let pM (M : RootingVolumeTorusTiling n a b) :=
    ((sosCompleteHistoryPMF B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M)
      hβ').map (fun h => (C M).completeObservation (sosPhysicalImageReference_monotone M) B A h)).toMeasure
  let bad : Set SosPlanarHistoryObservation := {SosPlanarHistoryObservation.failed}
  have hpoint (M : RootingVolumeTorusTiling n a b) :
      |(v M).real (S M) - (pM M).real (S M)| ≤ (pM M).real bad :=
    sosPhysicalHistoryVolumeChart_eventError hB hC C hβ' A hr hlarge M (S M)
  have h₁ := sosPhysicalDiagonalHistoryKernel_annealedMeanError B C hβpos hβ hβ' A hA S
  change sosImageExpectation β (fun M => |(pM M).real (S M) - (k M).real (S M)|) ≤ _ at h₁
  have hk (M : RootingVolumeTorusTiling n a b) : (k M).real bad = 0 := by
    unfold Measure.real
    change ((sosPlanarNormalizedHistoryKernel hβ B (C M).tiles
      ⟨planarHistory_reference (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M),
        (C M).inReference⟩ A).toMeasure {none}).toReal = 0
    rw [sosPlanarNormalizedHistoryKernel_none, ENNReal.toReal_zero]
  have h₂ := sosPhysicalDiagonalHistoryKernel_annealedMeanError B C hβpos hβ hβ' A hA (fun _ => bad)
  change sosImageExpectation β (fun M => |(pM M).real bad - (k M).real bad|) ≤ _ at h₂
  simp only [hk, sub_zero, abs_of_nonneg measureReal_nonneg] at h₂
  have h₃ := sosImageExpectation_mono β hβpos fun M =>
    (abs_sub_le ((v M).real (S M)) ((pM M).real (S M)) ((k M).real (S M))).trans
      (add_le_add (hpoint M) le_rfl)
  rw [sosImageExpectation_add] at h₃
  exact h₃.trans (by linarith)

end
end TiltedIsing.Impl.Transfer
end
