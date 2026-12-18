-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryNormalizedKernel
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointConditioning

/-! # Joint finite-window approximation before Palm conditioning

Averaging at the actual SOS reference atoms gives the source bound for
the joint tiling and history window. Its normalization is the original
diagonal partition function.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos
open MeasureTheory
open scoped Function
open scoped Classical ENNReal
noncomputable section

local instance sosHistoryWindowErrorInstance1 (n a b : ℕ+) : Fintype (RootingVolumeTorusTiling n a b) := Fintype.ofFinite _
local instance sosHistoryWindowErrorInstance2 {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

section Fibers
variable {n a b : ℕ+} {D : Type*} [MeasurableSpace D]
    (β : ℝ) (decorate : SosPhysicalDiagonalHistory n a b → D)

private abbrev atomMeasure :=
  sosPhysicalDiagonalMeasure β (decorate ∘ (sosPhysicalDiagonalHistoryEquiv n a b).symm)

private theorem sosPhysicalDiagonalMeasure_referenceSupport :
    atomMeasure β decorate {p | p.1 ∉ Set.range (hmsosPhysicalReferenceEdgeField (n := n) (Θ₁ := a) (Θ₂ := b))} = 0 := by
  classical
  let S : Set (PhysicalPalmDiagonalData D) := {p | p.1 ∉ Set.range
    (hmsosPhysicalReferenceEdgeField (n := n) (Θ₁ := a) (Θ₂ := b))}
  have hS : MeasurableSet S := by
    exact (measurable_fst : Measurable (Prod.fst : PhysicalPalmDiagonalData D → _))
      ((Set.finite_range (hmsosPhysicalReferenceEdgeField (n := n) (Θ₁ := a) (Θ₂ := b))).measurableSet.compl)
  change atomMeasure β decorate S = 0
  unfold atomMeasure sosPhysicalDiagonalMeasure
  rw [Measure.smul_apply, Measure.sum_apply _ hS]
  simp only [Measure.smul_apply, smul_eq_mul]
  have hq (q : PhysicalSosDiagonalOrbit n a b) :
      sosPhysicalDiagonalObservation (decorate ∘ (sosPhysicalDiagonalHistoryEquiv n a b).symm) q ∉ S := by
    obtain ⟨p, rfl⟩ := (sosPhysicalDiagonalHistoryEquiv n a b).surjective q
    change (sosPhysicalDiagonalObservation (decorate ∘ (sosPhysicalDiagonalHistoryEquiv n a b).symm)
      (sosPhysicalDiagonalHistoryEquiv n a b p)).1 ∉ (Set.range (hmsosPhysicalReferenceEdgeField
        (n := n) (Θ₁ := a) (Θ₂ := b)))ᶜ
    rw [sosHistoryEdgeField]
    exact fun hn => hn (Set.mem_range_self _)
  have hq' (q : PhysicalSosDiagonalOrbit n a b) :
      Measure.dirac (sosPhysicalDiagonalObservation
        (decorate ∘ (sosPhysicalDiagonalHistoryEquiv n a b).symm) q) S = 0 := by
    rw [Measure.dirac_apply' _ hS, Set.indicator_of_notMem (hq q)]
  simp only [hq', mul_zero, tsum_zero]

private theorem sosPhysicalDiagonalMeasure_real_event (E : Set (PhysicalPalmDiagonalData D))
    (hE : MeasurableSet E) (hβ : 0 < β) :
    (atomMeasure β decorate).real E = ∑ M : RootingVolumeTorusTiling n a b,
      (atomMeasure β decorate).real ({hmsosPhysicalReferenceEdgeField M} ×ˢ {d | (hmsosPhysicalReferenceEdgeField M, d) ∈ E}) := by
  let := sosPhysicalDiagonalMeasure_isProbabilityMeasure β hβ
    (decorate ∘ (sosPhysicalDiagonalHistoryEquiv n a b).symm)
  let R : Set (PhysicalPalmDiagonalData D) := {p | p.1 ∈ Set.range
    (hmsosPhysicalReferenceEdgeField (n := n) (Θ₁ := a) (Θ₂ := b))}
  let F (M : RootingVolumeTorusTiling n a b) : Set (PhysicalPalmDiagonalData D) :=
    {hmsosPhysicalReferenceEdgeField M} ×ˢ {d | (hmsosPhysicalReferenceEdgeField M, d) ∈ E}
  have hR : atomMeasure β decorate Rᶜ = 0 := sosPhysicalDiagonalMeasure_referenceSupport β decorate
  have hU : (⋃ M, F M) = E ∩ R := by
    ext p
    rcases p with ⟨x,d⟩
    simp only [Set.mem_iUnion, F, Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Set.mem_inter_iff, R, Set.mem_range]
    constructor
    · rintro ⟨M, rfl, hM⟩
      exact ⟨hM, M, rfl⟩
    · rintro ⟨hp, M, rfl⟩
      exact ⟨M, rfl, hp⟩
  have hd : Pairwise (Disjoint on F) := by
    intro M N hne
    refine Set.disjoint_left.mpr fun p hp hq => hne
      (hmsosPhysicalReferenceEdgeField_injective ?_)
    exact (Set.mem_singleton_iff.mp hp.1).symm.trans (Set.mem_singleton_iff.mp hq.1)
  have hm (M : RootingVolumeTorusTiling n a b) : MeasurableSet (F M) :=
    (measurableSet_singleton _).prod ((measurable_const.prodMk measurable_id) hE)
  rw [← measureReal_iUnion_fintype hd hm, hU]
  exact congrArg ENNReal.toReal (measure_inter_conull hR).symm

end Fibers

/-- The unconditioned diagonal reference cylinder carries the original
matching weight, normalized by the sum of full history partitions. -/
theorem sosPhysicalDiagonalMeasure_referenceMass {n a b : ℕ+} {β : ℝ} {D : Type*}
    [MeasurableSpace D]
    (B : SosEnlargedCoefficientScales n a b β) (hβpos : 0 < β)
    (hβ : sosKernelTemperatureThreshold ≤ β)
    (decorate : SosPhysicalDiagonalHistory n a b → D) (M : RootingVolumeTorusTiling n a b) :
    (sosPhysicalDiagonalMeasure β (decorate ∘ (sosPhysicalDiagonalHistoryEquiv n a b).symm)).real
      ({hmsosPhysicalReferenceEdgeField M} ×ˢ Set.univ) =
      physicalSosMatchingPartition β M /
        ∑' N : RootingVolumeTorusTiling n a b, physicalSosMatchingPartition β N := by
  have hf := sosPhysicalDiagonalMeasure_referenceFiber β B hβ decorate M
    (Set.univ : Set D) MeasurableSet.univ
  dsimp only at hf
  simp only [measure_univ, mul_one] at hf
  rw [Measure.real, hf, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (show 0 ≤ physicalSosDiagonalPartition β n a b from
      tsum_nonneg fun _ => Real.exp_nonneg _),
    sosCompleteHistoryPartition_toReal, sosDiagonal_normalizer_eq_matchingSum β hβpos,
    div_eq_inv_mul]

/-- An arbitrary finite reference query has exactly the original SOS
image-law masses. -/
theorem sosPhysicalDiagonalMeasure_referenceEvent {n a b : ℕ+} {β : ℝ} {D : Type*}
    [MeasurableSpace D]
    (B : SosEnlargedCoefficientScales n a b β) (hβpos : 0 < β)
    (hβ : sosKernelTemperatureThreshold ≤ β)
    (decorate : SosPhysicalDiagonalHistory n a b → D)
    (E : Set ((HexVertex × HexVertex) → Bool)) (hE : MeasurableSet E) :
    (sosPhysicalDiagonalMeasure β (decorate ∘ (sosPhysicalDiagonalHistoryEquiv n a b).symm)).real
      (E ×ˢ Set.univ) =
      sosImageExpectation β (fun M : RootingVolumeTorusTiling n a b =>
        if hmsosPhysicalReferenceEdgeField M ∈ E then 1 else 0) := by
  rw [sosPhysicalDiagonalMeasure_real_event β decorate _ (hE.prod MeasurableSet.univ) hβpos]
  unfold sosImageExpectation
  rw [div_eq_mul_inv, tsum_fintype, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro M _
  by_cases hM : hmsosPhysicalReferenceEdgeField M ∈ E
  · have he : {d : D | (hmsosPhysicalReferenceEdgeField M, d) ∈ E ×ˢ Set.univ} = Set.univ := by
      ext d
      simp [hM]
    simp only [he, ite_eq_left hM, mul_one]
    rw [sosPhysicalDiagonalMeasure_referenceMass B hβpos hβ, div_eq_mul_inv]
  · have he : {d : D | (hmsosPhysicalReferenceEdgeField M, d) ∈ E ×ˢ Set.univ} = ∅ := by
      ext d
      simp [hM]
    rw [he]
    simp [hM]

/-- An arbitrary measurable event of the actual diagonal law is the
image-law average of its complete-history fiber probabilities. This
applies jointly to multiple windows, including windows with different
chart centers. -/
theorem sosPhysicalDiagonalMeasure_event_eq_imageExpectation
    {n a b : ℕ+} {β : ℝ} {D : Type*} [MeasurableSpace D]
    (B : SosEnlargedCoefficientScales n a b β)
    (hβpos : 0 < β) (hβ : sosKernelTemperatureThreshold ≤ β)
    (decorate : SosPhysicalDiagonalHistory n a b → D)
    (E : Set (PhysicalPalmDiagonalData D)) (hE : MeasurableSet E) :
    (sosPhysicalDiagonalMeasure β (decorate ∘ (sosPhysicalDiagonalHistoryEquiv n a b).symm)).real E =
      sosImageExpectation β (fun M : RootingVolumeTorusTiling n a b =>
        ((sosCompleteHistoryPMF B (sosPhysicalImageReference M)
          (sosPhysicalImageReference_monotone M) hβ).map (fun h => decorate ⟨M,h⟩)).toMeasure.real
          {d | (hmsosPhysicalReferenceEdgeField M,d) ∈ E}) := by
  rw [sosPhysicalDiagonalMeasure_real_event β decorate E hE hβpos]
  unfold sosImageExpectation
  rw [div_eq_mul_inv, tsum_fintype, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro M _
  let E' : Set D := {d | (hmsosPhysicalReferenceEdgeField M,d) ∈ E}
  have hE' : MeasurableSet E' := (measurable_const.prodMk measurable_id) hE
  have hf := sosPhysicalDiagonalMeasure_referenceFiber β B hβ decorate M E' hE'
  dsimp only at hf
  change (atomMeasure β decorate).real ({hmsosPhysicalReferenceEdgeField M} ×ˢ E') = _
  rw [Measure.real, hf, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (show 0 ≤ physicalSosDiagonalPartition β n a b by
      exact tsum_nonneg fun _ => Real.exp_nonneg _),
    sosCompleteHistoryPartition_toReal, sosDiagonal_normalizer_eq_matchingSum β hβpos]
  simp only [Measure.real, E']
  ring

/-- Averaging the coded window probability over exact physical matching
weights produces the restricted-kernel approximation on every joint
event, including events depending on the reference. -/
theorem sosPhysicalDiagonalHistoryKernel_annealedError
    {n a b : ℕ+} {β ρ : ℝ} {center : DiagonalPoint}
    (B : SosEnlargedCoefficientScales n a b β)
    (charts : ∀ M : RootingVolumeTorusTiling n a b,
      SosPhysicalRadiusHistoryChart (sosPhysicalImageReference M) β ρ center)
    (hβpos : 0 < β) (hβ : sosPlanarKernelThreshold ≤ β)
    (hβ' : sosKernelTemperatureThreshold ≤ β)
    (A : Finset HexVertex) (hA : ∀ x ∈ A, periodDistance true (triangleCenter x) center ≤ ρ+1)
    (E : Set (PhysicalPalmDiagonalData SosPlanarHistoryObservation)) (hE : MeasurableSet E) :
    let decorate (p : SosPhysicalDiagonalHistory n a b) :=
      (charts p.1).completeObservation (sosPhysicalImageReference_monotone p.1) B A p.2
    let P := sosPhysicalDiagonalMeasure β (decorate ∘ (sosPhysicalDiagonalHistoryEquiv n a b).symm)
    let K (M : RootingVolumeTorusTiling n a b) :=
      sosPlanarNormalizedHistoryKernel hβ B (charts M).tiles
        ⟨planarHistory_reference (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M),
          (charts M).inReference⟩ A
    |P.real E - sosImageExpectation β (fun M => (K M).toMeasure.real
      {d | (hmsosPhysicalReferenceEdgeField M, d) ∈ E})| ≤
      sosImageExpectation β (sosPhysicalImageLocalTV B hβ'
        (A.image (quotientHex (diagonalLattice n a b))) (flatTorusProjection n a b center) ρ) := by
  dsimp only
  let e := sosPhysicalDiagonalHistoryEquiv n a b
  let obs (p : SosPhysicalDiagonalHistory n a b) :=
    (charts p.1).completeObservation (sosPhysicalImageReference_monotone p.1) B A p.2
  let P := sosPhysicalDiagonalMeasure β (obs ∘ e.symm)
  let Z := ∑' M : RootingVolumeTorusTiling n a b, physicalSosMatchingPartition β M
  let w (M : RootingVolumeTorusTiling n a b) := physicalSosMatchingPartition β M / Z
  have hw (M : RootingVolumeTorusTiling n a b) : 0 ≤ w M :=
    div_nonneg (sosImageWeight_nonneg β M) (sosInteractingWitnessPartition_pos β hβpos n a b).le
  let E' (M : RootingVolumeTorusTiling n a b) :=
    {d | (hmsosPhysicalReferenceEdgeField M, d) ∈ E}
  let K (M : RootingVolumeTorusTiling n a b) :=
    sosPlanarNormalizedHistoryKernel hβ B (charts M).tiles
      ⟨planarHistory_reference (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M),
        (charts M).inReference⟩ A
  let δ := sosPhysicalImageLocalTV B hβ' (A.image (quotientHex (diagonalLattice n a b)))
    (flatTorusProjection n a b center) ρ
  have hpoint (M : RootingVolumeTorusTiling n a b) :
      |P.real ({hmsosPhysicalReferenceEdgeField M} ×ˢ E' M) -
        w M * (K M).toMeasure.real (E' M)| ≤ w M * δ M := by
    let C := charts M
    let ψ := sosPhysicalImageReference M
    let hψ := sosPhysicalImageReference_monotone M
    let g := sosNormalizePlanarHistoryObservation (C.canonicalReference hψ)
    have h := sosPhysicalCompleteHistoryCodeKernel_error B ψ hψ C.tiles C.inReference center
      (ρ+1) C.tileMargin C.bounded C.geometry C.box C.large hβ hβ' A hA (g ⁻¹' E' M)
    dsimp only at h
    have hproj :
        @Finset.image _ _ (Classical.decEq (PeriodicTile n a b)) (projectPeriodicTile n a b) C.tiles =
          sosReferenceRadiusTiles ψ (flatTorusProjection n a b center) ρ :=
      (congrArg (fun i => @Finset.image _ (PeriodicTile n a b) i (projectPeriodicTile n a b) C.tiles)
        (Subsingleton.elim _ _)).trans C.projects
    rw [hproj, sosAllowedComponentTypes_referenceRadiusTiles] at h
    have hf := sosPhysicalDiagonalMeasure_referenceFiber β B hβ' obs M (E' M) MeasurableSet.of_discrete
    dsimp only at hf
    rw [Measure.real, hf, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (show 0 ≤ physicalSosDiagonalPartition β n a b by
        exact tsum_nonneg fun _ => Real.exp_nonneg _),
      sosCompleteHistoryPartition_toReal, sosDiagonal_normalizer_eq_matchingSum β hβpos]
    change |Z⁻¹ * physicalSosMatchingPartition β M * _ - _| ≤ _
    rw [show Z⁻¹ * physicalSosMatchingPartition β M = w M by simp [w, div_eq_mul_inv, mul_comm],
      ← mul_sub, abs_mul, abs_of_nonneg (hw M)]
    apply mul_le_mul_of_nonneg_left _ (hw M)
    have hg : Measurable g := measurable_of_countable _
    let π := (sosCompleteHistoryPMF B ψ hψ hβ').map
      (sosPhysicalCompleteHistoryObservation B ψ hψ C.tiles C.inReference center (ρ+1)
        C.tileMargin C.bounded C.geometry C.box C.large
        (A.image (quotientHex (diagonalLattice n a b))))
    let κ := (sosPlanarHistoryCodeKernel hβ B C.tiles
      ⟨planarHistory_reference ψ hψ, C.inReference⟩ A).map SosPlanarHistoryObservation.ofCodes
    have hm (p : PMF SosPlanarHistoryObservation) :
        ((p.map g).toMeasure (E' M)).toReal = (p.toMeasure (g ⁻¹' E' M)).toReal :=
      congrArg ENNReal.toReal (PMF.toMeasure_map_apply _ _ _ hg MeasurableSet.of_discrete)
    have hp : π.map g = (sosCompleteHistoryPMF B ψ hψ hβ').map (fun h => obs ⟨M,h⟩) := by
      unfold π
      rw [PMF.map_comp]
      rfl
    have hk : κ.map g = K M := by
      unfold κ
      rw [PMF.map_comp]
      rfl
    rw [← hp, ← hk, Measure.real, hm, hm]
    exact h
  change |P.real E - sosImageExpectation β (fun M => (K M).toMeasure.real (E' M))| ≤ _
  rw [sosPhysicalDiagonalMeasure_real_event β obs E hE hβpos]
  have hi (f : RootingVolumeTorusTiling n a b → ℝ) :
      sosImageExpectation β f = ∑ M, w M * f M := by
    simp only [sosImageExpectation, tsum_fintype, w, Z, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro M _
    ring
  rw [hi, ← Finset.sum_sub_distrib]
  change _ ≤ sosImageExpectation β δ
  rw [hi]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun M _ => hpoint M

/-- The unconditioned failure probability is bounded by the annealed
locality error, since the planar kernel always emits a finite list. -/
theorem sosPhysicalDiagonalHistoryKernel_failure
    {n a b : ℕ+} {β ρ : ℝ} {center : DiagonalPoint}
    (B : SosEnlargedCoefficientScales n a b β)
    (charts : ∀ M : RootingVolumeTorusTiling n a b,
      SosPhysicalRadiusHistoryChart (sosPhysicalImageReference M) β ρ center)
    (hβpos : 0 < β) (hβ : sosPlanarKernelThreshold ≤ β) (hβ' : sosKernelTemperatureThreshold ≤ β)
    (A : Finset HexVertex) (hA : ∀ x ∈ A, periodDistance true (triangleCenter x) center ≤ ρ+1) :
    let decorate (p : SosPhysicalDiagonalHistory n a b) :=
      (charts p.1).completeObservation (sosPhysicalImageReference_monotone p.1) B A p.2
    let P := sosPhysicalDiagonalMeasure β (decorate ∘ (sosPhysicalDiagonalHistoryEquiv n a b).symm)
    P.real (Set.univ ×ˢ {SosPlanarHistoryObservation.failed}) ≤
      sosImageExpectation β (sosPhysicalImageLocalTV B hβ'
        (A.image (quotientHex (diagonalLattice n a b))) (flatTorusProjection n a b center) ρ) := by
  dsimp only
  let E : Set (PhysicalPalmDiagonalData SosPlanarHistoryObservation) :=
    Set.univ ×ˢ {SosPlanarHistoryObservation.failed}
  have h := sosPhysicalDiagonalHistoryKernel_annealedError B charts hβpos hβ hβ' A hA E
    (MeasurableSet.univ.prod (measurableSet_singleton _))
  dsimp only at h
  have hzero (M : RootingVolumeTorusTiling n a b) :
      (sosPlanarNormalizedHistoryKernel hβ B (charts M).tiles
        ⟨planarHistory_reference (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M),
          (charts M).inReference⟩ A).toMeasure.real
        {d | (hmsosPhysicalReferenceEdgeField M, d) ∈ E} = 0 := by
    have he : {d | (hmsosPhysicalReferenceEdgeField M, d) ∈ E} =
        {SosPlanarHistoryObservation.failed} := by ext z; simp [E]
    rw [he, Measure.real]
    exact congrArg ENNReal.toReal (sosPlanarNormalizedHistoryKernel_none hβ B (charts M).tiles _ A)
  simp only [hzero, sosImageExpectation_const β hβpos, sub_zero,
    abs_of_nonneg measureReal_nonneg] at h
  exact h

end
end TiltedIsing.Impl.Transfer
end
