-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryChartLawShift
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryLimitAssembly
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitReferenceMixing
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance

/-! # Spatial reindexing of finite SOS conditional event probabilities -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal TiltedIsing.Impl.Transfer
noncomputable section

/-- The reference coordinates of a complete joint record. -/
def sosHistoryRecordEdgeField (x : SosHistoryJointRecord) : (HexVertex × HexVertex) → Bool :=
  fun e => x (Sum.inl e)

private theorem sosHistoryRecordEdgeField_measurable : Measurable sosHistoryRecordEdgeField :=
  Measurable.of_eval fun e => measurable_pi_apply (Sum.inl e)

/-- Event probability in the exact finite reference fiber. At a
reference with positive mass this is ordinary conditioning. -/
def sosHistoryConditionalEvent (P : Measure SosHistoryJointRecord)
    (E : Set SosHistoryJointRecord) (s : (HexVertex × HexVertex) → Bool) : ℝ :=
  let R := sosHistoryRecordEdgeField ⁻¹' {s}
  P.real (E ∩ R) / P.real R

/-- Conditioning a complete SOS record on its actual reference tiling
recovers the Gibbs law of the entire two-step fiber. This also applies
to a cylinder after a spatial preimage. -/
theorem sosHistoryConditionalEvent_eq_completeFiber
    {n a b : ℕ+} {β : ℝ} (hβ : 0 < β)
    (B : SosEnlargedCoefficientScales n a b β) (hβ' : sosKernelTemperatureThreshold ≤ β)
    (decorate : SosPhysicalDiagonalHistory n a b → Finset HexVertex → SosPlanarHistoryObservation)
    (E : Set SosHistoryJointRecord) (hE : MeasurableSet E) (M : RootingVolumeTorusTiling n a b) :
    let e := sosPhysicalDiagonalHistoryEquiv n a b
    let s := hmsosPhysicalReferenceEdgeField M
    let P := (sosPhysicalDiagonalMeasure β (decorate ∘ e.symm)).map sosHistoryJointRecordEquiv
    let π := sosCompleteHistoryPMF B (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M) hβ'
    sosHistoryConditionalEvent P E s =
      (π.map (fun h => decorate ⟨M,h⟩)).toMeasure.real
        {d | sosHistoryJointRecordEquiv (s,d) ∈ E} := by
  intro e s P π
  let T := sosHistoryJointRecordEquiv
  let V : Set (Finset HexVertex → SosPlanarHistoryObservation) := {d | T (s,d) ∈ E}
  have hV : MeasurableSet V := (T.measurable.comp (measurable_const.prodMk measurable_id)) hE
  let R := sosHistoryRecordEdgeField ⁻¹' {s}
  have hR : MeasurableSet R := sosHistoryRecordEdgeField_measurable (measurableSet_singleton _)
  have h₁ : T ⁻¹' (E ∩ R) = {s} ×ˢ V := by
    ext ⟨t,d⟩
    change (T (t,d) ∈ E ∧ t = s) ↔ (t = s ∧ T (s,d) ∈ E)
    exact ⟨fun ⟨h, ht⟩ => ⟨ht, ht ▸ h⟩, fun ⟨ht, h⟩ => ⟨ht.symm ▸ h, ht⟩⟩
  have h₂ : T ⁻¹' R = {s} ×ˢ (Set.univ : Set (Finset HexVertex → SosPlanarHistoryObservation)) := by
    ext ⟨t,d⟩
    change t = s ↔ t = s ∧ d ∈ Set.univ
    simp
  have hmass := sosPhysicalDiagonalMeasure_referenceFiber β B hβ' decorate M V hV
  have huniv := sosPhysicalDiagonalMeasure_referenceFiber β B hβ' decorate M
    (Set.univ : Set (Finset HexVertex → SosPlanarHistoryObservation)) MeasurableSet.univ
  let D := Finset HexVertex → SosPlanarHistoryObservation
  let μ : Measure (PhysicalPalmDiagonalData D) := sosPhysicalDiagonalMeasure β (decorate ∘ e.symm)
  let : IsProbabilityMeasure μ := sosPhysicalDiagonalMeasure_isProbabilityMeasure β hβ
    (decorate ∘ e.symm)
  let Z := ENNReal.ofReal (physicalSosDiagonalPartition β n a b)
  let w := ∑' h : twoStepHistory n a b (sosPhysicalImageReference M)
    (sosPhysicalImageReference_monotone M), ENNReal.ofReal (Real.exp (-β * h.excess))
  let q := (π.map (fun h => decorate ⟨M,h⟩)).toMeasure
  change μ ({s} ×ˢ V) = (Z⁻¹ * w) * q V at hmass
  change μ ({s} ×ˢ (Set.univ : Set D)) = (Z⁻¹ * w) * q Set.univ at huniv
  simp only [measure_univ, mul_one] at huniv
  have htop : Z⁻¹ * w ≠ ⊤ := huniv ▸ measure_ne_top μ _
  have hnonzero : Z⁻¹ * w ≠ 0 :=
    mul_ne_zero (by simp [Z]) (sosCompleteHistoryPartition_ne_zero β M)
  have hc : (Z⁻¹ * w).toReal ≠ 0 :=
    fun hz => ((ENNReal.toReal_eq_zero_iff _).mp hz).elim hnonzero htop
  unfold sosHistoryConditionalEvent
  change (μ.map T).real (E ∩ R) / (μ.map T).real R = q.real V
  rw [map_measureReal_apply T.measurable (hE.inter hR), map_measureReal_apply T.measurable hR,
    h₁, h₂]
  simp only [Measure.real, hmass, huniv, ENNReal.toReal_mul]
  exact mul_div_cancel_left₀ _ (by rwa [← ENNReal.toReal_mul])

private theorem referenceFiber_preimage_shift (u : HexCoord) (s : (HexVertex × HexVertex) → Bool) :
    sosHistoryJointSpatialShift u ⁻¹'
        (sosHistoryRecordEdgeField ⁻¹' {s ∘ translatedEdge u}) =
      sosHistoryRecordEdgeField ⁻¹' {s} := by
  ext x
  change (sosHistoryRecordEdgeField x ∘ translatedEdge u = s ∘ translatedEdge u) ↔
    sosHistoryRecordEdgeField x = s
  exact ⟨fun h => funext fun e => by
    obtain ⟨r,rfl⟩ := (edgeTranslationEquiv u).surjective e
    exact congrFun h r, fun h => congrArg (fun f => f ∘ translatedEdge u) h⟩

/-- The conditional mean of a translated finite event is the same
event probability in the translated reference fiber. This matches
the conditional means that enter the source's mixing proof. -/
theorem sosHistoryChartRecordLaw_conditionalEvent_shift
    {n a b : ℕ+} {β r : ℝ} {o : DiagonalPoint}
    (hβ : 0 < β) (B : SosEnlargedCoefficientScales n a b β) (u : HexCoord)
    (C : SosPhysicalHistoryChartSystem n a b β r o)
    (D : SosPhysicalHistoryChartSystem n a b β r (o + realHex (-u)))
    (E : Set SosHistoryJointRecord) (hE : MeasurableSet E)
    (s : (HexVertex × HexVertex) → Bool) :
    sosHistoryConditionalEvent (sosHistoryChartRecordLaw hβ B C)
        (sosHistoryJointSpatialShift u ⁻¹' E) s =
      sosHistoryConditionalEvent (sosHistoryChartRecordLaw hβ B D) E
        (s ∘ translatedEdge u) := by
  let P : Measure SosHistoryJointRecord := sosHistoryChartRecordLaw hβ B C
  let Q : Measure SosHistoryJointRecord := sosHistoryChartRecordLaw hβ B D
  let τ := sosHistoryJointSpatialShift u
  let R := sosHistoryRecordEdgeField ⁻¹' {s}
  let T := sosHistoryRecordEdgeField ⁻¹' {s ∘ translatedEdge u}
  have hT : MeasurableSet T := sosHistoryRecordEdgeField_measurable (measurableSet_singleton _)
  have hτ := (sosHistoryJointSpatialShift_continuous u).measurable
  have hP : P.map τ = Q := sosHistoryChartRecordLaw_map_shift hβ B u C D
  have hR : τ ⁻¹' T = R := referenceFiber_preimage_shift u s
  change P.real (τ ⁻¹' E ∩ R) / P.real R = Q.real (E ∩ T) / Q.real T
  rw [← hP, map_measureReal_apply hτ (hE.inter hT), map_measureReal_apply hτ hT,
    Set.preimage_inter, hR]

/-- The tiling coordinates of the actual common SOS limit have the
bounded-cylinder mixing of the source diagonal reference law. -/
theorem sosHistoryJoint_referenceBaseMixing_of_source
    {β θ₁ θ₂ : ℝ} {hβ : 0 < β}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (L : StationaryErgodicLozengeLaw) (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    (hmix : HmsosMixingLozengeLaw L)
    {o : DiagonalPoint} {Q : ProbabilityMeasure SosHistoryJointRecord}
    (hQ : SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q) :
    JointLimitBaseMixing (G := Multiplicative HexCoord)
      ((Q : Measure SosHistoryJointRecord).map sosHistoryRecordEdgeField) := by
  obtain ⟨n,a,b,hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  have hweak := sosHistoryCode_tendsto_of_cylinderTV (hQ.localTV n a b hw)
  have hm := sosHistoryJointLimit_referenceMarginal hβ L hL o n a b hw Q hweak
  have href : ((Q : Measure SosHistoryJointRecord).map sosHistoryRecordEdgeField) =
      (((hmsosLozengeProbabilityLaw L).map
        (hmsosDiagonalMatchingObservation : _ → PhysicalPalmDiagonalData PUnit.{1})).map
          Prod.fst : Measure _) := by
    rw [← hm]
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_fst sosHistoryJointReference_continuous.measurable]
    rfl
  rw [href]
  exact hmsosJointReferenceBaseMixing L hmix

end
end TiltedIsing.Impl.Transfer
end
