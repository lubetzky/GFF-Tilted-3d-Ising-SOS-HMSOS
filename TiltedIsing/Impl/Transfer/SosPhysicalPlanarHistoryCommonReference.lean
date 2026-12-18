-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryReferenceSupport
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryDecode
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryLimitAssembly
public import TiltedIsing.Impl.Transfer.SosPhysicalCompleteHistoryReference
import TiltedIsing.Impl.Transfer.ProperLiftUnconditional
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationTransport
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitErgodicity

/-! # Complete finite SOS histories on the one proper limiting lift -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

private def referenceField (x : SosHistoryJointRecord) : HmsosRawReference :=
  fun e => x (Sum.inl e)

private theorem referenceField_measurable : Measurable referenceField :=
  Measurable.of_eval (fun e => measurable_pi_apply (Sum.inl e))

private theorem hmsosMarginal_referenceField
    (Q : ProbabilityMeasure SosHistoryJointRecord) (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map sosHistoryJointReference =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    (Q : Measure SosHistoryJointRecord).map referenceField =
      L.measure.map hmsosRawMatchingObservation := by
  have he := congrArg (fun ν : ProbabilityMeasure (PhysicalPalmDiagonalData PUnit.{1}) =>
    (ν : Measure (PhysicalPalmDiagonalData PUnit.{1})).map Prod.fst) hmarg
  simp only [ProbabilityMeasure.toMeasure_map] at he
  rw [Measure.map_map measurable_fst sosHistoryJointReference_continuous.measurable,
    Measure.map_map measurable_fst hmsosDiagonalMatchingObservation_continuous.measurable] at he
  exact he

/-- Every decoded complete component lives on the same proper reference
obtained from the limiting matching. The normalized code identifies
its whole history uniquely on that reference. -/
theorem sosHistoryJointLimit_nativeReference_of_marginal {β : ℝ}
    (hR : 2 ≤ historyRadius β) (Q : ProbabilityMeasure SosHistoryJointRecord)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map sosHistoryJointReference =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
    (hcoh : ∀ᵐ x ∂(Q : Measure SosHistoryJointRecord), x.HasCoherentLists β)
    (hcompat : ∀ᵐ x ∂(Q : Measure SosHistoryJointRecord),
      ∀ (A : Finset HexVertex) (e : HexVertex × HexVertex),
        e ∈ (x (Sum.inr A)).tiles → x (Sum.inl e) = true) :
    ∀ᵐ x ∂(Q : Measure SosHistoryJointRecord),
      ∃ (M : Dimers.PlaneHoneycombMatching) (hM : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M)),
        hmsosRawMatchingObservation M = (fun e => x (Sum.inl e)) ∧
        let φ := sosPalmPlanarReference M hM
        (∀ e : HexVertex × HexVertex, x (Sum.inl e) = true ↔ e ∈ φ.tiling) ∧
        ∀ (A : Finset HexVertex) (F : Finset SosPlanarHistoryCode),
          x (Sum.inr A) = SosPlanarHistoryObservation.ofCodes F →
          ∀ d ∈ F, ∃! h : SosPlanarContributingHistory φ β d.pattern,
            (sosPlanarHistoryCode d.pattern h.val).normalize φ = d := by
  have hproper : ∀ᵐ f ∂(Q : Measure SosHistoryJointRecord).map referenceField,
      ∃ M : Dimers.PlaneHoneycombMatching, hmsosRawMatchingObservation M = f ∧
        ∀ i : Fin 3, HasFiberEnds i (matchingSurface M) := by
    rw [hmsosMarginal_referenceField Q L hmarg]
    apply hmsosRawMatchingObservation_isClosedEmbedding.measurableEmbedding.ae_map_iff.mpr
    filter_upwards [positive_density_proper_lift_fibers_height_unconditional L] with M hM
    exact ⟨M, rfl, hM.1⟩
  filter_upwards [ae_of_ae_map referenceField_measurable.aemeasurable hproper, hcoh, hcompat]
    with x hx hc ht
  obtain ⟨M, hM, he⟩ := hx
  let φ := sosPalmPlanarReference M he
  have htile : φ.tiling = surfacePlaquetteImage (matchingSurface M) := by
    change surfacePlaquetteImage (sosLocalitySpinShift (1,1,1) (matchingSurface M)) = _
    exact sosLocalitySpinShift_surfaceImage_diagonal 1 (matchingSurface M)
  have hfield (e : HexVertex × HexVertex) : x (Sum.inl e) = true ↔ e ∈ φ.tiling := by
    have hm := congrFun hM e
    change decide (e ∈ surfacePlaquetteImage (matchingSurface M)) = x (Sum.inl e) at hm
    rw [← hm, htile]
    exact decide_eq_true_iff
  refine ⟨M, he, hM, hfield, fun A F hF d hd => ?_⟩
  have hreal := (hc.1 A).2
  rw [hF] at hreal
  apply sosPlanarHistoryCode_realize_of_contained hR F hreal φ d hd
  intro e he
  apply (hfield e).mp
  apply ht A e
  rw [hF]
  exact Finset.mem_biUnion.mpr ⟨d, hd, he⟩

/-- Every decoded complete component lives on the same proper reference
obtained from the limiting matching. The normalized code identifies
its whole history uniquely on that reference. -/
theorem sosHistoryJointLimit_commonReference_of_marginal {β : ℝ}
    (hR : 2 ≤ historyRadius β) (Q : ProbabilityMeasure SosHistoryJointRecord)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map sosHistoryJointReference =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
    (hcoh : ∀ᵐ x ∂(Q : Measure SosHistoryJointRecord), x.HasCoherentLists β)
    (hcompat : ∀ᵐ x ∂(Q : Measure SosHistoryJointRecord),
      ∀ (A : Finset HexVertex) (e : HexVertex × HexVertex),
        e ∈ (x (Sum.inr A)).tiles → x (Sum.inl e) = true) :
    ∀ᵐ x ∂(Q : Measure SosHistoryJointRecord),
      ∃ φ : PlanarFootprintReference,
        (∀ e : HexVertex × HexVertex, x (Sum.inl e) = true ↔ e ∈ φ.tiling) ∧
        ∀ (A : Finset HexVertex) (F : Finset SosPlanarHistoryCode),
          x (Sum.inr A) = SosPlanarHistoryObservation.ofCodes F →
          ∀ d ∈ F, ∃! h : SosPlanarContributingHistory φ β d.pattern,
            (sosPlanarHistoryCode d.pattern h.val).normalize φ = d := by
  filter_upwards [sosHistoryJointLimit_nativeReference_of_marginal hR Q L hmarg hcoh hcompat]
    with x ⟨M, hM, _, htiles, hreal⟩
  exact ⟨sosPalmPlanarReference M hM, htiles, hreal⟩

/-- Distinct complete marks in a realized window have disjoint enlarged
triangle supports. -/
theorem SosPlanarHistoryObservation.IsRealizable.disjoint
    {β : ℝ} {F : Finset SosPlanarHistoryCode}
    (h : (SosPlanarHistoryObservation.ofCodes F).IsRealizable β)
    {d e : SosPlanarHistoryCode} (hd : d ∈ F) (he : e ∈ F) (hne : d ≠ e) :
    Disjoint (triangleSupport d.pattern) (triangleSupport e.pattern) := by
  obtain ⟨Ω, φ, hΩ, x, hx⟩ := h
  have hF : F = (Finset.univ : Finset ↥x.1.val).image
      (fun P => (sosPlanarHistoryCode P.val (x.2 P).val).normalize φ) :=
    Option.some.inj hx
  rw [hF] at hd he
  obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp he
  rw [SosPlanarHistoryCode.normalize_pattern, SosPlanarHistoryCode.normalize_pattern]
  apply (Finset.mem_filter.mp x.1.property).2.2 P.property R.property
  intro h
  have hh : P = R := Subtype.ext h
  exact hne (congrArg (fun S : ↥x.1.val => (sosPlanarHistoryCode S.val (x.2 S).val).normalize φ) hh)

/-- Simultaneous restriction excludes overlap of distinct entire
components even when they are first observed in different windows. -/
theorem SosHistoryJointRecord.HasCoherentLists.disjoint
    {β : ℝ} {x : SosHistoryJointRecord} (hx : x.HasCoherentLists β)
    {A W : Finset HexVertex} {F G : Finset SosPlanarHistoryCode}
    (hF : x (Sum.inr A) = SosPlanarHistoryObservation.ofCodes F)
    (hG : x (Sum.inr W) = SosPlanarHistoryObservation.ofCodes G)
    {d e : SosPlanarHistoryCode} (hd : d ∈ F) (he : e ∈ G) (hne : d ≠ e) :
    Disjoint (triangleSupport d.pattern) (triangleSupport e.pattern) := by
  have hr := (hx.1 (A ∪ W)).2
  obtain ⟨Ω, φ, hΩ, y, hy⟩ := hr
  let L := (Finset.univ : Finset ↥y.1.val).image
    (fun P => (sosPlanarHistoryCode P.val (y.2 P).val).normalize φ)
  change x (Sum.inr (A ∪ W)) = SosPlanarHistoryObservation.ofCodes L at hy
  have hA := hx.2 A (A ∪ W) Finset.subset_union_left
  have hW := hx.2 W (A ∪ W) Finset.subset_union_right
  rw [hy, hF] at hA
  rw [hy, hG] at hW
  have h₁ : sosRestrictPlanarHistoryCodes A L = F := Option.some.inj hA
  have h₂ : sosRestrictPlanarHistoryCodes W L = G := Option.some.inj hW
  rw [← h₁] at hd
  rw [← h₂] at he
  have hl := (hx.1 (A ∪ W)).2
  rw [hy] at hl
  exact hl.disjoint (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp he).1 hne

/-- On the horizontal-face-conditioned limit, all complete histories are
simultaneously realized on one proper reference, with agreement under
restriction to every smaller window. -/
theorem sosHistoryJointPalmLimit_nativeReference_of_source
    {β θ₁ θ₂ : ℝ} {hβ : 0 < β} (hR : 2 ≤ historyRadius β)
    {L : StationaryErgodicLozengeLaw} (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    {o : DiagonalPoint} {Q : ProbabilityMeasure SosHistoryJointRecord}
    (hQ : SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q)
    (n a b : ℕ → ℕ+) (hw : HmsosWindingsConverge n a b θ₁ θ₂) :
    ∀ᵐ x ∂(conditionProbabilityMeasure Q sosHistoryRecordPalmEvent : Measure SosHistoryJointRecord),
      x.HasCoherentLists β ∧
      (∀ (A : Finset HexVertex) (e : HexVertex × HexVertex),
        e ∈ (x (Sum.inr A)).tiles → x (Sum.inl e) = true) ∧
      ∃ (M : Dimers.PlaneHoneycombMatching) (hM : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M)),
        hmsosRawMatchingObservation M = (fun e => x (Sum.inl e)) ∧
        let φ := sosPalmPlanarReference M hM
        (∀ e : HexVertex × HexVertex, x (Sum.inl e) = true ↔ e ∈ φ.tiling) ∧
        ∀ (A : Finset HexVertex) (F : Finset SosPlanarHistoryCode),
          x (Sum.inr A) = SosPlanarHistoryObservation.ofCodes F →
          ∀ d ∈ F, ∃! h : SosPlanarContributingHistory φ β d.pattern,
            (sosPlanarHistoryCode d.pattern h.val).normalize φ = d := by
  have hweak := sosHistoryCode_tendsto_of_cylinderTV (hQ.localTV n a b hw)
  have hp := sosHistoryRecordPalmEvent_positive_of_source hβ L hL o n a b hw Q hweak
  have hm := sosHistoryJointLimit_referenceMarginal hβ L hL o n a b hw Q hweak
  have ht := sosHistoryJointLimit_referenceCompatible_of_tendsto hβ o n a b Q hweak
  have hreal := sosHistoryJointLimit_nativeReference_of_marginal hR Q L hm hQ.coherent ht
  have hAE : ae (conditionProbabilityMeasure Q sosHistoryRecordPalmEvent : Measure SosHistoryJointRecord) ≤
      ae (Q : Measure SosHistoryJointRecord) := by
    apply Measure.AbsolutelyContinuous.ae_le
    rw [hmsosConditionMeasure_eq Q sosHistoryRecordPalmEvent hp]
    exact Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict
  exact hAE (hQ.coherent.and (ht.and hreal))

/-- On the horizontal-face-conditioned limit, all complete histories are
simultaneously realized on one proper reference, with agreement under
restriction to every smaller window. -/
theorem sosHistoryJointPalmLimit_commonReference_of_source
    {β θ₁ θ₂ : ℝ} {hβ : 0 < β} (hR : 2 ≤ historyRadius β)
    {L : StationaryErgodicLozengeLaw} (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    {o : DiagonalPoint} {Q : ProbabilityMeasure SosHistoryJointRecord}
    (hQ : SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q)
    (n a b : ℕ → ℕ+) (hw : HmsosWindingsConverge n a b θ₁ θ₂) :
    ∀ᵐ x ∂(conditionProbabilityMeasure Q sosHistoryRecordPalmEvent : Measure SosHistoryJointRecord),
      x.HasCoherentLists β ∧ ∃ φ : PlanarFootprintReference,
        (∀ e : HexVertex × HexVertex, x (Sum.inl e) = true ↔ e ∈ φ.tiling) ∧
        ∀ (A : Finset HexVertex) (F : Finset SosPlanarHistoryCode),
          x (Sum.inr A) = SosPlanarHistoryObservation.ofCodes F →
          ∀ d ∈ F, ∃! h : SosPlanarContributingHistory φ β d.pattern,
            (sosPlanarHistoryCode d.pattern h.val).normalize φ = d := by
  filter_upwards [sosHistoryJointPalmLimit_nativeReference_of_source hR hL hQ n a b hw]
    with x ⟨hcoh, _, M, hM, _, ht, hreal⟩
  exact ⟨hcoh, sosPalmPlanarReference M hM, ht, hreal⟩

end
end TiltedIsing.Impl.Transfer
end
