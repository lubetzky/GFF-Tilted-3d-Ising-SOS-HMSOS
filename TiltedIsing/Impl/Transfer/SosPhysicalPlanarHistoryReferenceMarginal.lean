-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryLimitSupport
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitErgodicity

/-! # The reference marginal of the common SOS history limit -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

/-- The raw tiling projection, with a trivial mark, of a full SOS code. -/
def sosHistoryJointReference (x : SosHistoryJointRecord) : PhysicalPalmDiagonalData PUnit.{1} :=
  (fun e => x (Sum.inl e), PUnit.unit)

theorem sosHistoryJointReference_continuous : Continuous sosHistoryJointReference :=
  (continuous_pi fun _ => continuous_apply _).prodMk continuous_const

/-- The actual finite joint Gibbs law has the precise SOS image law as
its tiling marginal. -/
theorem sosHistoryVolumeJointLaw_map_reference {n a b : ℕ+} (β : ℝ)
    (hβ : 0 < β) (o : DiagonalPoint) :
    (sosHistoryVolumeJointLaw (n := n) (a := a) (b := b) β hβ o).map sosHistoryJointReference =
      sosPhysicalDiagonalLaw (n := n) (Θ₁ := a) (Θ₂ := b) β hβ (fun _ => PUnit.unit) := by
  apply Subtype.ext
  let observe (q : PhysicalSosDiagonalOrbit n a b) :=
    sosPhysicalHistoryVolumeObservation β o ((sosPhysicalDiagonalHistoryEquiv n a b).symm q)
  change ((sosPhysicalDiagonalMeasure β observe).map sosHistoryJointRecordEquiv).map
    sosHistoryJointReference = sosPhysicalDiagonalMeasure β (fun _ => PUnit.unit)
  rw [Measure.map_map sosHistoryJointReference_continuous.measurable sosHistoryJointRecordEquiv.measurable]
  have h := sosPhysicalDiagonalMeasure_map_decoration β observe (fun _ => PUnit.unit)
    (measurable_const : Measurable (fun _ : Finset HexVertex → SosPlanarHistoryObservation =>
      (PUnit.unit : PUnit.{1})))
  exact h

/-- The limiting joint law's tiling marginal is the reference law of
the SOS image limit. -/
theorem sosHistoryJointLimit_referenceMarginal {β θ₁ θ₂ : ℝ} (hβ : 0 < β)
    (L : StationaryErgodicLozengeLaw) (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    (o : DiagonalPoint) (n a b : ℕ → ℕ+) (hw : HmsosWindingsConverge n a b θ₁ θ₂)
    (Q : ProbabilityMeasure SosHistoryJointRecord)
    (hQ : Tendsto (fun k => sosHistoryVolumeJointLaw (n := n k) (a := a k) (b := b k) β hβ o)
      atTop (𝓝 Q)) :
    Q.map sosHistoryJointReference = (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation := by
  have ht := (ProbabilityMeasure.continuous_map sosHistoryJointReference_continuous).continuousAt.tendsto.comp hQ
  have he (k : ℕ) :
      ((fun p : ProbabilityMeasure SosHistoryJointRecord => p.map sosHistoryJointReference) ∘
        (fun j => sosHistoryVolumeJointLaw (n := n j) (a := a j) (b := b j) β hβ o)) k =
      sosPhysicalDiagonalLaw (n := n k) (Θ₁ := a k) (Θ₂ := b k) β hβ (fun _ => PUnit.unit) :=
    sosHistoryVolumeJointLaw_map_reference β hβ o
  exact tendsto_nhds_unique (ht.congr he) (hL hβ n a b hw)

/-- After horizontal-face conditioning the same history limit has
exactly the physical SOS Palm reference marginal. -/
theorem sosHistoryJointLimit_conditionedReferenceMarginal
    (L : StationaryErgodicLozengeLaw) (Q : ProbabilityMeasure SosHistoryJointRecord)
    (hQ : Q.map sosHistoryJointReference =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
    (hpos : 0 < Q sosHistoryRecordPalmEvent) :
    (conditionProbabilityMeasure Q sosHistoryRecordPalmEvent).map sosHistoryJointReference =
      (sosPhysicalPalmMatchingLimit L).map hmsosDiagonalMatchingObservation := by
  let μ := hmsosLozengeProbabilityLaw L
  let f := hmsosDiagonalMatchingObservation
  let E := sosHistoryRecordPalmEvent
  let F := physicalPalmCylinder PUnit.{1}
  have hp : sosHistoryJointReference ⁻¹' F = E := rfl
  have hf : Measurable f := hmsosDiagonalMatchingObservation_continuous.measurable
  have hx : f ⁻¹' F = sosHorizontalMatchingEvent := by
    ext M
    change (hmsosDiagonalMatchingObservation M).1 (blackVertex 0,whiteVertex 0) = true ↔
      M.val (blackVertex 0) = 2
    simpa [lozengeNeighbor, honeycombNeighborCoord, blackVertex] using
      hmsosDiagonalMatchingObservation_orientation M 2
  let g := sosHistoryJointReference
  have hg : Measurable g := sosHistoryJointReference_continuous.measurable
  have hF : MeasurableSet F := (physicalPalmCylinder_isClopen (Decoration := PUnit.{1})).2.measurableSet
  have he : (Q : Measure _) E = (μ : Measure _) sosHorizontalMatchingEvent := by
    rw [← hp, ← Measure.map_apply hg hF, ← ProbabilityMeasure.toMeasure_map, hQ,
      ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hF, hx]
  apply Subtype.ext
  change (conditionProbabilityMeasure Q E : Measure SosHistoryJointRecord).map g =
    (((μ : Measure _) sosHorizontalMatchingEvent)⁻¹ •
      (μ : Measure _).restrict sosHorizontalMatchingEvent).map f
  rw [hmsosConditionMeasure_eq Q E hpos, he, Measure.map_smul _ hg.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, ← hp, ← hx, ← Measure.restrict_map hg hF,
    ← Measure.restrict_map hf hF]
  exact congrArg (fun ν : ProbabilityMeasure (PhysicalPalmDiagonalData PUnit.{1}) =>
    (((μ : Measure _) (f ⁻¹' F))⁻¹) • (ν : Measure _).restrict F) hQ

end
end TiltedIsing.Impl.Transfer
end
