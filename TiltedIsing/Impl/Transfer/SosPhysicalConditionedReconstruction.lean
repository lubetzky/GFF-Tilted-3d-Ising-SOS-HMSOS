-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalMarkedReadout
public import TiltedIsing.Impl.Transfer.SosPhysicalPalmErgodicity
public import TiltedIsing.Impl.Transfer.SosPhysicalCompleteHistoryProjection
import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitStationarity

/-! # Identification of the decoded conditioned SOS law -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
open TiltedIsing.Impl.Dimers (translatePlaneMatching)
open scoped ENNReal
noncomputable section

/-- The common-root physical triple is exactly the image of the
conditioned common marked-column limit. The equality is of the laws
of the entire triple since every finite physical window agrees. -/
theorem sosPhysicalTripleLocalLimit_eq_decode_of_conditionedReadout
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ → ℕ+) (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
    (R : ProbabilityMeasure SosPhysicalTriple) (hR : SosPhysicalTripleLocalLimit β θ₁ θ₂ R)
    (Q : ProbabilityMeasure SosMarkedColumnData)
    (hQ : ∀ᵐ ω ∂(Q : Measure SosMarkedColumnData), SosMarkedGraphReadout ω)
    (hlocal : Tendsto (fun k => conditionProbabilityMeasure
      (sosPhysicalDiagonalLaw β hβ (n := n k) (Θ₁ := Θ₁ k) (Θ₂ := Θ₂ k)
        sosMarkedColumnObservation) (physicalPalmCylinder SosMarkedColumnReadout)) atTop (𝓝 Q)) :
    R = Q.map sosDecodeMarkedTriple := by
  apply sosPhysicalTripleLaw_eq_of_windows
  intro F
  exact tendsto_nhds_unique (hR hβ n Θ₁ Θ₂ hw F)
    (sosPhysicalWindowsConverge_of_decodedMarkedLaw β hβ n Θ₁ Θ₂ Q hQ hlocal F)

/-- The actual triple law inherits ergodicity from the diagonal Palm
history law once its projected readout is identified and intertwines
the history action. The decoder's covariance follows from the flags
themselves and the exact graph readout (§6.4 [`sec:sos-physical-limit`]). -/
theorem sosPhysicalTripleLocalLimit_ergodic_of_conditionedReadout
    {D : Type*} [MeasurableSpace D]
    (μ : Measure (TiltedIsing.Impl.Dimers.PlaneHoneycombMatching × D))
    [IsProbabilityMeasure μ]
    (A : TiltedIsing.Impl.ErgodicCorrectionFieldAction
      (TiltedIsing.Impl.Dimers.PlaneHoneycombMatching × D) μ)
    (hbase : ∀ z x, (A.shift z x).1 = translatePlaneMatching (-z) x.1)
    (project : SosDecoratedPalmSample D → SosMarkedColumnData) (hp : Measurable project)
    (hgraph : ∀ᵐ x ∂μ.comap ((↑) : SosDecoratedPalmSample D → _),
      SosMarkedGraphReadout (project x))
    (hcov : ∀ v, ∀ᵐ x ∂μ.comap ((↑) : SosDecoratedPalmSample D → _),
      (project (sosDecoratedPalmTranslate A hbase v x)).2 =
        sosMarkedColumnShift v (project x).2)
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ → ℕ+) (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
    (R : ProbabilityMeasure SosPhysicalTriple) (hR : SosPhysicalTripleLocalLimit β θ₁ θ₂ R)
    (Q : ProbabilityMeasure SosMarkedColumnData)
    (hQ : ∀ᵐ ω ∂(Q : Measure SosMarkedColumnData), SosMarkedGraphReadout ω)
    (hlocal : Tendsto (fun k => conditionProbabilityMeasure
      (sosPhysicalDiagonalLaw β hβ (n := n k) (Θ₁ := Θ₁ k) (Θ₂ := Θ₂ k)
        sosMarkedColumnObservation) (physicalPalmCylinder SosMarkedColumnReadout)) atTop (𝓝 Q))
    (c : ℝ≥0∞)
    (hpush : (Q : Measure SosMarkedColumnData) =
      c • (μ.comap ((↑) : SosDecoratedPalmSample D → _)).map project) :
    ∀ E : Set SosPhysicalTriple, MeasurableSet E →
      (∀ v, sosPhysicalTripleShift v ⁻¹' E = E) →
      (R : Measure SosPhysicalTriple) E = 0 ∨ (R : Measure SosPhysicalTriple) Eᶜ = 0 := by
  let decode := sosDecodeMarkedTriple ∘ project
  have hd := sosDecodeMarkedTriple_measurable.comp hp
  have he : (R : Measure SosPhysicalTriple) =
      c • (μ.comap ((↑) : SosDecoratedPalmSample D → _)).map decode := by
    rw [sosPhysicalTripleLocalLimit_eq_decode_of_conditionedReadout hβ n Θ₁ Θ₂ hw R hR Q hQ hlocal,
      ProbabilityMeasure.toMeasure_map, hpush,
      Measure.map_smul _ sosDecodeMarkedTriple_measurable.aemeasurable,
      Measure.map_map sosDecodeMarkedTriple_measurable hp]
  have hdecode (v : HexCoord) :
      ∀ᵐ x ∂μ.comap ((↑) : SosDecoratedPalmSample D → _),
        decode (sosDecoratedPalmTranslate A hbase v x) = sosPhysicalTripleShift v (decode x) := by
    filter_upwards [hgraph, hcov v] with x hx ht
    exact sosDecodeMarkedTriple_shift v _ _ hx ht
  rw [he]
  exact sosPhysicalTriple_ergodic_of_decoratedPalm A hbase decode hd hdecode c

/-- A projection of the actual complete-history conditioned laws
identifies the physical triple on the whole probability space.
Finite atoms are compared on their actual common lifts, and the limiting
whole histories give the bounded changes needed by the column decoder. -/
theorem sosPhysicalTripleLocalLimit_eq_decode_of_completeHistoryProjection
    {D : Type*} [TopologicalSpace D]
    [MeasurableSpace (PhysicalPalmDiagonalData D)]
    [OpensMeasurableSpace (PhysicalPalmDiagonalData D)]
    [Nonempty (PhysicalPalmDiagonalData D)]
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ → ℕ+) (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
    (observe : ∀ k, PhysicalSosDiagonalOrbit (n k) (Θ₁ k) (Θ₂ k) → D)
    (Q : ProbabilityMeasure (PhysicalPalmDiagonalData D))
    (hlocal : Tendsto (fun k => conditionProbabilityMeasure
      (sosPhysicalDiagonalLaw β hβ (observe k)) (physicalPalmCylinder D)) atTop (𝓝 Q))
    (project : PhysicalPalmDiagonalData D → SosMarkedColumnData) (hp : Continuous project)
    (hatom : ∀ᶠ k in atTop, ∀ S : PhysicalSosRoot (n k) (Θ₁ k) (Θ₂ k),
      project (sosPhysicalRootDiagonalObservation (observe k) S) =
        sosPhysicalRootDiagonalObservation sosMarkedColumnObservation S)
    (hplanar : ∀ᵐ ω ∂(Q : Measure (PhysicalPalmDiagonalData D)),
      ∃ (φ : PlanarFootprintReference)
        (lists : Square → Finset (SosCommonLiftComponent φ β)),
        (project ω).2 = sosMarkedReadoutOfCompleteLists φ lists)
    (R : ProbabilityMeasure SosPhysicalTriple) (hR : SosPhysicalTripleLocalLimit β θ₁ θ₂ R) :
    R = Q.map (sosDecodeMarkedTriple ∘ project) := by
  have hconv := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlocal hp
  have hproj := hconv.congr' (by
    filter_upwards [hatom] with k hk
    exact sosConditionedHistoryProjection_eq β hβ (observe k) project hp.measurable hk)
  have hbounded : ∀ᵐ ω ∂(Q.map project : Measure SosMarkedColumnData),
      SosMarkedColumnChangesBounded ω.2 := by
    rw [ProbabilityMeasure.toMeasure_map, ae_map_iff hp.measurable.aemeasurable]
    · filter_upwards [hplanar] with ω ⟨φ, lists, hω⟩
      rw [hω]
      exact sosMarkedReadoutOfCompleteLists_changesBounded φ lists
    · exact measurableSet_sosMarkedColumnChangesBounded
  have hgraph := sosMarkedGraphReadout_ae_of_conditioned_convergence
    β hβ n Θ₁ Θ₂ (Q.map project) hproj hbounded
  rw [sosPhysicalTripleLocalLimit_eq_decode_of_conditionedReadout hβ n Θ₁ Θ₂ hw R hR
    (Q.map project) hgraph hproj]
  apply Subtype.ext
  change ((Q.map project).map sosDecodeMarkedTriple : Measure SosPhysicalTriple) =
    (Q.map (sosDecodeMarkedTriple ∘ project) : Measure SosPhysicalTriple)
  simp only [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map sosDecodeMarkedTriple_measurable hp.measurable

end
end TiltedIsing.Impl.Transfer
end
