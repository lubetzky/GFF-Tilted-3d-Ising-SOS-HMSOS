-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryReadoutConvergence
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistorySortingLists
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryMixingLimit
import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitStationarity
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitLawSupport
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance
import TiltedIsing.Impl.Sos.SosMixedEnvelopesLocalityProof

/-! # The physical SOS triple reconstructed from the actual Palm limit -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
noncomputable section

/-- Decode the entire physical triple from the common-lift marks of
one normalized joint record. -/
def sosDecodeHistoryPalm : SosHistoryJointRecord → SosPhysicalTriple :=
  sosDecodeMarkedTriple ∘ sosHistoryPalmMarkedProject

theorem sosDecodeHistoryPalm_measurable : Measurable sosDecodeHistoryPalm :=
  sosDecodeMarkedTriple_measurable.comp sosHistoryPalmMarkedProject_measurable

/-- The physical image of the actual horizontal-face-conditioned
SOS joint history law, rooted at the common reference. -/
def sosHistoryPalmTripleLaw (Q : ProbabilityMeasure SosHistoryJointRecord) :
    ProbabilityMeasure SosPhysicalTriple :=
  (conditionProbabilityMeasure Q sosHistoryRecordPalmEvent).map sosDecodeHistoryPalm

/-- The common projection is the same physical triple limit along
every admissible winding sequence, §6.4 [`sec:sos-physical-limit`]. -/
theorem sosHistoryPalmTripleLaw_localLimit
    {β θ₁ θ₂ : ℝ} {hβ : 0 < β} (hR : 2 ≤ historyRadius β)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    {L : StationaryErgodicLozengeLaw} (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    {o : DiagonalPoint} {Q : ProbabilityMeasure SosHistoryJointRecord}
    (hQ : SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q)
    (hsc : ∃ N : ℕ, ∀ n a b : ℕ+, N ≤ (n : ℕ) →
      Nonempty (SosEnlargedCoefficientScales n a b β)) :
    SosPhysicalTripleLocalLimit β θ₁ θ₂ (sosHistoryPalmTripleLaw Q) := by
  obtain ⟨N,hN⟩ := hsc
  intro hpos n a b hw F
  have hscale : ∀ᶠ j in atTop, Nonempty (SosEnlargedCoefficientScales (n j) (a j) (b j) β) :=
    (hw.1.eventually_ge_atTop N).mono (fun j hj => hN _ _ _ hj)
  let P := conditionProbabilityMeasure Q sosHistoryRecordPalmEvent
  let σ := P.map sosHistoryPalmMarkedProject
  have hlim := sosHistoryPalmMarkedLaw_tendsto_of_source hR hθ₁ hθ₂ hL hQ n a b hw hscale
  have hb : ∀ᵐ x ∂(σ : Measure SosMarkedColumnData), SosMarkedColumnChangesBounded x.2 := by
    change ∀ᵐ x ∂(P.map sosHistoryPalmMarkedProject : Measure SosMarkedColumnData), _
    rw [ProbabilityMeasure.toMeasure_map, ae_map_iff sosHistoryPalmMarkedProject_measurable.aemeasurable
      measurableSet_sosMarkedColumnChangesBounded]
    filter_upwards [sosHistoryPalmMarkedProject_completeLists_ae hR hL hQ n a b hw]
      with x ⟨M, hm, _, lists, hlist, _⟩
    rw [hlist]
    exact sosMarkedReadoutOfCompleteLists_changesBounded (sosPalmPlanarReference M hm) lists
  have hg := sosMarkedGraphReadout_ae_of_conditioned_convergence β hβ n a b σ hlim hb
  have he : σ.map sosDecodeMarkedTriple = sosHistoryPalmTripleLaw Q := by
    apply Subtype.ext
    change ((P.map sosHistoryPalmMarkedProject).map sosDecodeMarkedTriple : Measure SosPhysicalTriple) =
      (P.map sosDecodeHistoryPalm : Measure SosPhysicalTriple)
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map sosDecodeMarkedTriple_measurable sosHistoryPalmMarkedProject_measurable
  rw [← he]
  exact sosPhysicalWindowsConverge_of_decodedMarkedLaw β hβ n a b σ hg hlim F

/-- The actual conditioned law supplies both signed sorting-line
certificates on the same event. The finite marks identify the complete
witnesses, including the carried inner dot, §6.4 [`sec:sos-physical-limit`]. -/
theorem sosHistoryPalmTriple_signedSorting_ae
    {β θ₁ θ₂ : ℝ} {hβ : 0 < β} (hR : 2 ≤ historyRadius β)
    {L : StationaryErgodicLozengeLaw} (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    {o : DiagonalPoint} {Q : ProbabilityMeasure SosHistoryJointRecord}
    (hQ : SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q)
    (n a b : ℕ → ℕ+) (hw : HmsosWindingsConverge n a b θ₁ θ₂) :
    ∀ᵐ x ∂(conditionProbabilityMeasure Q sosHistoryRecordPalmEvent : Measure SosHistoryJointRecord),
      SosPhysicalSignedSortingCertificates (sosDecodeHistoryPalm x) := by
  filter_upwards [sosHistoryPalmMarkedProject_completeLists_ae hR hL hQ n a b hw] with x hx
  obtain ⟨M, hM, _, lists, hmark, hdis, hcover, _⟩ := hx
  let φ := sosPalmPlanarReference M hM
  obtain ⟨p,hp⟩ := sosMarkedReadoutOfCompleteLists_isGraph φ lists
  have he := sosDecodeMarkedTriple_eq (sosHistoryPalmMarkedProject x) p (hmark.trans hp)
  change SosPhysicalSignedSortingCertificates (sosDecodeMarkedTriple (sosHistoryPalmMarkedProject x))
  rw [he]
  exact sosPhysicalSignedSortingCertificates_of_completeLists hR lists p hp hdis hcover

private theorem measurableSet_historyTetris :
    MeasurableSet {p : SosPhysicalTriple |
      tetris 0 (occupiedCubeConfiguration (p 1)) = occupiedCubeConfiguration (p 2) ∧
      tetris 1 (occupiedCubeConfiguration (p 0)) = occupiedCubeConfiguration (p 1)} := by
  have h (i : Fin 3) : Measurable (fun p : SosPhysicalTriple => occupiedCubeConfiguration (p i)) :=
    hmsosOccupiedCube_measurable.comp (measurable_pi_apply i)
  exact (measurableSet_eq_fun ((hmsosTetris_measurable 0).comp (h 1)) (h 2)).inter
    (measurableSet_eq_fun ((hmsosTetris_measurable 1).comp (h 0)) (h 1))

/-- The source sorting identities hold under the reconstructed physical
law, with the two stages on one common almost-sure event. -/
theorem sosHistoryPalmTripleLaw_sorting_ae
    {β θ₁ θ₂ : ℝ} {hβ : 0 < β} (hR : 2 ≤ historyRadius β)
    {L : StationaryErgodicLozengeLaw} (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    {o : DiagonalPoint} {Q : ProbabilityMeasure SosHistoryJointRecord}
    (hQ : SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q)
    (n a b : ℕ → ℕ+) (hw : HmsosWindingsConverge n a b θ₁ θ₂) :
    ∀ᵐ p ∂(sosHistoryPalmTripleLaw Q : Measure SosPhysicalTriple),
      physicalSosT1Height (p 1) = p 2 ∧ physicalSosT2Height (p 0) = p 1 := by
  have h :
      ∀ᵐ p ∂(sosHistoryPalmTripleLaw Q : Measure SosPhysicalTriple),
        tetris 0 (occupiedCubeConfiguration (p 1)) = occupiedCubeConfiguration (p 2) ∧
          tetris 1 (occupiedCubeConfiguration (p 0)) = occupiedCubeConfiguration (p 1) := by
    unfold sosHistoryPalmTripleLaw
    rw [ProbabilityMeasure.toMeasure_map, ae_map_iff sosDecodeHistoryPalm_measurable.aemeasurable
      measurableSet_historyTetris]
    filter_upwards [sosHistoryPalmTriple_signedSorting_ae hR hL hQ n a b hw] with x hx
    have h₀ := hx 0
    have h₁ := hx 1
    exact ⟨sosTetris_eq_of_history_signedChanges _ _ _ h₀.1 h₀.2.1 h₀.2.2.1 h₀.2.2.2,
      sosTetris_eq_of_history_signedChanges _ _ _ h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2⟩
  filter_upwards [h] with p hp
  exact sosPhysicalSortingIdentities_of_tetris p hp.1 hp.2

/-- Large-β source form of the proof of Theorem 6.2 [`thm:sos-gff-complete`].
The only open inputs are the interacting witness-tail statement and
the diagonal reference-limit clause of Theorem 5.1 [`thm:coefficient-rg`]. -/
theorem sosSortingIdentities_largeBeta_of_historyLimit
    (htail : SosInteractingWitnessTailStatement)
    (href : ∀ θ₁ θ₂ : ℝ, 0 < θ₁ → 0 < θ₂ →
      ∃ β₀ : ℝ, ∀ β ≥ β₀, ∃ L : StationaryErgodicLozengeLaw, SosDiagonalReferenceLimit β θ₁ θ₂ L) :
    SosSortingIdentitiesLargeBetaStatement := by
  intro θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨β₁,hβ₁,hlim⟩ := sosHistoryJointPalmLimit_of_interactingWitnessTail htail hθ₁ hθ₂
  obtain ⟨β₂,href⟩ := href θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨β₃,hscale⟩ := eventually_atTop.mp
    (sosConditionalLocality_of_mixedEnvelopes sosMixedEnvelopes_statement_node htail).scalesAvailable
  refine ⟨max β₁ (max β₂ β₃), ?_⟩
  intro β hβ μ hμ
  have hβ₁' := (le_max_left β₁ (max β₂ β₃)).trans hβ
  have hp := hβ₁.trans_le hβ₁'
  obtain ⟨L,hL⟩ := href β ((le_max_left β₂ β₃).trans ((le_max_right _ _).trans hβ))
  have hsc := hscale β ((le_max_right β₂ β₃).trans ((le_max_right _ _).trans hβ))
  obtain ⟨n,a,b,hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨N,hN⟩ := hsc
  obtain ⟨j,hj⟩ := (hw.1.eventually_ge_atTop N).exists
  have hR := (hN (n j) (a j) (b j) hj).some.radiusLower
  obtain ⟨Q,hQ,_⟩ := hlim β hβ₁' hp L hL (0 : DiagonalPoint)
  have hl := sosHistoryPalmTripleLaw_localLimit hR hθ₁ hθ₂ hL hQ ⟨N,hN⟩
  have he : μ = sosHistoryPalmTripleLaw Q := by
    apply sosPhysicalTripleLaw_eq_of_windows μ (sosHistoryPalmTripleLaw Q)
    intro F
    exact tendsto_nhds_unique (hμ hp n a b hw F) (hl hp n a b hw F)
  rw [he]
  exact sosHistoryPalmTripleLaw_sorting_ae hR hL hQ n a b hw

end
end TiltedIsing.Impl.Transfer
end
