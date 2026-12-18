-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalRgApplicationClauses
public import TiltedIsing.Frozen.Defs.ConvergesLocally
public import TiltedIsing.Frozen.Defs.IsAdmissibleWinding
public import TiltedIsing.Frozen.Defs.HasGFFScalingLimit
public import TiltedIsing.Frozen.Defs.SosLaw
import all TiltedIsing.Impl.Transfer.SosPhysicalGffTransferCriterion
import TiltedIsing.Impl.Transfer.SosTheoremConditional
import TiltedIsing.Impl.Transfer.SosPhysicalPalmReferenceLimit
import TiltedIsing.Impl.Transfer.HmsosPhysicalHeightTransferFidiTheorem
import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitStationarity
import all TiltedIsing.Impl.Transfer.SosPhysicalGffTransferAssembly
import TiltedIsing.Impl.Transfer.SosPhysicalSobolevSelfRoot
import TiltedIsing.Impl.Transfer.SosPhysicalConditionedReconstruction
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmSlopes
import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryPalmErgodic
import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryJoint
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance
import TiltedIsing.Impl.Transfer.CoordinateMatrix
import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryChartCenter
import TiltedIsing.Impl.Sos.SosMixedEnvelopesLocalityProof

/-! # SOS from the physical coefficient RG conclusion -/

public section

namespace TiltedIsing.Impl.Transfer.PhysicalRg

open Lozenge Sos Interface Ising MeasureTheory Filter Topology
open scoped Classical ENNReal InterfaceDiscreteMeasurable
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Height" => (ℤ × ℤ → ℤ)

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open scoped Classical
open Filter MeasureTheory Topology
open scoped ENNReal
open TiltedIsing.Impl.Dimers (translatePlaneMatching)
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.RG TiltedIsing.Impl.Dimers

private theorem sosCommonLiftGff_of_diagonalHeight
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (L : StationaryErgodicLozengeLaw) (hmix : HmsosMixingLozengeLaw L)
    (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L) (hsecond : HmsosDiagonalHeightSecondMoment L)
    (μ : ProbabilityMeasure SosPhysicalTriple) (hμ : SosPhysicalTripleLocalLimit β θ₁ θ₂ μ)
    (herg : ∀ E : Set SosPhysicalTriple, MeasurableSet E →
      (∀ v, sosPhysicalTripleShift v ⁻¹' E = E) →
      (μ : Measure SosPhysicalTriple) E = 0 ∨ (μ : Measure SosPhysicalTriple) Eᶜ = 0)
    (hm : Integrable (fun p => (sosK3DisplacementMagnitude p 0 : ℝ) ^ (2 : ℝ))
      (μ : Measure SosPhysicalTriple))
    (σ : ℝ) (Ld : Plane ≃ₗ[ℝ] Plane)
    (hgff : HasGFFScalingLimit (hmsosDiagonalHeightLaw L) σ Ld) :
    TiltedIsing.HasGFFScalingLimit (μ.map (fun p => p 0))
      (σ / lozengeOrientationDensity L 2)
      ((hmsosPhysicalCoordinateEquiv L).symm.trans Ld) := by
  obtain ⟨n, a, b, hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  have hstat := sosPhysicalTripleLocalLimit_stationary β θ₁ θ₂ hβ n a b hw μ hμ
  have hPalm := sosPhysicalTripleLocalLimit_referenceLaw hβ hθ₁ hθ₂ μ hμ L hL
  let Q := μ.map sosPhysicalReferenceFinal
  let μφ : ProbabilityMeasure (HexCoord → ℤ) := μ.map (fun p => p 2)
  have hμφ : (μφ : Measure (HexCoord → ℤ)) =
      (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight := hPalm
  have hSlopes := fun i : Fin 2 => hmsosPalmReference_mean_slopes L i
  rw [← hμφ] at hSlopes
  have hQfst : (Q : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map Prod.fst =
      (μφ : Measure (HexCoord → ℤ)) := by
    change ((μ : Measure _).map sosPhysicalReferenceFinal).map Prod.fst = _
    rw [Measure.map_map measurable_fst sosPhysicalReferenceFinal_measurable]
    rfl
  have hQsnd : Q.map Prod.snd = μ.map (fun p => p 0) := by
    apply Subtype.ext
    change ((μ : Measure _).map sosPhysicalReferenceFinal).map Prod.snd = _
    rw [Measure.map_map measurable_snd sosPhysicalReferenceFinal_measurable]
    rfl
  have hm' : Integrable (fun p => (sosPhysicalDisplacementMagnitude p 0 : ℝ) ^ (2 : ℕ))
      (μ : Measure SosPhysicalTriple) := by
    change Integrable (fun p => (sosK3DisplacementMagnitude p 0 : ℝ) ^ (2 : ℕ)) _
    simpa only [Real.rpow_two] using hm
  have hGff := (hmsosPhysicalHeightTransferFidi L hmix hsecond (hmsosDiagonalHeightLaw L) μφ rfl hμφ hSlopes
    _ Ld (hmsosPhysicalCoordinateEquiv L) (hmsosPhysicalCoordinateEquiv_formula L) hgff).2 Q hQfst
    (sosPhysicalReferenceFinal_stationaryErgodicDisplacement μ hstat herg)
    (sosPhysicalReferenceFinal_square_integrable μ hm')
  simpa only [hQsnd] using hGff
private theorem sosSelfRootGff_of_diagonalHeight
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (L : StationaryErgodicLozengeLaw) (hmix : HmsosMixingLozengeLaw L)
    (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    (μ : ProbabilityMeasure SosPhysicalTriple) (hμ : SosPhysicalTripleLocalLimit β θ₁ θ₂ μ)
    (herg : ∀ E : Set SosPhysicalTriple, MeasurableSet E →
      (∀ v, sosPhysicalTripleShift v ⁻¹' E = E) →
      (μ : Measure SosPhysicalTriple) E = 0 ∨ (μ : Measure SosPhysicalTriple) Eᶜ = 0)
    (hm : Integrable (fun p => (sosK3DisplacementMagnitude p 0 : ℝ) ^ (2 : ℝ))
      (μ : Measure SosPhysicalTriple))
    (hsecond : HmsosDiagonalHeightSecondMoment L)
    (σ : ℝ) (Ld : Plane ≃ₗ[ℝ] Plane)
    (hgff : HasGFFScalingLimit (hmsosDiagonalHeightLaw L) σ Ld) :
    (∀ z : HexCoord, Integrable (fun h : HexCoord → ℤ => (h z : ℝ))
        (μ.map sosPhysicalSelfRoot : Measure (HexCoord → ℤ))) ∧
      TiltedIsing.HasGFFScalingLimit (μ.map sosPhysicalSelfRoot)
        (σ / lozengeOrientationDensity L 2)
        ((hmsosPhysicalCoordinateEquiv L).symm.trans Ld) := by
  have hroot := sosPhysicalSelfRoot_integrable_of_localLimit hβ hθ₁ hθ₂ L hL μ hμ hm
  have hcommon := sosCommonLiftGff_of_diagonalHeight hβ hθ₁ hθ₂ L hmix hL
    hsecond μ hμ herg hm σ Ld hgff
  refine ⟨hroot, sosPhysicalSelfRoot_fidiGff_of_commonRoot μ ?_ _ _ hcommon⟩
  let d (p : SosPhysicalTriple) : ℝ := (p 0 0 - p 2 0 : ℤ)
  have hdmeas : Measurable d := by unfold d; fun_prop
  have hm' : Integrable (fun p => (sosPhysicalDisplacementMagnitude p 0 : ℝ) ^ (2 : ℕ))
      (μ : Measure SosPhysicalTriple) := by
    change Integrable (fun p => (sosK3DisplacementMagnitude p 0 : ℝ) ^ (2 : ℕ)) _
    simpa only [Real.rpow_two] using hm
  have hsq := sosPhysicalReferenceFinal_square_integrable μ hm'
  have hf : Measurable (fun p : (HexCoord → ℤ) × (HexCoord → ℤ) =>
      (hmsosTransferDisplacement p 0 : ℝ) ^ (2 : ℕ)) := by
    unfold hmsosTransferDisplacement
    fun_prop
  have hd2 : Integrable (fun p => d p ^ (2 : ℕ)) (μ : Measure _) :=
    (integrable_map_measure hf.aestronglyMeasurable
      sosPhysicalReferenceFinal_measurable.aemeasurable).mp hsq
  have hd : Integrable d (μ : Measure _) := by
    refine (hd2.add (integrable_const 1)).mono' hdmeas.aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs]
    change |d p| ≤ d p ^ 2 + 1
    nlinarith [sq_nonneg (|d p| - 1), sq_abs (d p)]
  have h0 : Integrable (fun p : SosPhysicalTriple => (p 0 0 : ℝ)) (μ : Measure _) := by
    apply hd.congr
    filter_upwards [sosPhysicalTripleLocalLimit_referenceOrigin_ae hβ hθ₁ hθ₂ L hL μ hμ] with p hp
    simp [d, hp]
  intro z
  have hmz : Measurable (fun h : HexCoord → ℤ => (h z : ℝ)) := by fun_prop
  have hz := (integrable_map_measure hmz.aestronglyMeasurable
    sosPhysicalSelfRoot_measurable.aemeasurable).mp (hroot z)
  apply (integrable_map_measure hmz.aestronglyMeasurable
    (measurable_pi_apply 0).aemeasurable).2
  refine (hz.add h0).congr (Filter.Eventually.of_forall fun p => ?_)
  simp [Function.comp_def, sosPhysicalSelfRoot]
private theorem sosPhysicalHeightGff_of_history_and_diagonalHeight
    (htail : SosInteractingWitnessTailStatement)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hMoment : ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ μ : ProbabilityMeasure SosPhysicalTriple, SosPhysicalTripleLocalLimit β θ₁ θ₂ μ →
        Integrable (fun a => (sosK3DisplacementMagnitude a 0 : ℝ) ^ (2 : ℝ))
          (μ : Measure SosPhysicalTriple)) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β ≥ β₀,
      ∀ (L : StationaryErgodicLozengeLaw), HmsosMixingLozengeLaw L →
        SosDiagonalReferenceLimit β θ₁ θ₂ L →
      ∀ (σ : ℝ) (Ld : Plane ≃ₗ[ℝ] Plane),
        HmsosDiagonalHeightSecondMoment L →
        HasGFFScalingLimit (hmsosDiagonalHeightLaw L) σ Ld →
        ∀ μ : ProbabilityMeasure SosPhysicalTriple, SosPhysicalTripleLocalLimit β θ₁ θ₂ μ →
          (∀ z : HexCoord, Integrable (fun h : HexCoord → ℤ => (h z : ℝ))
            (μ.map sosPhysicalSelfRoot : Measure (HexCoord → ℤ))) ∧
          TiltedIsing.HasGFFScalingLimit (μ.map sosPhysicalSelfRoot)
            (σ / lozengeOrientationDensity L 2)
            ((hmsosPhysicalCoordinateEquiv L).symm.trans Ld) := by
  obtain ⟨β₁,hβ₁,hdiag⟩ := sosHistoryJointDiagonal_allChartCenters_of_interactingWitnessTail htail hθ₁ hθ₂
  obtain ⟨β₂, hmoment⟩ := hMoment
  obtain ⟨β₃,hscale⟩ := eventually_atTop.mp
    (sosConditionalLocality_of_mixedEnvelopes sosMixedEnvelopes_statement_node htail).scalesAvailable
  refine ⟨max β₁ (max β₂ β₃), hβ₁.trans_le (le_max_left _ _), ?_⟩
  intro β hβ₀ L hmix hL σ Ld hmom hgff μ hμ
  have hβ₁' := (le_max_left β₁ (max β₂ β₃)).trans hβ₀
  have hβ := hβ₁.trans_le hβ₁'
  have hm := hmoment β ((le_max_left β₂ β₃).trans ((le_max_right _ _).trans hβ₀)) μ hμ
  have hsc := hscale β ((le_max_right β₂ β₃).trans ((le_max_right _ _).trans hβ₀))
  obtain ⟨N,hN⟩ := hsc
  obtain ⟨n,a,b,hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨j,hj⟩ := (hw.1.eventually_ge_atTop N).exists
  have hR := (hN (n j) (a j) (b j) hj).some.radiusLower
  obtain ⟨Q,⟨hQall,hs,hQmix⟩,_⟩ := hdiag β hβ₁' hβ L hL hmix
  have hQ := hQall 0
  have hl := sosHistoryPalmTripleLaw_localLimit hR hθ₁ hθ₂ hL hQ ⟨N,hN⟩
  have he := sosPhysicalTripleLocalLimit_unique β θ₁ θ₂ hβ hθ₁ hθ₂ μ (sosHistoryPalmTripleLaw Q) hμ hl
  have hE := sosHistoryPalmTripleLaw_ergodic_of_mixing hR hL hQ hs hQmix n a b hw
  exact sosSelfRootGff_of_diagonalHeight hβ hθ₁ hθ₂ L hmix hL
    μ hμ (he.symm ▸ hE) hm hmom σ Ld hgff

/-- The frozen SOS conclusion (Theorem 1 [`thm:gff-limits`]) from the SOS clause of Theorem 5.1.
The six-class witness tail controls the physical displacement moment. -/
theorem sos_gff_limits_of_diagonal_and_witnessTail (h : Diagonal SosDiagonalReferenceLimit ∧ SosInteractingWitnessTailStatement)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
        ConvergesLocally (fun n ↦ sosLaw β n (Θ n).1 (Θ n).2) μ ∧
        (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ))
          (μ : Measure (ℤ × ℤ → ℤ))) ∧
        ∃ s : ℝ, 0 < s ∧
          ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
            HasGFFScalingLimit μ s L := by
  obtain ⟨βRg, hRgβ⟩ := eventually_atTop.mp (h.1 θ₁ θ₂ hθ₁ hθ₂)
  have htail := h.2
  obtain ⟨βJoint, _, hJointβ⟩ :=
    sosPhysicalTripleLimitAndSecondMoment_of_interactingWitnessTail htail hθ₁ hθ₂
  have hMoment : ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ μ : ProbabilityMeasure SosPhysicalTriple, SosPhysicalTripleLocalLimit β θ₁ θ₂ μ →
        Integrable (fun a => (sosK3DisplacementMagnitude a 0 : ℝ) ^ (2 : ℝ))
          (μ : Measure SosPhysicalTriple) := by
    refine ⟨max βRg βJoint, fun β hβ μ hμ => ?_⟩
    obtain ⟨L, hDiagonal, hMix, _⟩ :=
      hRgβ β ((le_max_left _ _).trans hβ)
    obtain ⟨_, _, hSecond⟩ :=
      hJointβ β ((le_max_right _ _).trans hβ) L hDiagonal hMix
    exact hSecond μ hμ
  obtain ⟨βGff, _, hGff⟩ :=
    sosPhysicalHeightGff_of_history_and_diagonalHeight htail hθ₁ hθ₂ hMoment
  refine ⟨max βRg (max βJoint βGff), ?_⟩
  intro β hβ hβ₀
  have htailβ := (le_max_right βRg (max βJoint βGff)).trans hβ₀
  obtain ⟨L, hDiagonal, hMix, hD2, σ, hσ, Ld, hg⟩ := hRgβ β ((le_max_left _ _).trans hβ₀)
  obtain ⟨μ, hLocal, _⟩ := hJointβ β ((le_max_left _ _).trans htailβ) L hDiagonal hMix
  obtain ⟨hIntegrable, hPhysicalGff⟩ :=
    hGff β ((le_max_right _ _).trans htailβ) L hMix hDiagonal σ Ld hD2 hg μ hLocal
  have hsigma := div_pos hσ (L.density_positive 2)
  exact ⟨μ.map sosPhysicalSelfRoot, sosPhysicalRootedLocalLimit_convergesLocally β θ₁ θ₂ hβ Θ hΘ μ hLocal,
    hIntegrable, _, hsigma, _, hPhysicalGff⟩

end TiltedIsing.Impl.Transfer.PhysicalRg

end
