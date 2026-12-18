-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalGffTransferCriterion
public import TiltedIsing.Impl.Transfer.SosPhysicalSobolevSelfRoot
public import TiltedIsing.Impl.Transfer.SosPhysicalConditionedReconstruction
import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferMomentInput
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmSlopes
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmReferenceLaw

/-! # The self-rooted SOS transfer on the identified physical law -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open scoped ENNReal
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Dimers (translatePlaneMatching)
noncomputable section

/-- The common root is the actual horizontal-face Palm reference root.
This gives the origin value needed when changing to physical self-rooting. -/
theorem sosPhysicalTripleLocalLimit_referenceOrigin_ae
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (L : StationaryErgodicLozengeLaw) (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    (μ : ProbabilityMeasure SosPhysicalTriple) (hμ : SosPhysicalTripleLocalLimit β θ₁ θ₂ μ) :
    ∀ᵐ p ∂(μ : Measure SosPhysicalTriple), p 2 0 = 0 := by
  have hm := (measurable_pi_apply 2 :
    Measurable (fun p : SosPhysicalTriple => p 2))
  have hE : MeasurableSet {h : HexCoord → ℤ | h 0 = 0} :=
    (measurableSet_singleton (0 : ℤ)).preimage (measurable_pi_apply 0)
  have hPalm := sosPhysicalTripleLocalLimit_referenceLaw hβ hθ₁ hθ₂ μ hμ L hL
  apply (ae_map_iff hm.aemeasurable hE).1
  rw [hPalm]
  apply (ae_map_iff hmsosPhysicalPalmReferenceHeight_measurable.aemeasurable hE).2
  rw [hmsosTransferPalmMeasure_eq_section]
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem physicalPalmSection_measurable] with M hM
  exact physicalPalmReferenceHeight_zero M hM.1 hM.2

/-- The SOS transfer uses the diagonal logarithmic variance from the
matched covariance theorem, the identified physical triple, and the
smooth-test invariance under self-rooting (§6.4 [`sec:sos-physical-limit`]). -/
theorem sosPhysicalSelfRootGff_of_localLimit_and_covariance
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (L : StationaryErgodicLozengeLaw) (hmix : HmsosMixingLozengeLaw L)
    (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    (μ : ProbabilityMeasure SosPhysicalTriple) (hμ : SosPhysicalTripleLocalLimit β θ₁ θ₂ μ)
    (herg : ∀ E : Set SosPhysicalTriple, MeasurableSet E →
      (∀ v, sosPhysicalTripleShift v ⁻¹' E = E) →
      (μ : Measure SosPhysicalTriple) E = 0 ∨ (μ : Measure SosPhysicalTriple) Eᶜ = 0)
    (hm : Integrable (fun p => (sosK3DisplacementMagnitude p 0 : ℝ) ^ (2 : ℝ))
      (μ : Measure SosPhysicalTriple))
    (aStar : ℝ) (AD Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (ha : 0 < aStar) (hcov : HeightCovarianceLimitStatement L aStar AD Ld)
    (hgff : HmsosHasLocalSobolevGffLimit (hmsosDiagonalHeightLaw L)
      (Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|)) Ld 1) :
    (∀ z : HexCoord, Integrable (fun h : HexCoord → ℤ => (h z : ℝ))
        (μ.map sosPhysicalSelfRoot : Measure (HexCoord → ℤ))) ∧
      TiltedIsing.HasGFFScalingLimit (μ.map sosPhysicalSelfRoot)
        (Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|) / lozengeOrientationDensity L 2)
        ((hmsosPhysicalCoordinateEquiv L).symm.trans Ld) := by
  have hroot := sosPhysicalSelfRoot_integrable_of_localLimit hβ hθ₁ hθ₂ L hL μ hμ hm
  have hsecond := hmsosGffPhysicalTransfer_heightMoment_of_logarithmicVariance L
    (logarithmicHeightVarianceInput_of_heightCovarianceLimit L aStar AD Ld ha hcov)
  have hcommon := sosPhysicalCommonRootGff_of_localLimit hβ hθ₁ hθ₂ L hmix hL
    hsecond μ hμ herg hm aStar AD Ld hgff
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

/-- The SOS transfer on a conditioned complete-history reconstruction.
Ergodicity is derived from the geometric Palm action and the equality of
the reconstructed and physical laws. The smooth-test limit is then
carried to the actual self-rooted Gibbs height (§6.4 [`sec:sos-physical-limit`]). -/
theorem sosPhysicalSelfRootGff_of_conditionedReadout
    {D : Type*} [MeasurableSpace D]
    (Λ : Measure (TiltedIsing.Impl.Dimers.PlaneHoneycombMatching × D))
    [IsProbabilityMeasure Λ]
    (A : TiltedIsing.Impl.ErgodicCorrectionFieldAction
      (TiltedIsing.Impl.Dimers.PlaneHoneycombMatching × D) Λ)
    (hbase : ∀ v x, (A.shift v x).1 = translatePlaneMatching (-v) x.1)
    (project : SosDecoratedPalmSample D → SosMarkedColumnData) (hp : Measurable project)
    (hgraph : ∀ᵐ x ∂Λ.comap ((↑) : SosDecoratedPalmSample D → _),
      SosMarkedGraphReadout (project x))
    (hcov : ∀ v, ∀ᵐ x ∂Λ.comap ((↑) : SosDecoratedPalmSample D → _),
      (project (sosDecoratedPalmTranslate A hbase v x)).2 =
        sosMarkedColumnShift v (project x).2)
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (n Θ₁ Θ₂ : ℕ → ℕ+) (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
    (R : ProbabilityMeasure SosPhysicalTriple) (hR : SosPhysicalTripleLocalLimit β θ₁ θ₂ R)
    (Q : ProbabilityMeasure SosMarkedColumnData)
    (hQ : ∀ᵐ ω ∂(Q : Measure SosMarkedColumnData), SosMarkedGraphReadout ω)
    (hlocal : Tendsto (fun k => conditionProbabilityMeasure
      (sosPhysicalDiagonalLaw β hβ (n := n k) (Θ₁ := Θ₁ k) (Θ₂ := Θ₂ k)
        sosMarkedColumnObservation) (physicalPalmCylinder SosMarkedColumnReadout)) atTop (𝓝 Q))
    (c : ℝ≥0∞)
    (hpush : (Q : Measure SosMarkedColumnData) =
      c • (Λ.comap ((↑) : SosDecoratedPalmSample D → _)).map project)
    (L : StationaryErgodicLozengeLaw) (hmix : HmsosMixingLozengeLaw L)
    (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    (hm : Integrable (fun p => (sosK3DisplacementMagnitude p 0 : ℝ) ^ (2 : ℝ))
      (R : Measure SosPhysicalTriple))
    (aStar : ℝ) (AD Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (ha : 0 < aStar) (hheight : HeightCovarianceLimitStatement L aStar AD Ld)
    (hgff : HmsosHasLocalSobolevGffLimit (hmsosDiagonalHeightLaw L)
      (Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|)) Ld 1) :
    (∀ z : HexCoord, Integrable (fun h : HexCoord → ℤ => (h z : ℝ))
        (R.map sosPhysicalSelfRoot : Measure (HexCoord → ℤ))) ∧
      TiltedIsing.HasGFFScalingLimit (R.map sosPhysicalSelfRoot)
        (Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|) / lozengeOrientationDensity L 2)
        ((hmsosPhysicalCoordinateEquiv L).symm.trans Ld) := by
  have herg := sosPhysicalTripleLocalLimit_ergodic_of_conditionedReadout Λ A hbase project hp
    hgraph hcov hβ n Θ₁ Θ₂ hw R hR Q hQ hlocal c hpush
  exact sosPhysicalSelfRootGff_of_localLimit_and_covariance hβ hθ₁ hθ₂ L hmix hL R hR
    herg hm aStar AD Ld ha hheight hgff

end
end TiltedIsing.Impl.Transfer
end
