-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosTheoremConditional
public import TiltedIsing.Impl.Transfer.SosPhysicalPalmReferenceLimit
import TiltedIsing.Impl.Transfer.HmsosTheoremConditional
import TiltedIsing.Impl.Transfer.HmsosPhysicalHeightTransferFidiTheorem
import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitStationarity

/-! # Apply the physical-height criterion to the actual SOS triple limit -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

private theorem sosPhysical_reference_rooted_integrable
    (μ : ProbabilityMeasure SosPhysicalTriple) (L : StationaryErgodicLozengeLaw)
    (hPalm : (μ : Measure SosPhysicalTriple).map (fun p => p 2) =
      (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight)
    (hstat : ∀ z, MeasurePreserving (sosPhysicalTripleShift z) (μ : Measure _) μ) :
    ∀ z, Integrable (fun p : SosPhysicalTriple => ((p 2 z - p 2 0 : ℤ) : ℝ)) (μ : Measure _) := by
  let e (p : SosPhysicalTriple) : (HexCoord → ℤ) × (HexCoord → ℤ) := (p 2, p 2)
  have he : Measurable e := (measurable_pi_apply 2).prodMk (measurable_pi_apply 2)
  let m := μ.map e
  have hmstat (z) : MeasurePreserving (hmsosPhysicalPairShift z) (m : Measure _) m := by
    have hz := (hmsosPhysicalPairShift_continuous z).measurable
    refine ⟨hz, ?_⟩
    change ((μ : Measure _).map e).map _ = (μ : Measure _).map e
    rw [Measure.map_map hz he]
    change (μ : Measure _).map (e ∘ sosPhysicalTripleShift z) = _
    rw [← Measure.map_map he (hstat z).measurable, (hstat z).map_eq]
  have hgrad (i : Fin 2) :
      Integrable (fun p : (HexCoord → ℤ) × (HexCoord → ℤ) =>
        ((p.2 (physicalSlopeBaseStep i) - p.2 0 : ℤ) : ℝ)) (m : Measure _) := by
    have hp : Measure.map Prod.snd (m : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) =
        (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight := by
      change ((μ : Measure _).map e).map Prod.snd = _
      rw [Measure.map_map measurable_snd he]
      exact hPalm
    have hi := (hmsosPalmReference_mean_slopes L i).1
    rw [← hp] at hi
    have hf : Measurable (fun h : HexCoord → ℤ =>
        ((h (physicalSlopeBaseStep i) - h 0 : ℤ) : ℝ)) := by fun_prop
    exact (integrable_map_measure hf.aestronglyMeasurable measurable_snd.aemeasurable).mp hi
  intro z
  have hf : Measurable (fun p : (HexCoord → ℤ) × (HexCoord → ℤ) =>
    (hmsosPhysicalRootedHeight p z : ℝ)) := by
    unfold hmsosPhysicalRootedHeight
    fun_prop
  exact (integrable_map_measure hf.aestronglyMeasurable he.aemeasurable).mp
    (hmsosPhysicalRootedHeight_integrable m hmstat hgrad z)

/-- The actual limiting common-root SOS law gives integrable heights
after self-rooting. The signed stages are controlled by their common
second moment, and the reference gradients by the exact Palm marginal. -/
theorem sosPhysicalSelfRoot_integrable_of_localLimit
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (L : StationaryErgodicLozengeLaw) (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    (μ : ProbabilityMeasure SosPhysicalTriple) (hμ : SosPhysicalTripleLocalLimit β θ₁ θ₂ μ)
    (hm : Integrable (fun p => (sosK3DisplacementMagnitude p 0 : ℝ) ^ (2 : ℝ))
      (μ : Measure SosPhysicalTriple)) :
    ∀ z : HexCoord, Integrable (fun h : HexCoord → ℤ => (h z : ℝ))
      (μ.map sosPhysicalSelfRoot : Measure (HexCoord → ℤ)) := by
  obtain ⟨n, a, b, hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  have hstat := sosPhysicalTripleLocalLimit_stationary β θ₁ θ₂ hβ n a b hw μ hμ
  have hPalm := sosPhysicalTripleLocalLimit_referenceLaw hβ hθ₁ hθ₂ μ hμ L hL
  have hm' : Integrable (fun p => (sosPhysicalDisplacementMagnitude p 0 : ℝ) ^ (2 : ℕ))
      (μ : Measure SosPhysicalTriple) := by
    change Integrable (fun p => (sosK3DisplacementMagnitude p 0 : ℝ) ^ (2 : ℕ)) _
    simpa only [Real.rpow_two] using hm
  let d (p : SosPhysicalTriple) (z : HexCoord) : ℝ := (p 0 z - p 2 z : ℤ)
  have hsq := sosPhysicalReferenceFinal_square_integrable μ hm'
  have hf : Measurable (fun p : (HexCoord → ℤ) × (HexCoord → ℤ) =>
      (hmsosTransferDisplacement p 0 : ℝ) ^ (2 : ℕ)) := by
    unfold hmsosTransferDisplacement
    fun_prop
  have hs : Integrable (fun p => d p 0 ^ (2 : ℕ)) (μ : Measure _) :=
    (integrable_map_measure hf.aestronglyMeasurable
      sosPhysicalReferenceFinal_measurable.aemeasurable).mp hsq
  have hdmeas (z) : Measurable (fun p => d p z) := by
    unfold d
    fun_prop
  have h0 : Integrable (fun p => d p 0) (μ : Measure _) := by
    refine (hs.add (integrable_const 1)).mono' (hdmeas 0).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs]
    change |d p 0| ≤ d p 0 ^ 2 + 1
    nlinarith [sq_nonneg (|d p 0| - 1), sq_abs (d p 0)]
  intro z
  have hdz := (hstat z).integrable_comp_of_integrable h0
  have hd : Integrable (fun p => d p z) (μ : Measure _) := by
    refine hdz.congr (Filter.Eventually.of_forall fun p => ?_)
    unfold d sosPhysicalTripleShift
    simp
  have hsum := ((sosPhysical_reference_rooted_integrable μ L hPalm hstat z).add hd).sub h0
  have heval : Measurable (fun h : HexCoord → ℤ => (h z : ℝ)) := by fun_prop
  apply (integrable_map_measure heval.aestronglyMeasurable sosPhysicalSelfRoot_measurable.aemeasurable).2
  refine hsum.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [d, sosPhysicalSelfRoot, Function.comp_apply, Pi.sub_apply, Pi.add_apply,
    Int.cast_sub]
  ring

/-- The identified diagonal reference, the reconstructed ergodic
coupling, and the actual two-stage displacement moment give the source
physical-height limit on the common-root final field (§6.4 [`sec:sos-physical-limit`]). -/
theorem sosPhysicalCommonRootGff_of_localLimit
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (L : StationaryErgodicLozengeLaw) (hmix : HmsosMixingLozengeLaw L)
    (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L) (hsecond : HmsosDiagonalHeightSecondMoment L)
    (μ : ProbabilityMeasure SosPhysicalTriple) (hμ : SosPhysicalTripleLocalLimit β θ₁ θ₂ μ)
    (herg : ∀ E : Set SosPhysicalTriple, MeasurableSet E →
      (∀ v, sosPhysicalTripleShift v ⁻¹' E = E) →
      (μ : Measure SosPhysicalTriple) E = 0 ∨ (μ : Measure SosPhysicalTriple) Eᶜ = 0)
    (hm : Integrable (fun p => (sosK3DisplacementMagnitude p 0 : ℝ) ^ (2 : ℝ))
      (μ : Measure SosPhysicalTriple))
    (aStar : ℝ) (AD Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hgff : HmsosHasLocalSobolevGffLimit (hmsosDiagonalHeightLaw L)
      (Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|)) Ld 1) :
    TiltedIsing.HasGFFScalingLimit (μ.map (fun p => p 0))
      (Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|) / lozengeOrientationDensity L 2)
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
    _ Ld (hmsosPhysicalCoordinateEquiv L) (hmsosPhysicalCoordinateEquiv_formula L) hgff.1).2 Q hQfst
    (sosPhysicalReferenceFinal_stationaryErgodicDisplacement μ hstat herg)
    (sosPhysicalReferenceFinal_square_integrable μ hm')
  simpa only [hQsnd] using hGff

end
end TiltedIsing.Impl.Transfer
end
