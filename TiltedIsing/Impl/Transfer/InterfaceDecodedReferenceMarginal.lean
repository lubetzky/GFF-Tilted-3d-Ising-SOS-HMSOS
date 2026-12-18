-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfacePalmDecodedLaw
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanes
public import TiltedIsing.Impl.Transfer.InterfaceDisplacementMeanSlopes
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmSlopes
import TiltedIsing.Impl.Transfer.InterfaceDecoderLimitClauses

/-! # The reference marginal of the conditioned decoded interface

The normalization in §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] acts only on the horizontal
base event. It therefore commutes with forgetting the group records.
The decoded height then has the canonical matching Palm law.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal

/-- The common-rooted reference height has precisely the Palm
reference marginal of the base matching law (Lemma 6.15 [`lem:physical-reconstruction`]). -/
theorem interfaceDecodedReferenceMarginal_of_base
    (Q : ProbabilityMeasure InterfaceJointLimitConfiguration) (L : StationaryErgodicLozengeLaw)
    (hv : ∀ᵐ x ∂(Q : Measure InterfaceJointLimitConfiguration), InterfaceBaseValid x.2)
    (hm : InterfaceJointStationaryMixing Q)
    (hpos : ∀ i : Fin 3, 0 < (Q : Measure _).real (interfaceBaseEvent 0 i))
    (hBase : interfaceJointBaseLaw Q = interfaceLozengeBaseLaw L) :
    (ProbabilityTheory.cond (Q : Measure _) interfaceJointHorizontalFace).map
      (fun x => interfacePhysicalHistoryHeight 2 (interfaceDecode x)) =
        (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight := by
  let μ := (Q : Measure InterfaceJointLimitConfiguration)
  let f := fun x : InterfaceJointLimitConfiguration => interfaceInv x.2
  let E : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching := {M | M.val (blackVertex 0) = 2}
  let F := interfaceJointHorizontalFace
  let ν := ProbabilityTheory.cond μ F
  have hf : Measurable f := measurable_interfaceInvConfig
  have hmap : μ.map f = L.measure := by
    change μ.map (interfaceInv ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_interfaceInv measurable_snd]
    change (interfaceJointBaseLaw Q).map interfaceInv = _
    rw [hBase]
    unfold interfaceLozengeBaseLaw
    rw [Measure.map_map measurable_interfaceInv measurable_interfaceBlackOrientationField]
    have he : interfaceInv ∘ interfaceBlackOrientationField = id := funext interfaceInv_field
    rw [he, Measure.map_id]
  have hE : MeasurableSet E :=
    ((measurable_pi_apply (blackVertex 0)).comp measurable_subtype_coe) (measurableSet_singleton 2)
  have hpre : f ⁻¹' E =ᵐ[μ] F := by
    filter_upwards [hv] with x hx
    change ((interfaceInv x.2).val (blackVertex 0) = 2) = (x.2 0 = 2)
    have he := congrFun (interfaceBlackOrientationField_interfaceInv hx) 0
    change (interfaceInv x.2).val (blackVertex 0) = x.2 0 at he
    rw [he]
  have hPalm : ν.map f = hmsosTransferPalmMeasure L := by
    ext A hA
    have hFA : MeasurableSet (f ⁻¹' A) := hf hA
    rw [Measure.map_apply hf hA]
    change ProbabilityTheory.cond μ F (f ⁻¹' A) = _
    rw [ProbabilityTheory.cond_apply measurableSet_interfaceJointHorizontalFace]
    have hFmass : μ F = L.measure E := by
      rw [← measure_congr hpre, ← Measure.map_apply hf hE, hmap]
    have hInter : μ (F ∩ f ⁻¹' A) = L.measure (E ∩ A) := by
      have he : F ∩ f ⁻¹' A =ᵐ[μ] f ⁻¹' (E ∩ A) := by
        filter_upwards [hpre] with x hx
        exact congrArg (fun p : Prop => p ∧ x ∈ f ⁻¹' A) hx.symm
      rw [measure_congr he, ← Measure.map_apply hf (hE.inter hA), hmap]
    rw [hFmass, hInter]
    change _ = ((L.measure E)⁻¹ • L.measure.restrict E) A
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA, Set.inter_comm]
  have hRead : (fun x => interfacePhysicalHistoryHeight 2 (interfaceDecode x)) =ᵐ[ν]
      physicalPalmReferenceHeight ∘ f := by
    filter_upwards [ProbabilityTheory.cond_absolutelyContinuous
      (s := F) (interfaceDecoderReference_ae Q hv hm hpos)] with x hx
    obtain ⟨M, hM, href, _⟩ := hx
    have he : M = f x := by
      change M = interfaceInv x.2
      rw [← hM, interfaceInv_field]
    rw [he] at href
    exact funext href
  change ν.map _ = _
  rw [Measure.map_congr hRead, ← Measure.map_map hmsosPhysicalPalmReferenceHeight_measurable hf, hPalm]

/-- The decoded reference plane is read directly from the Palm reference
marginal. Its slopes are the two orientation ratios. -/
theorem interfaceDecodedReferencePlane_of_marginal
    (Q : ProbabilityMeasure InterfaceJointLimitConfiguration) (L : StationaryErgodicLozengeLaw)
    (hmarg : (ProbabilityTheory.cond (Q : Measure _) interfaceJointHorizontalFace).map
      (fun x => interfacePhysicalHistoryHeight 2 (interfaceDecode x)) =
        (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight) :
    HasUniformPhysicalPlane
      (ProbabilityTheory.cond (Q : Measure _) interfaceJointHorizontalFace)
      (fun z x => (interfacePhysicalHistoryHeight 2 (interfaceDecode x) z : ℝ))
      (lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2)
      (lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2) := by
  have hp := hmsosPalmReference_plane L
  rw [← hmarg] at hp
  exact ae_of_ae_map
    ((measurable_interfacePhysicalHistoryHeight 2).comp measurable_interfaceDecode).aemeasurable hp

/-- The matching Palm gradient formulas and the two integrable
displacements give the mean slopes in all three physical layers. -/
theorem interfacePhysicalHistoryMeanSlopes_of_palmMarginal
    (μ : ProbabilityMeasure InterfacePhysicalHistory) (L : StationaryErgodicLozengeLaw)
    (θ₁ θ₂ : ℝ) (hstat : ∀ v, MeasurePreserving (interfacePhysicalHistoryShift v) (μ : Measure _) μ)
    (hGraphs : ∀ᵐ h ∂(μ : Measure _), InterfacePhysicalLowerGraphs h)
    (hMag : Integrable (fun h => (interfacePhysicalDisplacementMagnitude h 0 : ℝ)) (μ : Measure _))
    (hRef : (μ : Measure _).map (interfacePhysicalHistoryHeight 2) =
      (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight)
    (hRatios : ∀ i : Fin 2,
      lozengeOrientationDensity L i.castSucc / lozengeOrientationDensity L 2 =
        if i.val = 0 then θ₁ else θ₂) :
    InterfacePhysicalHistoryMeanSlopes μ θ₁ θ₂ := by
  apply interfacePhysicalHistoryMeanSlopes_of_reference_and_stationary μ θ₁ θ₂ hstat hGraphs hMag
  intro i
  let f := interfacePhysicalHistoryHeight 2
  let g := fun φ : ℤ × ℤ → ℤ => ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ)
  have hf : Measurable f := measurable_interfacePhysicalHistoryHeight 2
  have hcast : Measurable (fun k : ℤ => (k : ℝ)) := measurable_of_countable _
  have hg : Measurable g := hcast.comp ((measurable_pi_apply _).sub (measurable_pi_apply _))
  obtain ⟨hi, hmean⟩ := hmsosPalmReference_mean_slopes L i
  change Integrable g ((hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight) at hi
  change (∫ φ, g φ ∂((hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight)) = _ at hmean
  rw [← hRef] at hi hmean
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable).mp hi, ?_⟩
  change (∫ h, g (f h) ∂(μ : Measure _)) = _
  rw [← integral_map hf.aemeasurable hi.aestronglyMeasurable, hmean, neg_div, hRatios]

end TiltedIsing.Impl.Transfer
end
