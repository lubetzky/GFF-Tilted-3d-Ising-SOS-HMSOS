-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecodedReferenceMarginal
public import TiltedIsing.Impl.Transfer.InterfaceDisplacementPlanes
public import TiltedIsing.Impl.Transfer.InterfaceTheoremReconstructionSteps
import TiltedIsing.Impl.Transfer.SosPhysicalCompleteHistoryReference
import Mathlib.Tactic

/-! # The common physical plane and mean slopes of the actual decoder

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. The displacements are estimated before using the
common limiting planes for the sorting identities, as required.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter Topology MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal

/-- The primitive displacement bound vanishes at large radii. -/
theorem interfacePhysicalDisplacementTailBound_tendsto_zero
    (β C c : ℝ) (hβ : 1 ≤ β) (hc : 0 < c) :
    Tendsto (fun r : ℕ => ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C c r))
      atTop (𝓝 0) := by
  have hn : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha : 0 < c * β ^ (2 / 5 : ℝ) := mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)
  have h₁ := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hn.const_mul_atTop ha)
  have h₂ := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hn.const_mul_atTop hc)
  have h₂' : Tendsto (fun r : ℕ => Real.exp (-c * max (interfaceHistoryBudget β) (r : ℝ)))
      atTop (𝓝 0) := by
    apply h₂.congr'
    filter_upwards [hn.eventually_ge_atTop (interfaceHistoryBudget β)] with r hr
    simp [max_eq_right hr, Function.comp_def, neg_mul]
  have ht : Tendsto (fun r : ℕ => interfacePhysicalDisplacementTailBound β C c r)
      atTop (𝓝 0) := by
    simpa only [interfacePhysicalDisplacementTailBound, Function.comp_def, neg_mul, mul_zero,
      add_zero] using (h₁.const_mul C).add (h₂'.const_mul C)
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp ht

/-- Inputs for the physical history, common plane and mean slopes, all
on the actual law sequence and its conditioned decoder. -/
structure InterfacePhysicalReconstructionCoreInputs {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β C c θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (Q : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (L : StationaryErgodicLozengeLaw) : Prop where
  valid : ∀ᵐ x ∂(Q : Measure InterfaceJointLimitConfiguration), InterfaceBaseValid x.2
  mixing : InterfaceJointStationaryMixing Q
  positiveDensities : ∀ i : Fin 3, 0 < (Q : Measure _).real (interfaceBaseEvent 0 i)
  baseLaw : interfaceJointBaseLaw Q = interfaceLozengeBaseLaw L
  slopeRatios : ∀ i : Fin 2, lozengeOrientationDensity L i.castSucc / lozengeOrientationDensity L 2 =
    if i.val = 0 then θ₁ else θ₂
  historyLocal : InterfacePhysicalHistoryConvergesLocally
    (interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ)
    ((ProbabilityTheory.cond (Q : Measure _) interfaceJointHorizontalFace).map interfaceDecode)
  finiteGraphs : ∀ᶠ n : ℕ+ in atTop,
    ∀ᵐ h ∂(interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n),
      InterfacePhysicalLowerGraphs h ∧ InterfacePhysicalHistoryRooted h
  finiteTails : ∀ r : ℕ, 1 ≤ r → ∀ᶠ n : ℕ+ in atTop,
    interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n (interfacePhysicalDisplacementEvent r) ≤
      ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C c r)
  limitTails : InterfaceLimitDisplacementTails Q β C c

/-- The decoded physical history and the three common limiting planes
from the displacement bounds and the actual Palm reference law. -/
theorem interfacePhysicalReconstructionCore_of_inputs {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β C c θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (Q : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (L : StationaryErgodicLozengeLaw) (hβ : 1 ≤ β) (hC : 0 < C) (hc : 0 < c)
    (h : InterfacePhysicalReconstructionCoreInputs U β C c θ₁ θ₂ Θ Q L) :
    InterfaceReconstructedHistory
      (interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ) Q θ₁ θ₂ ∧
      InterfaceReconstructedPlanes Q θ₁ θ₂ := by
  let ν := ProbabilityTheory.cond (Q : Measure InterfaceJointLimitConfiguration)
    interfaceJointHorizontalFace
  obtain ⟨μ, hμ, hstat⟩ := interfaceDecodedPalmLaw_of_mixing Q h.valid h.mixing h.positiveDensities
  have hloc := h.historyLocal
  rw [← hμ] at hloc
  have hGraph := h.finiteGraphs.mono fun _ hn => hn.mono fun _ hh => hh.1
  have hRoot := h.finiteGraphs.mono fun _ hn => hn.mono fun _ hh => hh.2
  have hLower := interfaceSortingLowerGraphs_of_tight_displacements _ _ hloc hGraph hRoot _
    (interfacePhysicalDisplacementTailBound_tendsto_zero β C c hβ hc) h.finiteTails hstat.1
  have hRj : ∀ᵐ x ∂(Q : Measure InterfaceJointLimitConfiguration),
      IsGraphConfiguration (interfaceDecode x).reference := by
    have hb := interfaceBase_proper_ae Q h.valid h.mixing h.positiveDensities
    filter_upwards [h.valid, hb] with x hx hp
    let R := sosPalmPlanarReference (interfaceInv x.2) hp.2
    have href : (interfaceDecode x).reference = R.spin := by
      funext c
      have he := interfaceDecRef_blackOrientationField (interfaceInv x.2) c
      change interfaceDecRef (interfaceBlackOrientationField (interfaceInv x.2)) c = _ at he
      rw [interfaceBlackOrientationField_interfaceInv hx] at he
      exact he
    rw [href]
    exact footprintStack_graph R.spin R.monotone (R.ends 2)
  have hRν : ∀ᵐ x ∂ν, IsGraphConfiguration (interfaceDecode x).reference :=
    ProbabilityTheory.cond_absolutelyContinuous hRj
  have hRμ : ∀ᵐ x ∂(μ : Measure InterfacePhysicalHistory), IsGraphConfiguration x.reference := by
    have hs : MeasurableSet {x : InterfacePhysicalHistory | IsGraphConfiguration x.reference} := by
      have he : {x : InterfacePhysicalHistory | IsGraphConfiguration x.reference} =
          ⋂ v : ℤ × ℤ, ⋂ k : ℤ, {x : InterfacePhysicalHistory |
            x.reference (v.1, v.2, k) = decide (k < TiltedIsing.columnHeight x.reference v)} := by
        ext x
        simp [IsGraphConfiguration]
      rw [he]
      refine MeasurableSet.iInter fun v => MeasurableSet.iInter fun k => ?_
      have hm : Measurable (fun n : ℤ => decide (k < n)) := measurable_of_countable _
      exact measurableSet_eq_fun
        ((measurable_pi_apply (v.1, v.2, k)).comp measurable_interfacePhysicalHistory_reference)
        (hm.comp ((measurable_columnHeight_cube v).comp measurable_interfacePhysicalHistory_reference))
    rw [hμ]
    exact (ae_map_iff measurable_interfaceDecode.aemeasurable hs).mpr hRν
  have hGraphs : ∀ᵐ x ∂(μ : Measure _), InterfacePhysicalLowerGraphs x := by
    filter_upwards [hLower, hRμ] with x hx hr
    exact ⟨hx.1, hx.2, hr⟩
  have htail (r : ℕ) (hr : 1 ≤ r) :
      (μ : Measure _) (interfacePhysicalDisplacementEvent r) ≤
        ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C c r) := by
    have hE : MeasurableSet (interfacePhysicalDisplacementEvent r) :=
      measurable_interfacePhysicalDisplacementMagnitude 0 measurableSet_Ici
    rw [hμ, Measure.map_apply measurable_interfaceDecode hE]
    exact h.limitTails r hr
  obtain ⟨C₁, _, hm⟩ := interfacePhysicalDisplacement_moments_of_limit_tail C c 1 hC hc one_pos
  have hMag := (hm β hβ μ htail).1
  simp only [Real.rpow_one] at hMag
  have hRef := interfaceDecodedReferenceMarginal_of_base Q L h.valid h.mixing h.positiveDensities h.baseLaw
  have hRefμ : (μ : Measure _).map (interfacePhysicalHistoryHeight 2) =
      (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight := by
    rwa [hμ, Measure.map_map (measurable_interfacePhysicalHistoryHeight 2) measurable_interfaceDecode]
  have hmean := interfacePhysicalHistoryMeanSlopes_of_palmMarginal μ L θ₁ θ₂ hstat.1
    hGraphs hMag hRefμ h.slopeRatios
  obtain ⟨h₁, h₂⟩ := interfacePhysicalDisplacements_logarithmic_of_stationary μ β C c hβ hC hc
    hstat.1 hGraphs htail
  obtain ⟨ha, hb⟩ : lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2 = θ₁ ∧
      lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2 = θ₂ :=
    ⟨by simpa using h.slopeRatios 0, by simpa using h.slopeRatios 1⟩
  have href := interfaceDecodedReferencePlane_of_marginal Q L hRef
  rw [ha, hb] at href
  have h₁' := ae_of_ae_map measurable_interfaceDecode.aemeasurable (hμ ▸ h₁)
  have h₂' := ae_of_ae_map measurable_interfaceDecode.aemeasurable (hμ ▸ h₂)
  exact ⟨⟨μ, hμ, hloc, hstat, hmean, h₁, h₂⟩,
    interfaceReconstructedPlanes_of_logarithmicDisplacements Q θ₁ θ₂ href h₁' h₂'⟩

end TiltedIsing.Impl.Transfer
end
