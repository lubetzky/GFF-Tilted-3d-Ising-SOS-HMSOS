-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticSampledSeedSymbol
public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
public import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickChartScaling
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
import all TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import all TiltedIsing.Impl.RG.CoefficientRgReferenceVertexMomentum
import all TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingRestart
import Mathlib.Tactic

/-! # The first routed leaf of the sampled C.3 restart -/

public section

open Classical MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- On an exactly conserving word in the adapted first-shell region,
the actual input to the sampled beta has the normalized continuum
symbol, the subtraction and the prescribed quartic reinsertion.
Charged, unbalanced and odd words vanish. The sampling chart is
determined by the selected dispersion and the same plateau, so
the identity is available for every incoming word of the Wick route
(§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet7C3FirstSampledInput_symbol_eq_of_physicalFourier
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (n : ℕ) (α : Fin (n+2) → Fin 4) (q : Fin (n+2) → ℝ × ℝ)
    (hq : ∀ i, momentumNorm (D.A (q i)) < 2 * infraredScale D.shell 0)
    (hzero : (∑ i, infraredPhysicalMomenta D.shell.p α q i) = 0) :
    let _ : JetSamplingKernel := coefficientRgReferenceSampler
    let s := infraredScale D.shell 0
    let N := packet7C3OrdinaryPhysicalCoefficients D ν
    let J := o4PretrimEndpoint D N
    let ζ := 1 + z 0
    let K := J.normalize ζ
    let I := packet7C3SampledOrdinarySeed D ν ζ
    let H : JetKernelPrescribedHistory := ⟨fun j => ⟨0,0,l j⟩, fun j => 1 + z (j+1)⟩
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    let A := JetKernel.localize D.shell.p s (H.localCoefficients 0)
    let V := A.add (jetFlowFromWithSampling G D.shell H I 0)
    J.ReferenceFlavorNeutral →
    (∀ b, IsFiniteMeasure (referencePlanar_endpointMarks N (n+1) b).variation) →
    (∀ b, ∀ᵐ x ∂(referencePlanar_endpointMarks N (n+1) b).variation, x 0 = 0) →
    K.FiniteAt κ ρ s → I.FiniteAt κ ρ s →
    V.symbol (n+1) α q =
      if Even (n+2) ∧ InfraredBalancedLabels α ∧ (∑ i, referenceFlavorCharge (α i)) = 0 then
        A.symbol (n+1) α q + ζ⁻¹ ^ ((n+2)/2) * o4ContinuumEndpointSymbol N (n+1) α q -
          (JetKernel.localize D.shell.p s (K.localReadout s)).symbol (n+1) α q
      else 0 := by
  let sampling : JetSamplingKernel := coefficientRgReferenceSampler
  intro _ s N J ζ K I H G A V hJ hfin hpin hK hI
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  by_cases h : Even (n+2) ∧ InfraredBalancedLabels α ∧ (∑ i, referenceFlavorCharge (α i)) = 0
  · have hcharge := referenceWordMomentum_eq_zero_of_flavorNeutral D.shell.p
      (fun i => (α i, JetMultiIndex.zero)) h.2.2
    have hquasi : jetQuasiMomentum α q = 0 := by
      rw [jetPhysicalMomentum_sum, hcharge, zero_add] at hzero
      exact hzero
    let W := referenceRestartSamplingChart D 0
    have hCarrier : JetPhysicalCarrier W.fermiPoint W.radius α q := by
      refine ⟨fun i => ?_, ?_⟩
      · exact (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D 0 _ (hq i)).le
      · change InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta D.shell.p α q i)
        exact ⟨0,0, hzero.trans (by simp only [Int.cast_zero, mul_zero]; rfl)⟩
    have hi := packet7C3SampledOrdinarySeed_symbol_eq_continuum_sub_of_finitePinned
      D ν ζ W rfl hκ hρ hs le_rfl n α q ⟨h.1,h.2.1⟩ hcharge
      (fun i => (norm_le_referenceMomentumNorm _).trans (hCarrier.1 i)) hquasi hCarrier
      hfin hpin hK hI
    have hA : A.FiniteAt κ ρ s := JetKernel.localize_finiteAt _ _ _ _ _
    rw [ite_eq_left h, show V = A.add I from rfl, hA.symbol_add hI hκ.le hρ hs]
    change I.symbol (n+1) α q = _ at hi
    rw [hi]
    abel
  · rw [ite_eq_right h]
    by_cases hWord : Even (n+2) ∧ InfraredBalancedLabels α
    · have hCharged : (∑ i, referenceFlavorCharge (α i)) ≠ 0 :=
        fun hzero => h ⟨hWord.1,hWord.2,hzero⟩
      have hKNeutral : K.ReferenceFlavorNeutral := by
        intro f a x ha
        change ζ⁻¹ ^ (f/2) * J.value f a x = 0
        rw [hJ f a x ha, mul_zero]
      have hINeutral : I.ReferenceFlavorNeutral := by
        rw [show I = @JetKernel.trim (jetF54SamplingKernel D) _ K D.shell 0 from
          packet7C3SampledOrdinarySeed_eq_trim_pretrimEndpoint D ν ζ]
        exact @JetKernel.ReferenceFlavorNeutral.trim (jetF54SamplingKernel D) _ _ hKNeutral D.shell 0
      have hANeutral : A.ReferenceFlavorNeutral := JetKernel.localize_referenceFlavorNeutral _ _ _
      exact (referenceFlavorNeutral_add hANeutral hINeutral).symbol_eq_zero _ _ hCharged
    · apply JetKernel.symbol_eq_zero_of_not_supported
      exact fun hh => hWord ⟨hh.2.1,hh.2.2⟩

end TiltedIsing.Impl.Reference
