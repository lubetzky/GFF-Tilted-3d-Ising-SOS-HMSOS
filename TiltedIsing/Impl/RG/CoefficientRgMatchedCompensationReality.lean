-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedInitialReadout
public import TiltedIsing.Impl.RG.CoefficientRgMatchedFirstStepReadout
public import TiltedIsing.Impl.RG.CriticalFlowPhysicalLocalKernelReality
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import Mathlib.Tactic

/-! # Reality of the compensated matching datum -/

public section

namespace TiltedIsing.Impl.RG

open scoped ComplexConjugate

/-- The compensating jet has the required conjugate mass, signed conjugate
slopes, and vanishing quartic (eq. (5.21) [`eq:physical-dispersion`]; Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem coefficientRgCompensatingJet_real (y : PhysicalChartParameter) :
    CriticalLocalCoefficientsReal (coefficientRgCompensatingJet y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    fin_cases w
    · rfl
    · change y.1 = conj (conj y.1)
      simp
  · intro w a
    fin_cases w
    · rfl
    · let v := if a = 0 then y.2.1 else y.2.2
      change v = -conj (-conj v)
      simp
  · change conj (0 : ℂ) = 0
    simp

/-- The actual compensation preserves reflection-conjugation of the
local readout, also when passing to the half-chart localization scale
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem coefficientRgCompensatedInitialInteraction_readout_real_of_real
    {p : Fin 2 → ℝ × ℝ} {U : JetKernel p} {κ ρ s : ℝ}
    (hU : U.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (y : PhysicalChartParameter) (t : ℝ)
    (hreal : CriticalLocalCoefficientsReal (U.localReadout t)) :
    CriticalLocalCoefficientsReal ((coefficientRgCompensatedInitialInteraction U s y).localReadout t) := by
  let Q := JetKernel.localize p s (coefficientRgCompensatingJet y)
  have hQ : Q.FiniteAt κ ρ s := JetKernel.localize_finiteAt p κ ρ s _
  have hq : CriticalLocalCoefficientsReal (Q.localReadout t) :=
    (JetKernel.localize_physicalReal p s _ (coefficientRgCompensatingJet_real y)).localReadout t
  change CriticalLocalCoefficientsReal ((U.add Q).localReadout t)
  rw [hU.localReadout_add hQ hκ hρ hs t]
  refine ⟨?_, ?_, ?_⟩
  · intro w
    simp only [JetLocalCoefficients.add, hreal.1, hq.1, map_add]
  · intro w a
    simp only [JetLocalCoefficients.add, hreal.2.1, hq.2.1, map_add, neg_add]
  · simp only [JetLocalCoefficients.add, map_add, hreal.2.2, hq.2.2]

/-- At a matched point, the tuned half-chart history solves the causal
recursion of the actual compensated interaction and has exactly that
interaction's full initial datum. These are the forward-step and readout
clauses needed to construct `FlowIsCausal` (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem coefficientRgMatchedInitialCertification_of_outerMatch
    (D : AdaptedInfraredCutoffData) {U : JetKernel D.shell.p} {κ ρ : ℝ}
    (hU : U.FiniteAt κ ρ (infraredScale D.shell 0)) (hκ : 0 < κ) (hρ : 0 < ρ)
    (y : PhysicalChartParameter) (x : SourceCriticalCoordinates) :
    let s := infraredScale D.shell 0
    let Dh := criticalHalfCutoff D
    let sh := infraredScale Dh.shell 0
    let full := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false
    let reference := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) true
    let H := sourceCriticalHistoryOfCoordinates ((U.localReadout sh).quartic.re) x
    let V := coefficientRgCompensatedInitialInteraction U s y
    let R := sourceCriticalNormalization Dh reference H.lambda
    CriticalLocalCoefficientsReal (U.localReadout sh) →
    SourceCriticalHistoryReal H →
    SourceCriticalForwardStep (sourceCausalCriticalBeta Dh full reference (sourceRGRemainder sh U)) H →
    coefficientRgOuterTunedPlusJet (criticalHistoryQuadratic x 0) =
      y + matchedBulkFlowCorrection s (U.symbol 1 (jetQuadraticLabels 0) 0)
        ((U.localReadout s).slope 0 0, (U.localReadout s).slope 0 1) →
    SourceCriticalForwardStep (sourceCausalCriticalBeta Dh full reference V) H ∧
      V.localReadout sh =
        (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ))).localCoefficients 0 := by
  intro s Dh sh full reference H V R hreal hH htuned hmatch
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hsh : sh = s / 2 := by
    change infraredScale (criticalHalfCutoff D).shell 0 = infraredScale D.shell 0 / 2
    rw [criticalHalfCutoff_scale, infraredScale_succ]
  refine ⟨sourceCriticalForwardStep_compensated_of_remainder Dh full reference
    hU hκ hρ hs hsh y htuned, ?_⟩
  have hrealV := coefficientRgCompensatedInitialInteraction_readout_real_of_real
    hU hκ hρ hs y sh hreal
  have hread := coefficientRgCompensatedInitialInteraction_readout_of_outerMatch
    hU hκ hρ hs y x (fun j => 1 + (R.z (j + 1) : ℂ))
  change SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates ((U.localReadout sh).quartic.re) x) at hH
  change CriticalLocalCoefficientsReal (V.localReadout sh) at hrealV
  change V.localReadout sh =
    (sourceCriticalPrescribedHistory
      (sourceCriticalHistoryOfCoordinates ((U.localReadout sh).quartic.re) x)
      (fun j => 1 + (R.z (j + 1) : ℂ))).localCoefficients 0
  rw [hsh] at hH hrealV ⊢
  exact hread hrealV hH hmatch

end TiltedIsing.Impl.RG
