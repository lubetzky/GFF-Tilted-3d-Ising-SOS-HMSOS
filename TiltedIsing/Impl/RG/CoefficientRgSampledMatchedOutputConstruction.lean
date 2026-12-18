-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightMatchedGeometry
import TiltedIsing.Impl.RG.CriticalFlowBallAdmissibility
import Mathlib.Tactic

/-! # Construct the matched output on the sampled causal history -/

public section

namespace TiltedIsing.Impl.RG

open Dimers Lozenge
open scoped ENNReal ComplexConjugate

/-- The source-free action history on the outer chart, with the same
propagated jet in the generated beta as in the prescribed-history
recursion (§5.4.1 [`sec:infrared-scales`]). -/
private noncomputable def coefficientRgSampledCausalActionHistory
    (D : AdaptedInfraredCutoffData) (κ ρ : ℝ) (g : SourceRGNormalizedShells)
    (P : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) :
    CoefficientRgEffectiveActionHistory D κ ρ where
  action := coefficientRgSampledIntegratedAction D g P V
  localReadout j := (coefficientRgSampledIntegratedAction D g P V j).localPart
  localReadout_eq _ := rfl
  propagatedReadout
    | 0 => P.localCoefficients 0
    | j + 1 => sourceRGPropagatedLocalPart P j
  betaCoefficient j := (coefficientRgSampledIntegratedAction D g P V j).betaIncrement
    (match j with
    | 0 => P.localCoefficients 0
    | k + 1 => sourceRGPropagatedLocalPart P k)
  betaCoefficient_eq _ := rfl
  normInfimum j := SourceRGAction.rootSize κ ρ (coefficientRgSampledIntegratedAction D g P V j)
  normInfimum_eq _ := rfl

private theorem coefficientRgSampled_localReadout_outer
    {D : AdaptedInfraredCutoffData} (V : JetKernel D.shell.p)
    (P : JetKernelPrescribedHistory)
    (h : V.localReadout (infraredScale (criticalHalfCutoff D).shell 0) =
      P.localCoefficients 0) :
    V.localReadout (infraredScale D.shell 0) = (criticalOuterHistory P).localCoefficients 0 := by
  change V.localReadout (infraredScale D.shell 0) =
    { P.localCoefficients 0 with nu := fun w => (P.localCoefficients 0).nu w / 2 }
  rw [← h, criticalHalfCutoff_scale, infraredScale_succ]
  have hs : (infraredScale D.shell 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos D.shell.dStar.property (by positivity)).ne'
  unfold JetKernel.localReadout
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
  congr 1
  funext w
  field_simp [hs]

/-- The remaining analytic clauses at the compensated endpoint selected
by matching. All tests use the corrected causal recursion on the actual
kernel and its outer-chart classes (Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
structure CoefficientRgSampledMatchedHistoryInputs
    (MP : CoefficientRgMatchedFlowParameters) (D : AdaptedInfraredCutoffData)
    (V : JetKernel D.shell.p) (t δ d : ℝ) (x : SourceCriticalCoordinates) : Prop where
  real : SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x)
  forward :
    SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V)
      (sourceCriticalHistoryOfCoordinates t x)
  initial :
    let Dh := criticalHalfCutoff D
    let H := sourceCriticalHistoryOfCoordinates t x
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    V.localReadout (infraredScale Dh.shell 0) =
      (sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ))).localCoefficients 0
  small : SourceCriticalHistorySmall (sourceCriticalHistoryOfCoordinates t x) MP.ε MP.ρ
  weighted :
    ∃ K > 0, ‖x‖ ≤ K * (δ + infraredScale D.shell 0 * |t| + t ^ 2)
  matchedWeighted :
    (2 + criticalFlowHistoryDecayConstant) * ‖x‖ + |t| ≤ MP.C * d
  scalar :
    let H := sourceCriticalHistoryOfCoordinates t x
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    ∃ C > 0, ∀ j, |R.z (j + 1)| ≤
      min (C * (|t| + (δ + infraredScale D.shell 0 * |t| + t ^ 2)) ^ 2) (MP.C * d ^ 2)
  trees :
    let Dh := criticalHalfCutoff D
    let H := sourceCriticalHistoryOfCoordinates t x
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let g := criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
      R.z R.Z false
    let P := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ)))
    ∀ j, ConditionalRenormalizedTreesSampledRepresentationStatement D g P V MP.κ MP.ρ j

/-- A matched quadratic datum with normal tree sums and the uniform
scalar-jet estimate gives a causal output on the physical shell.
The sampled normalization is computed from the same quartic history.
The endpoint budget and the physical kernel are explicit so the
moving-member and marked-source ties can use this output. -/
theorem coefficientRgSampledMatchedOutput_of_historyInputs
    (MP : CoefficientRgMatchedFlowParameters) (D : AdaptedInfraredCutoffData)
    (w : LiquidHoneycombWeights) (V : JetKernel D.shell.p) (x : SourceCriticalCoordinates)
    (β t δ : ℝ) (hδ : 0 ≤ δ) (hδε : δ ≤ MP.ε ^ 2) (hr : MP.rDecay = criticalHistoryExponent)
    (ε : ConditionalRGDegreeParameter) (κ : {u : ℝ // 0 < u})
    (hε : ε.val = MP.ε) (hκ : κ.val = MP.κ)
    (hbudget : conditionalRGInfraredEndpointNorm ε (criticalHalfCutoff D).shell.dStar κ
      (coefficientRgJetKernelOrdered V) ≤ ENNReal.ofReal δ) :
    let d := MP.Cd * Real.exp (-MP.cd * Real.rpow β (2 / 5 : ℝ))
    let ell₀ := bareGradientCoordinates (kasteleynBareDispersion w)
      (physicalPlaneToComplex (liquidRootPlus w))
    δ ≤ d → MP.C * d ^ 2 < 1 →
    ‖D.shell.p 0 - liquidRootPlus w‖ + ‖(coefficientRgShellMatchedDispersion D).ell -
      ![ell₀.1, ell₀.2]‖ ≤ MP.C * d →
    CoefficientRgSampledMatchedHistoryInputs MP D V t δ d x →
    ∃ O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ,
      O.beta = β ∧ O.dispersionWeights = w ∧ O.movingConstant = MP.Cd ∧
      O.movingExponent = MP.cd ∧ O.epsilon = MP.ε ∧ O.flow.delta ≤ O.dBeta ∧
      O.EndpointBudgetTied ∧ O.UniformBounds MP.C MP.rDecay ∧
      O.FreeDifferentialIsGradient ∧ O.FlowIsCausal ∧
      O.flow.dispersion = O.dispersion ∧ O.actualInitialQuadratic = O.criticalInitialQuadratic ∧
      O.ShellMatched ∧ O.initialInteraction = V := by
  intro d ell₀ hδd hsmall hgeometry h
  let Dh := criticalHalfCutoff D
  let full := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false
  let H := sourceCriticalHistoryOfCoordinates t x
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
  let g := criticalCausalShells Dh full R.z R.Z false
  let innerP := sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ))
  let P := criticalOuterHistory innerP
  let act := coefficientRgSampledCausalActionHistory D MP.κ MP.ρ g P V
  let dispersion := coefficientRgShellMatchedDispersion D
  have hreadout : act.localReadout 0 = P.localCoefficients 0 :=
    coefficientRgSampled_localReadout_outer V innerP h.initial
  obtain ⟨C, hC, hz⟩ := h.scalar
  have hZ := criticalReferenceNormalization_ratio_of_jet_bound R hsmall
    (fun j => (hz j).trans (min_le_right _ _))
  have hZc (j : ℕ) : |R.Z (j + 1) / R.Z j - 1| ≤
      C * (|t| + (δ + infraredScale D.shell 0 * |t| + t ^ 2)) ^ 2 := by
    rw [hZ.2.1 j]
    exact (hz j).trans (min_le_left _ _)
  obtain ⟨K, hK, hweighted⟩ := h.weighted
  let a := δ + infraredScale D.shell 0 * |t| + t ^ 2
  let l := criticalHistoryQuarticLimit t x.2.2
  let Cr := criticalFlowHistoryDecayConstant
  have hCr : 0 ≤ Cr := inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  have hDecay := (criticalHistory_decay_estimate_of_weighted_bound t x hweighted).2.2.2
  have hpoint j (M : ℝ) (hM : ‖x‖ ≤ M) :
      criticalFlowQuadraticCoefficientNorm (H.q j) +
        |H.lambda (j + 1) - H.lambda j| + |H.lambda j - l| ≤
          (2 + Cr) * M * (((2 : ℝ) ^ (-criticalHistoryExponent)) ^ j) := by
    change _ ≤ (2 + Cr) * M * criticalTailRatio ^ j
    exact (criticalHistory_decay_estimate_of_weighted_bound t x hM).2.2.1 j
  have hmain :
      (∀ j, criticalFlowQuadraticCoefficientNorm (H.q j) +
        |H.lambda (j + 1) - H.lambda j| + |H.lambda j - l| ≤
          MP.C * d * (((2 : ℝ) ^ (-criticalHistoryExponent)) ^ j)) ∧
        |l| ≤ MP.C * d := by
    have hbound : (2 + Cr) * ‖x‖ + |t| ≤ MP.C * d := h.matchedWeighted
    have hlead : (2 + Cr) * ‖x‖ ≤ MP.C * d :=
      (le_add_of_nonneg_right (abs_nonneg t)).trans hbound
    refine ⟨fun j => (hpoint j ‖x‖ le_rfl).trans (mul_le_mul_of_nonneg_right hlead (by positivity)), ?_⟩
    have hl : |l - t| ≤ Cr * ‖x‖ :=
      (criticalHistory_decay_estimate_of_weighted_bound t x le_rfl).2.2.2
    calc
      |l| = |l - t + t| := by rw [sub_add_cancel]
      _ ≤ |l - t| + |t| := abs_add_le _ _
      _ ≤ MP.C * d := by nlinarith only [hl, hbound, norm_nonneg x]
  have hlocal : |l - t| ≤ (2 + Cr) * K * a := by
    have hKa : 0 ≤ K * a := (norm_nonneg x).trans hweighted
    have hmul := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hKa
    change |l - t| ≤ Cr * (K * a) at hDecay
    calc
      |l - t| ≤ Cr * (K * a) := hDecay
      _ ≤ (2 + Cr) * (K * a) := by linarith [hmul]
      _ = (2 + Cr) * K * a := by ring
  let flow : CoefficientRgCriticalFlowOutput D MP.κ MP.ρ MP.ε V :=
    { dispersion := dispersion
      history := H
      action := act
      initialInteraction := V
      initialInteraction_eq := rfl
      t := t
      delta := δ
      initialQuartic_eq := criticalHistoryQuartic_zero t x.2.2
      lambdaLimit := criticalHistoryQuarticLimit t x.2.2
      initialEndpointBudget := hδ
      smallness := ⟨hδε, h.small⟩
      decay := ⟨(2 + Cr) * K, mul_pos (by linarith) hK, fun j => by
        simpa only [mul_assoc] using hpoint j (K * a) hweighted, hlocal⟩
      referenceNormalization := R.Z
      referenceNormalization_pos := hZ.1
      referenceNormalization_zero := R.Z_zero
      referenceNormalization_ratio := ⟨C, hC, hZc⟩ }
  let O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ :=
    { pPlus := D.shell.p 0
      pMinus := D.shell.p 1
      dispersionWeights := w
      freeFermiPoint := liquidRootPlus w
      freeFermiPoint_eq := rfl
      dressedDifferential := dispersion.ell
      conjugateDifferential := fun i => -conj (dispersion.ell i)
      dispersion := dispersion
      initialInteraction := V
      epsilon := MP.ε
      flow := flow
      beta := β
      differential_eq := rfl
      flow_dispersion_eq := rfl
      freeDifferential := ![ell₀.1, ell₀.2]
      movingConstant := MP.Cd
      movingConstant_pos := MP.Cd_pos
      movingExponent := MP.cd
      movingExponent_pos := MP.cd_pos
      dBeta := d
      dBeta_pos := mul_pos MP.Cd_pos (Real.exp_pos _)
      dBeta_eq := rfl
      pairedFermiPoints := D.opposite_zeros
      matchingConstant := MP.C
      matchingConstant_pos := MP.C_pos
      matchingBound := hgeometry
      differentialPairing := fun _ => rfl
      flowBound := ⟨MP.C, MP.C_pos, hmain.1⟩
      limitingQuarticBound := ⟨MP.C, MP.C_pos, hmain.2⟩
      referenceNormalization := R.Z
      referenceNormalization_pos := hZ.1
      referenceNormalization_eq_flow := rfl
      referenceNormalizationBound := ⟨MP.C, MP.C_pos, hZ.2.2⟩
      normalizedShells := g
      prescribedHistory := P
      sourceFreeTreeExpansion := h.trees
      actualInitialQuadratic := act.localReadout 0
      criticalInitialQuadratic := P.localCoefficients 0
      actualInitialQuadratic_eq := hreadout
      actualInitialQuadratic_flow_eq := rfl }
  refine ⟨O, rfl, rfl, rfl, rfl, rfl, hδd, ⟨ε, κ, hε, hκ, hbudget⟩, ?_,
    ?_, ⟨t, x, h.real, h.forward, h.initial, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩,
    rfl, hreadout, ⟨rfl, ?_⟩, rfl⟩
  · rw [hr]
    exact ⟨hgeometry, hmain.1, hmain.2, hZ.2.2⟩
  · obtain ⟨L, hderiv, hL⟩ := coefficientRgFreeGradientAt_plus w
    exact ⟨L, hderiv, hL⟩
  · intro p
    simpa only [Fin.sum_univ_two, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false] using
      coefficientRgShellMatchedDispersion_linear D (p 0, p 1)

end TiltedIsing.Impl.RG
