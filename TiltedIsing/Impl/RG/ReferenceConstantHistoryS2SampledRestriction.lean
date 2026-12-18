-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2CanonicalRestriction
import TiltedIsing.Impl.RG.CriticalFlowComplexRealShells
import TiltedIsing.Impl.RG.CriticalFlowReferenceTrimReality
import TiltedIsing.Impl.RG.CoefficientRgCausalTwoHistoryReadout
import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import Mathlib.Tactic

/-! # Restrict the complex sampled forcing to the sampled real member -/

public section

open scoped ComplexConjugate

namespace TiltedIsing.Impl.RG

/-- The complex sampled output restricted to the real ratios is the
untrimmed output used by the member. Only the completed ratios
are used in the input to the terminal integration (§5.4.2 [`sec:critical-flow`]). -/
theorem criticalComplexSampledOutput_eq_of_realRatios
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (H : SourceCriticalHistory) (z : ℕ → ℝ) (hz : z 0 = 0) (j : ℕ) :
    let d := criticalHalfCutoff D
    let g := criticalCausalShells d (criticalMatchingShell d (adaptedInfraredCutoff D 0) false)
      z (criticalCumulativeNormalization z) false
    let ζ := fun k => 1 + (z (k + 1) : ℂ)
    let P := criticalOuterHistory (sourceCriticalPrescribedHistory H ζ)
    (criticalComplexCanonicalUnrescaled D (coefficientRgComplexHistoryOfReal H) V
        (fun k => (z k : ℂ)) false j).normalize (ζ j) =
      coefficientRgSampledIntegratedKernel D g P V (j + 1) := by
  intro d g ζ P
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let a := fun k => sourceRGShellPairing D (g k)
  let G := jetKernelCanonicalIntegration a
  let P' : JetKernelPrescribedHistory :=
    ⟨P.localCoefficients, fun k => if k < j then ζ k else 1⟩
  have hg : criticalComplexShells D (fun k => (z k : ℂ)) false = g :=
    funext (criticalComplexShells_ofReal D z hz false)
  unfold criticalComplexCanonicalUnrescaled
  rw [hg]
  change (G.integration j (G.flowInput D.shell P' V j)).normalize (ζ j) =
    (G.integration j (G.flowInput D.shell P V j)).normalize (ζ j)
  have hI := canonicalIrrelevantFlow_congr_prefix D.shell V (g := a) (g' := a)
    (H := P') (H' := P) j (fun _ _ => rfl) (fun _ _ => rfl)
    (fun k hk => ite_eq_left hk)
  rw [JetKernelIntegration.flowInput, JetKernelIntegration.flowInput, hI]

/-- With shared real ratios, the complex reference quartic increment
is exactly the real sampled beta of S2. reflection makes the
reference quartic real before absorption (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]; §5.4.1 [`sec:infrared-scales`]). -/
theorem criticalComplexReferenceQuartic_eq_sampled_of_realRatios
    (D : AdaptedInfraredCutoffData) (l : ℕ → ℝ) (j : ℕ) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
    let L : ℕ → ℂ := fun k => l k
    let z := criticalComplexScalarHistory D L
    (∀ k, z k = (R.z k : ℂ)) →
    (((criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory L) (JetKernel.zero D.shell.p)
        z true j).normalize (1 + z (j + 1))).localReadout (infraredScale D.shell (j + 1))).quartic -
      L j = (normalizedPureReferenceBeta D l j : ℂ) := by
  intro R L z hz
  rw [show z = fun k => (R.z k : ℂ) from funext hz,
    coefficientRgComplexReferenceUnrescaled_ofReal D l R.z R.z_zero j]
  let s := infraredScale D.shell (j + 1)
  let u := ((criticalCanonicalReferenceUnrescaled D l R.z j).localReadout s).quartic
  have hn := congrArg (fun x : JetFlowLocalVector => x.2.2)
    (JetKernel.localReadout_normalize (criticalCanonicalReferenceUnrescaled D l R.z j)
      (1 + (R.z (j + 1) : ℂ)) s)
  change (((criticalCanonicalReferenceUnrescaled D l R.z j).normalize
      (1 + (R.z (j + 1) : ℂ))).localReadout s).quartic =
        (1 + (R.z (j + 1) : ℂ))⁻¹ ^ 2 * u at hn
  rw [hn]
  have hu : conj u = u :=
    (criticalCanonicalReferenceUnrescaled_localReadout_real D l R.z j).2.2
  have hreal : (u.re : ℂ) = u := by
    apply Complex.ext
    · simp
    · have h := congrArg Complex.im hu
      simp only [Complex.conj_im] at h
      simpa only [Complex.ofReal_im] using (show (0 : ℝ) = u.im by linarith)
  change (1 + (R.z (j + 1) : ℂ))⁻¹ ^ 2 * u - (l j : ℂ) =
    ((u.re / (1 + R.z (j + 1)) ^ 2 - l j : ℝ) : ℂ)
  push_cast
  rw [hreal, div_eq_mul_inv, inv_pow, mul_comm u]

/-- The real forcing is the complex sampled nonreference beta plus
the real sampled reference beta. The half-chart mass and scalar-absorption
subtractions therefore agree term by term (§5.4.2 [`sec:critical-flow`]). -/
theorem sourceSampledCausalCriticalBeta_eq_complex_add_reference_of_commonSlope
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (H : SourceCriticalHistory)
    (hslope : CoefficientRgComplexReferenceSlopeAt D
      (criticalComplexPureHistory (fun k => (H.lambda k : ℂ))))
    (hζ : ∀ j, 1 + criticalComplexScalarHistory D (fun k => (H.lambda k : ℂ)) (j + 1) ≠ 0)
    (j : ℕ) :
    jetFlowLocalEncode (sourceSampledCausalCriticalBeta D V H j) =
      sourceCriticalComplexNonreferenceBeta D V (coefficientRgComplexHistoryOfReal H) j +
        (0, 0, (normalizedPureReferenceBeta D H.lambda j : ℂ)) := by
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
  let Q := coefficientRgComplexHistoryOfReal H
  let z := criticalComplexScalarHistory D Q.lambda
  have hz : ∀ k, z k = (R.z k : ℂ) :=
    criticalComplexScalarHistory_eq_canonical_of_commonSlope D H.lambda hslope hζ
  have hu := criticalComplexSampledOutput_eq_of_realRatios D V H R.z R.z_zero j
  have href := criticalComplexReferenceQuartic_eq_sampled_of_realRatios D H.lambda j hz
  dsimp only at hu href
  have hs : infraredScale (criticalHalfCutoff D).shell (j + 1) =
      infraredScale D.shell (j + 1) / 2 := by
    rw [criticalHalfCutoff_scale, infraredScale_succ]
  unfold sourceSampledCausalCriticalBeta sourceCriticalComplexNonreferenceBeta jetFlowLocalEncode
  dsimp only
  rw [hs]
  change _ = (fun w => _, fun w a => _, _) + _
  let s := infraredScale D.shell (j + 1)
  let U := (criticalComplexCanonicalUnrescaled D Q V z false j).normalize (1 + z (j + 1))
  let U' := (criticalComplexCanonicalUnrescaled D Q V (fun k => (R.z k : ℂ)) false j).normalize
    (1 + (R.z (j + 1) : ℂ))
  change U' = coefficientRgSampledIntegratedKernel D
    (criticalCausalShells (criticalHalfCutoff D)
      (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
      R.z R.Z false)
    (criticalOuterHistory (sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ))))
    V (j + 1) at hu
  have hU : U = U' := by
    dsimp only [U, U']
    rw [show z = fun k => (R.z k : ℂ) from funext hz]
  rw [← hu]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext w
    change (U'.localReadout (s / 2)).nu w - 2 * (H.q j).1 w =
      (U.localReadout (s / 2)).nu w - 2 * (H.q j).1 w + 0
    rw [hU, add_zero]
  · funext w a
    change (U'.localReadout (s / 2)).slope w a - (H.q j).2 (w, a) -
      (R.z (j + 1) : ℂ) * linearDispersion D.shell w (jetMomentumBasis a) /
        (1 + (R.z (j + 1) : ℂ)) =
      (U.localReadout s).slope w a - (H.q j).2 (w, a) -
        z (j + 1) * linearDispersion D.shell w (jetMomentumBasis a) / (1 + z (j + 1)) + 0
    rw [hU, hz, add_zero]
    rfl
  · let v := (((criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory Q.lambda)
        (JetKernel.zero D.shell.p) z true j).normalize (1 + z (j + 1))).localReadout s).quartic
    change v - (H.lambda j : ℂ) = (normalizedPureReferenceBeta D H.lambda j : ℂ) at href
    change (U'.localReadout s).quartic - (H.lambda j : ℂ) =
      (U.localReadout s).quartic - v + (normalizedPureReferenceBeta D H.lambda j : ℂ)
    rw [hU, ← href]
    abel

end TiltedIsing.Impl.RG
