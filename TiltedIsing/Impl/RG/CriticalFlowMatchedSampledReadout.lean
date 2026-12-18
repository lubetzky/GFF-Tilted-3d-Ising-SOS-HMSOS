-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowPhysicalFixedPoint
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedBetaReality
import Mathlib.Tactic

/-! # The signed sampled readout on a matched real critical history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ComplexConjugate

/-- The sampled untrimmed successor reads the next prescribed mass and
quartic. Its slope still contains the divided kinetic term, which is
removed exactly once. This relates the matched critical coordinates to
the quantities stored (§5.4.2 [`sec:critical-flow`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem physicalPacketFour_sampledLocal_eq_of_forwardStep
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (hV : V.PhysicalReal) (H : SourceCriticalHistory) (hH : SourceCriticalHistoryReal H)
    (hStep : SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V) H)
    (j : ℕ) :
    let D' := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let ζ (k : ℕ) := 1 + (R.z (k + 1) : ℂ)
    let P := sourceCriticalPrescribedHistory H ζ
    let g := criticalCausalShells D' (criticalMatchingShell D' (adaptedInfraredCutoff D 0) false)
      R.z R.Z false
    let U := coefficientRgSampledIntegratedKernel D g (criticalOuterHistory P) V (j + 1)
    let L := U.localReadout (infraredScale D'.shell (j + 1))
    L.nu = (P.localCoefficients (j + 1)).nu ∧
    (∀ w i, L.slope w i - (R.z (j + 1) : ℂ) *
      linearDispersion D'.shell w (jetMomentumBasis i) / ζ j = (P.localCoefficients (j + 1)).slope w i) ∧
    L.quartic = (P.localCoefficients (j + 1)).quartic := by
  intro D' R ζ P g U L
  let B := sourceSampledCausalCriticalBeta D V H j
  obtain ⟨hMass,hSlope,hQuartic⟩ := hStep j
  refine ⟨?_, ?_, ?_⟩
  · funext w
    have hm := congrFun hMass w
    change (H.q (j+1)).1 w = (2 : ℝ) • (H.q j).1 w + (L.nu w - 2 * (H.q j).1 w) at hm
    rw [Complex.real_smul, Complex.ofReal_ofNat] at hm
    change L.nu w = (H.q (j+1)).1 w
    linear_combination -hm
  · intro w i
    have hv := congrFun hSlope (w,i)
    change (H.q (j+1)).2 (w,i) = (H.q j).2 (w,i) +
      (L.slope w i - (H.q j).2 (w,i) -
        (R.z (j+1) : ℂ) * linearDispersion D'.shell w (jetMomentumBasis i) / ζ j) at hv
    change _ = (H.q (j+1)).2 (w,i)
    linear_combination -hv
  · have hr := (sourceSampledCausalCriticalBeta_real D V H hV hH j).2.2
    change conj B.quartic = B.quartic at hr
    change H.lambda (j+1) - H.lambda j = B.quartic.re at hQuartic
    have him := congrArg Complex.im hr
    simp only [Complex.conj_im] at him
    have hIm : B.quartic.im = 0 := by linarith only [him]
    change L.quartic = (H.lambda (j+1) : ℂ)
    have hB : L.quartic = B.quartic + (H.lambda j : ℂ) := by
      change L.quartic = L.quartic - (H.lambda j : ℂ) + (H.lambda j : ℂ)
      rw [sub_add_cancel]
    rw [hB]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re]
      linarith only [hQuartic]
    · simp only [Complex.add_im, Complex.ofReal_im, hIm, add_zero]

end TiltedIsing.Impl.RG.Packet3
