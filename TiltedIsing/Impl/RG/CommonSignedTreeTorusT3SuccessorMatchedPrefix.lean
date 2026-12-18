-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorStatements
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedBetaPrefix
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedBetaReality
import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import Mathlib.Tactic

/-! # Comparison of the native and matched local histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

private theorem nativeLocal_succ
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (j : ℕ) :
    let D := physicalNativeShellChart A
    let ζ := PhysicalT2BulkHistory.divisor A V j
    let B := (PhysicalT2BulkHistory.normalized A V (j+1)).localReadout
      (infraredScale D.shell (j+1))
    (PhysicalT2BulkHistory.prescription A V).localCoefficients (j+1) =
      ⟨B.nu, fun w a => B.slope w a -
        (ζ - 1) * linearDispersion D.shell w (jetMomentumBasis a) / ζ, B.quartic⟩ := by
  intro D ζ B
  let C := physicalKernelChart A false
  let u := PhysicalT2BulkHistory.state A V j
  let z := physicalT2ReferenceScalar A j (quarticPrefix u.1) (ratioPrefix u.1)
  let L := (PhysicalT2BulkHistory.raw A V j).localReadout (infraredScale D.shell (j+1))
  have hζ : ζ = 1 + z := congrArg (1 + ·)
    (KernelChart.referenceAdvance_ratio C (physicalT2ReferenceScalar A) u)
  have hloc : (PhysicalT2BulkHistory.prescription A V).localCoefficients (j+1) =
      ⟨fun w => L.nu w / ζ,
        fun w a => (L.slope w a - z * linearDispersion D.shell w (jetMomentumBasis a)) / ζ,
        L.quartic / ζ^2⟩ := by
    change (let c := (C.referenceAdvance (physicalT2ReferenceScalar A) u).1 (Fin.last (j+1))
            (⟨fun w => c.1.1 w / ζ, fun w a => c.1.2.1 w a / ζ, c.1.2.2⟩ :
              JetLocalCoefficients)) = _
    simp only [KernelChart.referenceAdvance, Fin.snoc_last]
    rw [hζ]
    rfl
  have hn : jetFlowLocalEncode B = jetFlowLocalNormalize ζ (jetFlowLocalEncode L) :=
    JetKernel.localReadout_normalize _ _ _
  have hν (w : Fin 2) : B.nu w = ζ⁻¹ * L.nu w :=
    congrArg (fun x : JetFlowLocalVector => x.1 w) hn
  have hs (w a : Fin 2) : B.slope w a = ζ⁻¹ * L.slope w a :=
    congrArg (fun x : JetFlowLocalVector => x.2.1 w a) hn
  have hq : B.quartic = ζ⁻¹ ^ 2 * L.quartic := congrArg Prod.snd (congrArg Prod.snd hn)
  rw [hloc]
  congr 1
  · funext w
    rw [hν, div_eq_mul_inv, mul_comm]
  · funext w a
    rw [hs, show ζ - 1 = z by rw [hζ, add_sub_cancel_left]]
    ring
  · rw [hq, div_eq_mul_inv, inv_pow, mul_comm]

private theorem matchedLocal_succ
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κFlow ρFlow)
    (hCausal : O.FlowIsCausal) (hV : O.initialInteraction.PhysicalReal) (j : ℕ) :
    let ζ := O.prescribedHistory.normalization j
    let B := (O.flow.action.action (j+1)).localPart
    O.prescribedHistory.localCoefficients (j+1) =
      ⟨B.nu, fun w a => B.slope w a -
        (ζ - 1) * linearDispersion D.shell w (jetMomentumBasis a) / ζ, B.quartic⟩ := by
  have hRead := O.localReadout_eq_of_causal hCausal (j+1)
  obtain ⟨t, x, hReal, hForward, _, _, _, _, hShell, hHist, _⟩ := hCausal
  let H := sourceCriticalHistoryOfCoordinates t x
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
  let ζ (k : ℕ) : ℂ := 1 + (R.z (k+1) : ℂ)
  let P := sourceCriticalPrescribedHistory H ζ
  let Dh := criticalHalfCutoff D
  let g := criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
    R.z R.Z false
  let U := coefficientRgSampledIntegratedKernel D g (criticalOuterHistory P)
    O.initialInteraction (j+1)
  let B := U.localReadout (infraredScale D.shell (j+1))
  let Bhalf := U.localReadout (infraredScale Dh.shell (j+1))
  change O.normalizedShells = g at hShell
  change O.prescribedHistory = criticalOuterHistory P at hHist
  intro ζ' B'
  have hζ : ζ' = ζ j := congrArg (fun Q : JetKernelPrescribedHistory => Q.normalization j) hHist
  have hB : B' = B := by
    change (O.flow.action.action (j+1)).localPart = _
    rw [hRead, hShell, hHist]
  obtain ⟨hν, hs, hq⟩ := hForward j
  have hν' (w : Fin 2) : (P.localCoefficients (j+1)).nu w = Bhalf.nu w := by
    have h := congrFun hν w
    change (P.localCoefficients (j+1)).nu w = 2 * (P.localCoefficients j).nu w +
      (Bhalf.nu w - 2 * (P.localCoefficients j).nu w) at h
    rw [h]
    ring
  have hs' (w a : Fin 2) : (P.localCoefficients (j+1)).slope w a =
      B.slope w a - (R.z (j+1) : ℂ) * linearDispersion D.shell w (jetMomentumBasis a) / ζ j := by
    have h := congrFun hs (w, a)
    change (P.localCoefficients (j+1)).slope w a = (P.localCoefficients j).slope w a +
      (B.slope w a - (P.localCoefficients j).slope w a -
        (R.z (j+1) : ℂ) * linearDispersion D.shell w (jetMomentumBasis a) / ζ j) at h
    rw [h]
    ring
  have hq' : H.lambda (j+1) = B.quartic.re := by
    change H.lambda (j+1) - H.lambda j = (B.quartic - (H.lambda j : ℂ)).re at hq
    rw [Complex.sub_re, Complex.ofReal_re] at hq
    linarith only [hq]
  have hqreal : star B.quartic = B.quartic :=
    (coefficientRgSampledIntegratedKernel_physicalReal_of_realHistory D O.initialInteraction H
      hV hReal (j+1)).localReadout _ |>.2.2
  have hqcast : (B.quartic.re : ℂ) = B.quartic := by
    have hi := congrArg Complex.im hqreal
    simp only [Complex.star_def, Complex.conj_im] at hi
    apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im]
      linarith only [hi]
  have hMass (w : Fin 2) : Bhalf.nu w = 2 * B.nu w := by
    simp only [Bhalf, B, Dh, criticalHalfCutoff_scale, infraredScale_succ]
    exact criticalComplexLocalReadout_halfScale_mass _ _ _
  have hDifference : ζ j - 1 = (R.z (j+1) : ℂ) := add_sub_cancel_left _ _
  rw [hB, hζ, hDifference, hHist]
  change (⟨fun w => (P.localCoefficients (j+1)).nu w / 2,
    (P.localCoefficients (j+1)).slope, (H.lambda (j+1) : ℂ)⟩ : JetLocalCoefficients) = _
  congr 1
  · funext w
    rw [hν', hMass]
    ring
  · exact funext fun w => funext fun a => hs' w a
  · rw [hq', hqcast]

/-- On the same native seed, align the incoming local histories using
the sampled slow actions and common shell operators and field divisors.
In the quadratic slope the kinetic subtraction is in the outgoing
field units. The mass of the matched history uses the outer units. -/
theorem physicalT3_prescription_eq_matched_of_seed_and_prefix
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (J : ℕ)
    {κFlow ρFlow : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput (physicalNativeShellChart A) κFlow ρFlow)
    (hCausal : O.FlowIsCausal) (hV : V.PhysicalReal) (hSeed : O.initialInteraction = V)
    (hShell : ∀ j < J, PhysicalT2BulkHistory.shells A V j = O.normalizedShells j)
    (hDiv : ∀ j < J, PhysicalT2BulkHistory.divisor A V j = O.prescribedHistory.normalization j)
    (hAction : ∀ j ≤ J, SlowQuotientAt A V j) :
    ∀ j ≤ J, (PhysicalT2BulkHistory.prescription A V).localCoefficients j =
      O.prescribedHistory.localCoefficients j
    := by
  let D := physicalNativeShellChart A
  let H := PhysicalT2BulkHistory.prescription A V
  let g := PhysicalT2BulkHistory.shells A V
  have hV' : O.initialInteraction.PhysicalReal := hSeed.symm ▸ hV
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero =>
      obtain ⟨t, x, _, _, hInitial, _, _, _, _, hHist, _⟩ := hCausal
      rw [hSeed] at hInitial
      rw [hHist]
      let P := sourceCriticalPrescribedHistory (sourceCriticalHistoryOfCoordinates t x)
        (fun k => 1 + ((criticalCausalNormalization (criticalCanonicalNormalizationJet D
          (sourceCriticalHistoryOfCoordinates t x).lambda)).z (k + 1) : ℂ))
      let L (l : JetLocalCoefficients) : JetLocalCoefficients :=
        { l with nu := fun w => l.nu w / 2 }
      change V.localReadout (infraredScale D.shell 0) = L (P.localCoefficients 0)
      change V.localReadout (infraredScale (criticalHalfCutoff D).shell 0) =
        P.localCoefficients 0 at hInitial
      rw [← hInitial]
      have hMass (w : Fin 2) : (V.localReadout (infraredScale (criticalHalfCutoff D).shell 0)).nu w =
          2 * (V.localReadout (infraredScale D.shell 0)).nu w := by
        rw [criticalHalfCutoff_scale, infraredScale_succ]
        exact criticalComplexLocalReadout_halfScale_mass _ _ _
      let B := V.localReadout (infraredScale D.shell 0)
      let Bhalf := V.localReadout (infraredScale (criticalHalfCutoff D).shell 0)
      change JetLocalCoefficients.mk B.nu B.slope B.quartic =
        JetLocalCoefficients.mk (fun w => Bhalf.nu w / 2) B.slope B.quartic
      congr 1
      funext w
      rw [show Bhalf.nu w = 2 * B.nu w from hMass w]
      ring
    | succ j =>
      have hjJ := (Nat.lt_succ_self j).trans_le hj
      have hK := coefficientRgSampledIntegratedKernel_succ_congr_prefix D V
        (g := g) (g' := O.normalizedShells) (H := H) (H' := O.prescribedHistory) j
        (fun k hk => hShell k (hk.trans_lt hjJ))
        (fun k hk => ih k (Nat.lt_succ_of_le hk) ((Nat.le_succ_of_le hk).trans hj))
        (fun k hk => hDiv k (hk.trans_lt hjJ))
      have hLocal := congrArg SourceRGAction.localPart (hAction (j+1) hj)
      change (PhysicalT2BulkHistory.normalized A V (j+1)).localReadout (infraredScale D.shell (j+1)) =
        (coefficientRgSampledIntegratedKernel D g H V (j+1)).localReadout (infraredScale D.shell (j+1))
        at hLocal
      let hRead (U : JetKernel D.shell.p) :=
        (coefficientRgSampledIntegratedKernel D O.normalizedShells O.prescribedHistory U
          (j+1)).localReadout (infraredScale D.shell (j+1))
      have hMatched := (O.localReadout_eq_of_causal hCausal (j+1)).trans
        (congrArg hRead hSeed)
      rw [hK] at hLocal
      change _ = hRead V at hLocal
      rw [← hMatched] at hLocal
      rw [nativeLocal_succ, matchedLocal_succ O hCausal hV', hLocal, hDiv j hjJ]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
