-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCurvatureRestartedReadout
import TiltedIsing.Impl.RG.JetKernelHistoryBetaDifferences
import TiltedIsing.Impl.RG.JetKernelHistoryLocalIdentification
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart
import TiltedIsing.Impl.RG.JetKernelReadoutVanishing
import Mathlib.Tactic

/-! # The initial endpoint difference on the signed sampled recursion -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

private theorem complexEndpoint_fullReadout
    [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants)
    (G : JetKernelIntegration p) (D : InfraredShellData) (H : JetKernelPrescribedHistory)
    (I : JetKernel p) (j : ℕ) (hζ : ‖H.normalization j - 1‖ ≤ 1 / 96) :
    let s := infraredScale D
    let ζ := H.normalization j
    let J := jetFlowFromWithSampling G D H I j
    let L := JetKernel.localize p (s j) (H.localCoefficients j)
    J.IsIrrelevant → J.FiniteAt C.κ C.ρ (s j) →
    (G.betaKernel j ζ (L.add J)).FiniteAt C.κ C.ρ (s (j + 1)) →
    jetFlowLocalEncode (((G.integration j (L.add J)).normalize ζ).localReadout (s (j + 1))) =
      jetFlowLocalEncode ((L.normalize ζ).localReadout (s (j + 1))) +
        jetFlowLocalEncode (jetFlowBetaFromWithSampling G D H I j) := by
  intro s ζ J L hIr hJ hBeta
  have hρ := zero_lt_one.trans_le C.rho_ge_one
  have hs (i : ℕ) : 0 < s i := div_pos D.dStar.property (by positivity)
  have hJ' : (J.normalize ζ).FiniteAt C.κ C.ρ (s (j + 1)) := by
    change (J.normalize ζ).FiniteAt C.κ C.ρ (infraredScale D (j + 1))
    rw [infraredScale_succ]
    exact (hIr.carry_bound ζ hζ C.κ C.ρ (s j) C.κ_pos.le hρ.le (hs j)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ)
  have hL := JetKernel.normalize_localize_finiteAt p (s j) (H.localCoefficients j)
    ζ C.κ C.ρ (s (j + 1))
  have hsplit : (G.integration j (L.add J)).normalize ζ =
      ((L.normalize ζ).add (J.normalize ζ)).add (G.betaKernel j ζ (L.add J)) := by
    apply JetKernel.ext_value
    funext n labels sites
    simp only [JetKernelIntegration.integration, JetKernelIntegration.betaKernel, JetKernel.normalize,
      JetKernel.add, mul_add, add_assoc]
  have he : jetFlowBetaFromWithSampling G D H I j =
      (G.betaKernel j ζ (L.add J)).localReadout (s (j + 1)) := by
    change (((G.integration j (L.add J)).normalize ζ).add (((L.add J).normalize ζ).smul (-1))).localReadout _ = _
    rw [G.integration_sub_input]
  rw [hsplit, he,
    jetPropagatorMark_readout_add _ _ C.κ C.ρ _ _ C.κ_pos hρ (hs _) (hL.add hJ' (hs _).le) hBeta,
    jetPropagatorMark_readout_add _ _ C.κ C.ρ _ _ C.κ_pos hρ (hs _) hL hJ',
    (hIr.normalize ζ).localReadout_eq_zero hJ' C.κ_pos hρ (hs _) (s (j + 1))]
  simp [L, jetFlowLocalEncode]

set_option backward.isDefEq.respectTransparency false in
/-- The propagated local carry cancels in the endpoint difference. The
ordinary signed sampled beta then obeys short memory
from the actual trimmed initial perturbation (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). The shell constants and calculus bounds are fixed before
the prefix and may be taken from the physical curvature comparison. -/
theorem coefficientRgComplexInitialEndpoint_le_of_sampledBounds
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (H : SourceCriticalComplexHistory) (z : ℕ → ℂ) (j : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδC : δ ≤ C.ε₀)
    (hV : (@JetKernel.trim coefficientRgReferenceSampler _ V D.shell 0).normAt
      C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ))
    (hl : ∀ i ≤ j, ((⟨fun w => (H.q i).1 w / 2, (H.q i).2, H.lambda i⟩ :
      JetLocalCoefficients).magnitude : ℝ) ≤ C.ε₀)
    (hz : ∀ i ≤ j + 1, ‖z i‖ ≤ C.ε₀)
    (hS : ∀ i ≤ j, JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D z false i))
      C.κ (infraredScale D.shell i) C.c₁ C.cΓ) :
    ‖criticalComplexOutputReadout D H V z false j -
      criticalComplexOutputReadout D H (JetKernel.zero D.shell.p) z false j‖ ≤
        C.calculusMemoryConstant * δ * jetFlowDecay ^ j := by
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  let g i := sourceRGShellPairing D (criticalComplexShells D z false i)
  let G := jetKernelCanonicalIntegration g
  let T : JetKernelPrescribedHistory :=
    ⟨fun i => ⟨fun w => (H.q i).1 w / 2, (H.q i).2, H.lambda i⟩,
      fun i => if i < j + 1 then 1 + z (i + 1) else 1⟩
  let Z := JetKernel.zero D.shell.p
  let I : JetKernelTreeFlowSpace D.shell.p C D.shell 0 :=
    ⟨V.trim D.shell 0, V.trim_isIrrelevant _ _, hV.trans_lt ENNReal.ofReal_lt_top⟩
  have hI' : ‖I‖ ≤ 3 * C.cS * δ := ENNReal.toReal_le_of_le_ofReal (by positivity [C.cS_pos]) hV
  have hI : ‖I‖ ≤ 3 * C.cS * C.ε₀ :=
    hI'.trans (mul_le_mul_of_nonneg_left hδC (by positivity [C.cS_pos]))
  have h0 : ‖(0 : JetKernelTreeFlowSpace D.shell.p C D.shell 0)‖ ≤ 3 * C.cS * C.ε₀ := by
    rw [norm_zero]
    positivity [C.cS_pos, C.epsilon_pos]
  have hZtrim : Z.trim D.shell 0 = Z :=
    Z.trim_eq_zero_of_onsite_quadratic_zeroJets (fun _ _ _ _ => rfl)
      (fun _ _ _ h => absurd rfl h) D.shell 0
  have hζ i (hi : i ≤ j) : ‖T.normalization i - 1‖ ≤ C.ε₀ := by
    change ‖(if i < j + 1 then 1 + z (i + 1) else 1) - 1‖ ≤ _
    rw [ite_eq_left (Nat.lt_succ_of_le hi), add_sub_cancel_left]
    exact hz _ (Nat.succ_le_succ hi)
  have hd i (_ : i ≤ j) := coefficientRgReferenceSampler_valid D (i + 1)
  have htrim i (hi : i ≤ j) := bounds.trim_bound D.shell i (hd i hi) D.shell.p
  have hread (K : JetKernel D.shell.p) (hK : K.FiniteAt C.κ C.ρ (infraredScale D.shell j / 2)) :=
    bounds.readout_bound D.shell.p K _ (half_pos (div_pos D.shell.dStar.property (by positivity))) hK
  let B := jetKernelFiniteHistoryBetaMap C g D.shell T j hS hd htrim hread
  have h0' : (0 : JetKernelTreeFlowSpace D.shell.p C D.shell 0).val = Z := rfl
  have hbeta (X : JetKernelTreeFlowSpace D.shell.p C D.shell 0)
      (hX : ‖X‖ ≤ 3 * C.cS * C.ε₀) :
      B (X, 0) = jetFlowLocalEncode (jetFlowBetaFromWithSampling G D.shell T X.val j) := by
    have hdom := (jetKernelFiniteHistoryDomain_eventually C bounds g D.shell T j hS hd htrim
      X hX hl hζ).self_of_nhds
    simpa only [B, G, jetFlowHistoryAdd_zero] using
      jetKernelFiniteHistoryBetaMap_eq_of_domain C g D.shell T j hS hd htrim hread (X, 0) hdom
  have hout (U : JetKernel D.shell.p) (X : JetKernelTreeFlowSpace D.shell.p C D.shell 0)
      (hX : ‖X‖ ≤ 3 * C.cS * C.ε₀) (hU : X.val = U.trim D.shell 0) :
      criticalComplexOutputReadout D H U z false j =
        jetFlowLocalEncode (((JetKernel.localize D.shell.p (infraredScale D.shell j)
          (T.localCoefficients j)).normalize (T.normalization j)).localReadout
          (infraredScale D.shell (j + 1))) + B (X, 0) := by
    obtain ⟨hJ, hβ⟩ := coefficientRgSampledSuffix_finite_of_calculusBounds C bounds g D.shell T j
      hS hd htrim hl hζ X hX
    let T₀ : JetKernelPrescribedHistory :=
      ⟨T.localCoefficients, fun i => if i < j then 1 + z (i + 1) else 1⟩
    have hpre : G.irrelevantFlow D.shell T₀ U j = G.irrelevantFlow D.shell T U j := by
      exact canonicalIrrelevantFlow_congr_prefix D.shell U j (g := g) (g' := g)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun i hi => by
          change (if i < j then 1 + z (i + 1) else 1) = (if i < j + 1 then 1 + z (i + 1) else 1)
          rw [ite_eq_left hi, ite_eq_left (hi.trans (Nat.lt_succ_self _))])
    have hnorm : T.normalization j = 1 + z (j + 1) := ite_eq_left (Nat.lt_succ_self _)
    have hraw : criticalComplexOutputReadout D H U z false j =
        jetFlowLocalEncode (((G.integration j ((JetKernel.localize D.shell.p
          (infraredScale D.shell j) (T.localCoefficients j)).add
            (jetFlowFromWithSampling G D.shell T X.val j))).normalize (T.normalization j)).localReadout
          (infraredScale D.shell (j + 1))) := by
      unfold criticalComplexOutputReadout criticalComplexCanonicalUnrescaled
      change jetFlowLocalEncode (((G.integration j
        ((JetKernel.localize D.shell.p (infraredScale D.shell j) (T.localCoefficients j)).add
          (@JetKernelIntegration.irrelevantFlow (jetF54SamplingKernel D) _
            G D.shell T₀ U j))).normalize (1 + z (j + 1))).localReadout _) = _
      rw [← hnorm, ← coefficientRgReferenceSampler_flow, hpre, hU, jetFlowFrom_eq_irrelevantFlowWithSampling]
    have hIr : (jetFlowFromWithSampling G D.shell T X.val j).IsIrrelevant := by
      rw [hU, jetFlowFrom_eq_irrelevantFlowWithSampling]
      exact G.irrelevantFlow_isIrrelevant D.shell T U j
    rw [hraw, hbeta X hX]
    exact complexEndpoint_fullReadout C G D.shell T X.val j
      ((hζ j le_rfl).trans (C.epsilon_le.trans (min_le_left _ _))) hIr hJ hβ
  rw [hout V I hI rfl, hout Z 0 h0 (h0'.trans hZtrim.symm), add_sub_add_left_eq_sub]
  have hcompare := jetKernelFiniteHistoryBetaMap_initial_difference_closed C bounds
    g D.shell T j hS hd htrim hread I 0 hI h0 hl hζ
  have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hCβ := jetFlowConstants_calculusBetaConstant_nonneg C
  obtain ⟨_, _, hC, _, _⟩ := jetFlowConstants_calculusMemoryConstant_bounds C
  refine hcompare.trans ?_
  rw [sub_zero]
  calc
    _ ≤ (C.calculusBetaConstant * jetFlowDecay ^ j) * (3 * C.cS * δ) :=
      mul_le_mul_of_nonneg_left hI' (mul_nonneg hCβ (pow_nonneg hq _))
    _ = (3 * C.cS * C.calculusBetaConstant) * δ * jetFlowDecay ^ j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hδ) (pow_nonneg hq _)

end TiltedIsing.Impl.RG
