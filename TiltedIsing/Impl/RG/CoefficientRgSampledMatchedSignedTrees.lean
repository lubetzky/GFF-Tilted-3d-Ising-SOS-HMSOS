-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
public import TiltedIsing.Impl.RG.ReferencePlanarF57
import all TiltedIsing.Impl.RG.CoefficientRgOrdinarySignedBetaRoot
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import TiltedIsing.Impl.RG.JetKernelTreeSampledStepIdentification
import TiltedIsing.Impl.RG.ReferencePlanarSignedTreeFlow
import Mathlib.Tactic

/-! # Signed tree representation of the sampled matched recursion -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- The signed contracted root reads the sampled successor beta when its
children sum to the actual incoming kernel. The normalized carry
reads just the engineering transport of the prescribed local endpoint.
The root is evaluated before the next trim (Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem sourceRGSampledGeneratedBeta_hasSignedSum_of_inputFamily
    {I : Type*} (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ c₁ cΓ x : ℝ} (hκ : 0 < κ) (hρ : 1 ≤ ρ) (hx : 0 ≤ x)
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (g j)) κ
      (infraredScale D.shell j) c₁ cΓ)
    (hζ : ‖H.normalization j - 1‖ ≤ 1 / 96)
    (hreserve : (2 * ‖H.normalization j‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hsmall : (c₁ / cΓ) * x ≤ 1)
    (K : I → JetKernel D.shell.p)
    (hK : (∑' i, (K i).normAt κ ρ (infraredScale D.shell j)) ≤ ENNReal.ofReal x)
    (hsum : JetKernel.tsum K = sourceRGSampledSourceFreeInput D g H V j)
    (hI : letI : JetSamplingKernel := jetF54SamplingKernel D
      ((sourceRGIntegration D g).irrelevantFlow D.shell H V j).FiniteAt κ ρ
        (infraredScale D.shell j)) :
    let b := fun t => jetFlowLocalEncode
      ((jetKernelTreeContractedRootTerm (sourceRGIntegration D g) j K (H.normalization j) t).localReadout
        (infraredScale D.shell (j + 1)))
    Summable (fun t => ‖b t‖) ∧
      (∑' t, b t) = jetFlowLocalEncode (sourceRGSampledGeneratedBeta D g H V j) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro b
  let s := infraredScale D.shell j
  let G := sourceRGIntegration D g
  let ζ := H.normalization j
  let W := sourceRGSampledSourceFreeInput D g H V j
  let B := G.betaKernel j ζ W
  let term := jetKernelTreeContractedRootTerm G j K ζ
  have hpρ : 0 < ρ := zero_lt_one.trans_le hρ
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hA : G.OneStepEstimate j κ ρ s c₁ cΓ jetKernelOneStepSelfConstant (1 / 96) ζ :=
    S.oneStepEstimate ρ _ ζ hpρ le_rfl
  have hterms : (∑' t, (term t).normAt κ ρ (s / 2)) < ⊤ :=
    jetKernelTree_sum_normAt_half_lt_top_of_pretrim term κ ρ s hκ.le S.scale_pos.le
      ((jetKernelTreeContractedRootTerm_sum_pretrimNorm_le G j κ ρ s c₁ cΓ
        jetKernelOneStepSelfConstant (1 / 96) ζ hA hζ hreserve K x hx hCs hK
        (div_nonneg S.line_pos.le S.gram_pos.le) hsmall).trans_lt ENNReal.ofReal_lt_top)
  have htermSum : JetKernel.tsum term = B := by
    have h := jetKernelTreeContractedRootTerm_tsum_eq (sourceRGPairing D g) j κ ρ s c₁ cΓ
      (1 / 96) ζ S hκ.le hpρ le_rfl hζ hreserve K x hx hK hsmall
    rw [hsum] at h
    exact h
  have hBn : B.FiniteAt κ ρ (s / 2) :=
    htermSum ▸ (JetKernel.tsum_normAt_le term κ ρ (s / 2)).trans_lt hterms
  have hWn : W.normAt κ ρ s ≤ ENNReal.ofReal x := by
    change (sourceRGSampledSourceFreeInput D g H V j).normAt κ ρ s ≤ _
    rw [← hsum]
    exact (JetKernel.tsum_normAt_le K κ ρ s).trans hK
  have hcarry : (W.normalize ζ).FiniteAt κ ρ (s / 2) :=
    (W.rawCarry_normAt_halve_le hκ.le hpρ.le S.scale_pos ζ hζ).trans_lt
      (ENNReal.mul_lt_top (by norm_num) (hWn.trans_lt ENNReal.ofReal_lt_top))
  have houtput : coefficientRgSampledIntegratedKernel D g H V (j + 1) = (W.normalize ζ).add B := by
    rw [coefficientRgSampledIntegratedKernel_succ]
    apply JetKernel.ext_value
    funext n a u
    change ζ⁻¹ ^ (n / 2) * ((W.value n a u + (G.selfPart j W).value n a u) +
      (G.branchingPart j W).value n a u) =
      ζ⁻¹ ^ (n / 2) * W.value n a u + (ζ⁻¹ ^ (n / 2) * (G.selfPart j W).value n a u +
        ζ⁻¹ ^ (n / 2) * (G.branchingPart j W).value n a u)
    ring
  have hlocal : W.localReadout s = H.localCoefficients j :=
    G.flowInput_localReadout_of_finiteAt D.shell H V j κ ρ hκ hpρ hI
  have hsplit : (JetKernel.localize D.shell.p s (H.localCoefficients j)).add
      (sourceRGRemainder s W) = W := by
    rw [← hlocal]
    apply JetKernel.ext_value
    funext n a u
    change _ + (_ + -1 * _) = _
    ring
  have hcarryReadout : jetFlowLocalEncode ((W.normalize ζ).localReadout (s / 2)) =
      jetFlowLocalEncode (sourceRGPropagatedLocalPart H j) := by
    have h := rawCarry_readout_eq_propagated H j W hκ hpρ S.scale_pos
      (hWn.trans_lt ENNReal.ofReal_lt_top)
    dsimp only at h
    rwa [hsplit] at h
  have hbeta : jetFlowLocalEncode (sourceRGSampledGeneratedBeta D g H V j) =
      jetFlowLocalEncode (B.localReadout (s / 2)) := by
    unfold sourceRGSampledGeneratedBeta SourceRGAction.betaIncrement
    rw [coefficientRgSampledIntegratedAction, sourceRGAction_localPart_mk,
      infraredScale_succ, houtput, hcarry.localReadout_add hBn hκ hpρ (half_pos S.scale_pos)]
    change jetFlowLocalEncode ((W.normalize ζ).localReadout (s / 2)) +
      jetFlowLocalEncode (B.localReadout (s / 2)) -
      jetFlowLocalEncode (sourceRGPropagatedLocalPart H j) = _
    rw [hcarryReadout]
    abel
  obtain ⟨habs, he⟩ := signedLocalReadout_tsum_of_normAt term κ ρ (s / 2) hκ hρ
    (half_pos S.scale_pos) hterms
  simpa only [b, infraredScale_succ, hbeta, ← htermSum] using And.intro habs he

/-- On a prefix with the sampled tree shell bounds and finite-mass
compensated trim, the prescribed tree series gives both the
irrelevant class and signed beta at every index in the prefix. No
literal raw/sampled comparison enters this representation. The output
can use the matched member's smaller spatial and degree weights
(Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem sourceRG_sampledTreeRepresentation_of_shellControl
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (C : JetFlowConstants) (J : ℕ) {ε δ κ ρ : ℝ} (hδ : 0 ≤ δ)
    (hκle : κ ≤ C.κ) (hρ₀ : 0 ≤ ρ) (hρle : ρ ≤ C.ρ)
    (hflow : ReferencePlanarP115MarkedTreeFlow D C (sourceRGIntegration D g) H J ε δ)
    (hShell : ∀ j ≤ J, Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (g j)) C.κ (infraredScale D.shell j) C.c₁ C.cΓ)) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    (V.trim D.shell 0).normAt C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ) →
    ∀ j ≤ J, ConditionalRenormalizedTreesSampledRepresentationStatement D g H V κ ρ j := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro hinit j hj
  let G := sourceRGIntegration D g
  let V₀ := V.trim D.shell 0
  let I := sourceRGSampledIrrelevantTree D g H V j
  let s := infraredScale D.shell j
  let x := C.CLoc * ε + jetKernelTreePreabsorptionMajorant C ε δ j
  let K := jetKernelTreeInputFamily s (H.localCoefficients j) I
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hε := hδ.trans hflow.δε
  have hlocal : 0 ≤ C.CLoc * ε := by dsimp [JetFlowConstants.CLoc]; positivity
  have hmajor := jetKernelTreePreabsorptionMajorant_nonneg C ε δ hδ j
  have hx : 0 ≤ x := add_nonneg hlocal hmajor
  have hV₀ : V₀.IsIrrelevant := V.trim_isIrrelevant D.shell 0
  have hinit' : (∑' _ : Unit, V₀.normAt C.κ C.ρ (infraredScale D.shell 0)) ≤
      ENNReal.ofReal (3 * C.cS * δ) := by
    simpa only [tsum_fintype, Fintype.sum_unique] using hinit
  have he := referencePlanar_p115_signedTreeFlow_of_shellControl D C
    (fun k => sourceRGShellPairing D (g k)) H V₀ J ε δ hδ hflow hV₀ hinit'
    hShell j (hj.trans (Nat.le_succ _))
  have hseed : ∀ k, G.irrelevantFlow D.shell H V₀ k = G.irrelevantFlow D.shell H V k := by
    intro k
    induction k with
    | zero => exact hV₀.trim_eq D.shell 0
    | succ k ih => simp only [JetKernelIntegration.irrelevantFlow, ih]
  have hI : JetKernel.tsum I = G.irrelevantFlow D.shell H V j := he.trans (hseed j)
  have hm : (∑' i, (I i).normAt C.κ C.ρ s) ≤ ENNReal.ofReal
      (jetKernelTreePreabsorptionMajorant C ε δ j) :=
    jetKernelTreeSampledPositiveFamily_sum_normAt_le_preabsorption_of_trimBound
      C G D.shell H (fun _ : Unit => V₀) (fun _ => hV₀) J ε δ hδ
      hflow.δε hflow.εbound hinit' hflow.step hflow.norm hflow.reserve hflow.trim
      hflow.localBound hflow.small j (hj.trans (Nat.le_succ _))
  have hmFin := hm.trans_lt ENNReal.ofReal_lt_top
  have hK : (∑' i, (K i).normAt C.κ C.ρ s) ≤ ENNReal.ofReal x := by
    have h := jetKernelTreeInputFamily_sum_normAt_le_of_magnitude I C.κ C.ρ s ε hs hε
      (H.localCoefficients j) (hflow.localBound j hj)
    exact h.trans ((add_le_add le_rfl hm).trans_eq (ENNReal.ofReal_add hlocal hmajor).symm)
  have hsum : JetKernel.tsum K = sourceRGSampledSourceFreeInput D g H V j := by
    change JetKernel.tsum (jetKernelTreeInputFamily s (H.localCoefficients j) I) = _
    rw [jetKernelTreeInputFamily_tsum _ _ _ (jetKernelTree_coefficient_summable_all
      I C.κ C.ρ s hρ hs hmFin), hI]
    rfl
  have hIR : (G.irrelevantFlow D.shell H V j).FiniteAt C.κ C.ρ s := by
    rw [← hI]
    exact (JetKernel.tsum_normAt_le I C.κ C.ρ s).trans_lt hmFin
  have htrim : G.irrelevantFlow D.shell H V j =
      (coefficientRgSampledIntegratedKernel D g H V j).trim D.shell j := by
    cases j with
    | zero => rfl
    | succ k => exact G.irrelevantFlow_succ D.shell H V k
  have hsmall := hflow.small j hj
  have hζ := (hflow.norm j hj).trans
    (hflow.εbound.trans (C.epsilon_le.trans (min_le_left _ _)))
  obtain ⟨S⟩ := hShell j hj
  have hmMember : (∑' i, (I i).normAt κ ρ s) < ⊤ := by
    refine (ENNReal.tsum_le_tsum fun i => ?_).trans_lt hmFin
    refine ((I i).normAt_le_of_spatialWeight_le hs.le hκle).trans ?_
    unfold JetKernel.normAt
    refine ENNReal.tsum_le_tsum fun n => mul_le_mul_of_nonneg_right ?_ bot_le
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ₀ hρle _) (Real.rpow_nonneg hs.le _)
  refine ⟨⟨I, fun _ => rfl, hmMember, congrArg (Quotient.mk _) (hI.trans htrim)⟩, ?_⟩
  exact sourceRGSampledGeneratedBeta_hasSignedSum_of_inputFamily D g H V j
    C.κ_pos C.rho_ge_one hx S hζ (hflow.reserve j hj) hsmall K hK hsum hIR

end TiltedIsing.Impl.RG
