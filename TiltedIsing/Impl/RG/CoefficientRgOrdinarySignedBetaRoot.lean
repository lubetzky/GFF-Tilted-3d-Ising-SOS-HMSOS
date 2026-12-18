-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesUniformStatements
public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryStepBudget
import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import TiltedIsing.Impl.RG.JetKernelTreeRootIdentification
import TiltedIsing.Impl.RG.JetKernelReadoutChart
import Mathlib.Tactic

/-! # Signed root readouts for the prescribed ordinary flow -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

private theorem signedLocalReadout_tsum_of_normAt {I : Type*} {p : Fin 2 → ℝ × ℝ}
    (K : I → JetKernel p) (κ ρ s : ℝ) (hκ : 0 < κ) (hρ : 1 ≤ ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤) :
    Summable (fun i => ‖jetFlowLocalEncode ((K i).localReadout s)‖) ∧
    (∑' i, jetFlowLocalEncode ((K i).localReadout s)) =
      jetFlowLocalEncode ((JetKernel.tsum K).localReadout s) := by
  let Q : JetKernelTreeNormParameters := ⟨κ, ρ, s, zero_lt_one.trans_le hρ, hs⟩
  let u (i : I) : JetKernelTreeFullSpace p Q := ⟨K i, (ENNReal.le_tsum i).trans_lt hK⟩
  have hu : Summable (fun i => ‖u i‖) := ENNReal.summable_toReal hK.ne
  obtain ⟨C, hC, hread⟩ := jetLocalReadout_norm_bound κ hκ
  let L₀ : JetKernelTreeFullSpace p Q →ₗ[ℂ] JetFlowLocalVector :=
    { toFun := fun V => jetFlowLocalEncode (V.val.localReadout s)
      map_add' := fun V W => by
        change jetFlowLocalEncode ((V.val.add W.val).localReadout s) = _
        rw [V.property.localReadout_add W.property hκ Q.rho_pos hs]
        rfl
      map_smul' := fun c V => V.val.localReadout_smul c s }
  let L : JetKernelTreeFullSpace p Q →L[ℂ] JetFlowLocalVector :=
    L₀.mkContinuous (C * ρ⁻¹ ^ 2) (by
      intro V
      have hbound := hread p V.val ρ s hρ hs V.property
      rw [← ENNReal.ofReal_toReal V.property.ne, ← ENNReal.ofReal_mul (by positivity)] at hbound
      have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound
      exact (jetFlowLocalEncode_norm_le_magnitude _).trans h)
  have hLu (v : JetKernelTreeFullSpace p Q) : L v = jetFlowLocalEncode (v.val.localReadout s) := rfl
  have hreadSum : Summable (fun i => ‖L (u i)‖) :=
    (hu.mul_left ‖L‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => L.le_opNorm (u i))
  refine ⟨by simpa only [hLu] using hreadSum, ?_⟩
  simpa only [hLu, jetKernelTreeFullSpace_tsum_val Q u hu] using (L.map_tsum hu.of_norm).symm

private theorem rawCarry_readout_eq_propagated
    {p : Fin 2 → ℝ × ℝ} (H : JetKernelPrescribedHistory) (j : ℕ) (U : JetKernel p)
    {κ ρ s : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s) (hU : U.FiniteAt κ ρ s) :
    let W := (JetKernel.localize p s (H.localCoefficients j)).add (sourceRGRemainder s U)
    jetFlowLocalEncode ((W.normalize (H.normalization j)).localReadout (s / 2)) =
      jetFlowLocalEncode (sourceRGPropagatedLocalPart H j) := by
  intro W
  let L := JetKernel.localize p s (H.localCoefficients j)
  let T := JetKernel.localize p s (U.localReadout s)
  have hL : L.FiniteAt κ ρ s := JetKernel.localize_finiteAt _ _ _ _ _
  have hT : T.FiniteAt κ ρ s := JetKernel.localize_finiteAt _ _ _ _ _
  have hT' : T.localReadout s = U.localReadout s := JetKernel.localReadout_localize _ _ hs.ne' _
  have hR : (sourceRGRemainder s U).FiniteAt κ ρ s := hU.add (hT.smul (-1)) hs.le
  have hRread : jetFlowLocalEncode ((sourceRGRemainder s U).localReadout s) = 0 := by
    change jetFlowLocalEncode ((U.add (T.smul (-1))).localReadout s) = 0
    rw [hU.localReadout_add (hT.smul _) hκ hρ hs]
    change jetFlowLocalEncode (U.localReadout s) + jetFlowLocalEncode ((T.smul (-1)).localReadout s) = 0
    rw [JetKernel.localReadout_smul, hT', neg_smul, one_smul, add_neg_cancel]
  have hW : jetFlowLocalEncode (W.localReadout s) = jetFlowLocalEncode (H.localCoefficients j) := by
    change jetFlowLocalEncode ((L.add (sourceRGRemainder s U)).localReadout s) = _
    rw [hL.localReadout_add hR hκ hρ hs, show L.localReadout s = H.localCoefficients j from
      JetKernel.localReadout_localize _ _ hs.ne' _]
    change jetFlowLocalEncode (H.localCoefficients j) +
      jetFlowLocalEncode ((sourceRGRemainder s U).localReadout s) = _
    rw [hRread, add_zero]
  have hν (w : Fin 2) : (W.localReadout (s / 2)).nu w = 2 * (W.localReadout s).nu w := by
    change W.symbol 1 (jetQuadraticLabels w) 0 / ((s / 2 : ℝ) : ℂ) =
      2 * (W.symbol 1 (jetQuadraticLabels w) 0 / (s : ℂ))
    push_cast
    ring
  have hν' (w : Fin 2) : (W.localReadout s).nu w = (H.localCoefficients j).nu w :=
    congrFun (congrArg Prod.fst hW) w
  have hv (w a : Fin 2) : (W.localReadout s).slope w a = (H.localCoefficients j).slope w a :=
    congrFun (congrFun (congrArg (fun l : JetFlowLocalVector => l.2.1) hW) w) a
  have hq := congrArg (fun l : JetFlowLocalVector => l.2.2) hW
  change (W.localReadout s).quartic = (H.localCoefficients j).quartic at hq
  rw [JetKernel.localReadout_normalize]
  apply Prod.ext
  · funext w
    change (H.normalization j)⁻¹ * (W.localReadout (s / 2)).nu w = _
    rw [hν, hν']
    change _ = (2 / H.normalization j) * (H.localCoefficients j).nu w
    ring
  · apply Prod.ext
    · funext w a
      change (H.normalization j)⁻¹ * (W.localReadout s).slope w a =
        (H.localCoefficients j).slope w a / H.normalization j
      rw [hv]
      ring
    · change (H.normalization j)⁻¹ ^ 2 * (W.localReadout s).quartic =
        (H.localCoefficients j).quartic / (H.normalization j) ^ 2
      rw [hq, inv_pow, div_eq_mul_inv, mul_comm]

/-- A normally summable family representing the literal raw input also gives
the absolutely summable signed beta readout at the corresponding shell.
The beta subtracts the normalized no-contraction term in the outgoing
field units, with its exact relevant factor (Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem sourceRG_generatedBeta_hasSignedSum_of_inputFamily
    {I : Type*} (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ c₁ cΓ x : ℝ} (hκ : 0 < κ) (hρ : 1 ≤ ρ) (hx : 0 ≤ x)
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (g j)) κ
      (infraredScale D.shell j) c₁ cΓ)
    (hζ : ‖H.normalization j - 1‖ ≤ 1 / 96)
    (hreserve : (2 * ‖H.normalization j‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hsmall : (c₁ / cΓ) * x ≤ 1)
    (hV : (sourceRGIntegratedKernel D g H V j).FiniteAt κ ρ (infraredScale D.shell j))
    (K : I → JetKernel D.shell.p)
    (hK : (∑' i, (K i).normAt κ ρ (infraredScale D.shell j)) ≤ ENNReal.ofReal x)
    (hsum : JetKernel.tsum K = sourceRGLiteralSourceFreeInput D g H V j) :
    let b := fun t => jetFlowLocalEncode
      ((jetKernelTreeContractedRootTerm (sourceRGIntegration D g) j K (H.normalization j) t).localReadout
        (infraredScale D.shell (j + 1)))
    Summable (fun t => ‖b t‖) ∧ (∑' t, b t) = jetFlowLocalEncode (sourceRGGeneratedBeta D g H V j) := by
  intro b
  let s := infraredScale D.shell j
  let G := sourceRGIntegration D g
  let ζ := H.normalization j
  let W := sourceRGLiteralSourceFreeInput D g H V j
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
    change (sourceRGLiteralSourceFreeInput D g H V j).normAt κ ρ s ≤ _
    rw [← hsum]
    exact (JetKernel.tsum_normAt_le K κ ρ s).trans hK
  have hcarry : (W.normalize ζ).FiniteAt κ ρ (s / 2) :=
    (W.rawCarry_normAt_halve_le hκ.le hpρ.le S.scale_pos ζ hζ).trans_lt
      (ENNReal.mul_lt_top (by norm_num) (hWn.trans_lt ENNReal.ofReal_lt_top))
  have hraw : sourceRGIntegratedKernel D g H V (j + 1) = (W.normalize ζ).add B := by
    rw [sourceRGLiteralIntegratedKernel_succ]
    apply JetKernel.ext_value
    funext n a u
    change ζ⁻¹ ^ (n / 2) * ((W.value n a u + (G.selfPart j W).value n a u) +
      (G.branchingPart j W).value n a u) =
      ζ⁻¹ ^ (n / 2) * W.value n a u + (ζ⁻¹ ^ (n / 2) * (G.selfPart j W).value n a u +
        ζ⁻¹ ^ (n / 2) * (G.branchingPart j W).value n a u)
    ring
  have hout : jetFlowLocalEncode (sourceRGGeneratedBeta D g H V j) =
      jetFlowLocalEncode (B.localReadout (s / 2)) := by
    unfold sourceRGGeneratedBeta SourceRGAction.betaIncrement
    rw [sourceRGIntegratedAction, sourceRGAction_localPart_mk, infraredScale_succ, hraw,
      hcarry.localReadout_add hBn hκ hpρ (half_pos S.scale_pos)]
    change jetFlowLocalEncode ((W.normalize ζ).localReadout (s / 2)) +
      jetFlowLocalEncode (B.localReadout (s / 2)) -
      jetFlowLocalEncode (sourceRGPropagatedLocalPart H j) = _
    have heq : jetFlowLocalEncode ((W.normalize ζ).localReadout (s / 2)) =
        jetFlowLocalEncode (sourceRGPropagatedLocalPart H j) :=
      rawCarry_readout_eq_propagated H j _ hκ hpρ S.scale_pos hV
    rw [heq]
    abel
  obtain ⟨habs, h_eq⟩ := signedLocalReadout_tsum_of_normAt term κ ρ (s / 2) hκ hρ
    (half_pos S.scale_pos) hterms
  change Summable (fun t => ‖jetFlowLocalEncode ((term t).localReadout (infraredScale D.shell (j + 1)))‖) ∧ _
  simp only [b, infraredScale_succ, ← show s = infraredScale D.shell j from rfl]
  rw [htermSum] at h_eq
  exact ⟨habs, h_eq.trans hout.symm⟩

end TiltedIsing.Impl.RG
