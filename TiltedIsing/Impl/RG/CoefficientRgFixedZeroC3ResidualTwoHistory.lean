-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3ReferenceBounds
public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3WeightedForcing
public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3HistoryLine
import TiltedIsing.Impl.RG.CriticalFlowResizedTwoHistory
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2SampledRestriction
import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceCommonSlope
import TiltedIsing.Impl.RG.CoefficientRgCriticalHistoryDirections
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2SampledUniformReference
import Mathlib.Tactic

/-! # Two-history estimates for the residual on the full-scale C3 trial chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal

private theorem packetFour_resizedNormAt_le_of_weights_le {p : Fin 2 → ℝ × ℝ}
    (V : JetKernel p) {s κ κ' ρ ρ' : ℝ} (hs : 0 ≤ s)
    (hκ : κ ≤ κ') (hρ : 0 ≤ ρ) (hρ' : ρ ≤ ρ') :
    V.normAt κ ρ s ≤ V.normAt κ' ρ' s := by
  refine (V.normAt_le_of_spatialWeight_le (ρ := ρ) hs hκ).trans ?_
  unfold JetKernel.normAt
  apply ENNReal.tsum_le_tsum
  intro n
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ hρ' _) (Real.rpow_nonneg hs _))) le_rfl

/-- The real sampled force after subtracting its terminal flat-reference
value satisfies the weighted size and two-history estimates. The complex
Cauchy line keeps the original endpoint fixed and holds uniformly in
the terminal step (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
theorem physicalPacketFive_c3realResidualTwoHistory_on_member
    (support : ℝ) (hsupport : 0 < support) (κmax : {x : ℝ // 0 < x}) :
    ∃ S e₀ δ₀ C : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < δ₀ ∧ 0 < C ∧
      ∃ κ ρ : ℝ, 0 < κ ∧ κ ≤ κmax.val ∧ 1 ≤ ρ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : C3FirstStepMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let D := P.O i y
          ∀ (V : JetKernel D.shell.p) (e r δ : ℝ), 0 < e → e ≤ e₀ → 0 ≤ r →
          0 ≤ δ → δ ≤ δ₀ →
          (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
            κ ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
          CriticalSampledTwoHistoryBounds
            (fun H j => jetFlowLocalEncode (sourceSampledCausalCriticalBeta D V H j) -
              criticalSampledTerminalFlat D H j)
            (infraredScale (criticalHalfCutoff D).shell 0) e r δ C := by
  obtain ⟨S₀,e₀,δ₀,A,hS₀,he₀,hδ₀,hA,κ₀,ρ₀,hκ₀,hκ₀max,hρ₀,hSize⟩ :=
    physicalPacketFive_c3weightedNonreferenceForcing_on_member support hsupport κmax
  obtain ⟨S₁,e₁,δ₁,hS₁,he₁,hδ₁,κ₁,ρ₁,hκ₁,hκ₁max,hρ₁,hLine⟩ :=
    physicalPacketFive_c3nonreferenceHistoryLine_on_member support hsupport κmax
  obtain ⟨S₂,e₂,B,_,hS₂,he₂,hB,_,hVariation⟩ :=
    physicalPacketFive_c3ReferenceTerminalEstimates support hsupport
  obtain ⟨S₃,m,K,hS₃,hm,hK,hReference⟩ :=
    physicalPacketFive_c3ReferenceShellBounds_before_member support hsupport
  obtain ⟨rSlope,hrSlope,hSlope⟩ := coefficientRgComplexReferenceReadout_uniform_of_shellBounds K hK hm
  obtain ⟨rScalar,_,hrScalar,_,hScalar⟩ := coefficientRgReferenceScalarHistory_le_of_shellControl
    K hK hm (by norm_num : (0 : ℝ) < 1/96) le_rfl
  let c := criticalFlowHistoryDecayConstant
  have hc : 0 ≤ c := inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  let C := 4 * A * (1 + c) + B
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨min S₀ (min S₁ (min S₂ S₃)), min e₀ (min e₁ (min e₂ (min rSlope rScalar))), min δ₀ δ₁, C,
    lt_min hS₀ (lt_min hS₁ (lt_min hS₂ hS₃)),
    lt_min he₀ (lt_min he₁ (lt_min he₂ (lt_min hrSlope hrScalar))), lt_min hδ₀ hδ₁, hC,
    max κ₀ κ₁, max ρ₀ ρ₁, hκ₀.trans_le (le_max_left _ _), max_le hκ₀max hκ₁max,
    hρ₀.trans (le_max_left _ _), ?_⟩
  intro W s b P hs i y D V e r δ he her hr hδ hδe hV
  simp only [le_min_iff] at hs her
  obtain ⟨hs₀,hs₁,hs₂,hs₃⟩ := hs
  obtain ⟨he₀',he₁',he₂',heSlope,heScalar⟩ := her
  have hScale : 0 ≤ infraredScale D.shell 0 :=
    (div_pos D.shell.dStar.property (by positivity) : 0 < infraredScale D.shell 0).le
  have hV₀ := (packetFour_resizedNormAt_le_of_weights_le
    (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0) hScale
    (le_max_left κ₀ κ₁) (zero_le_one.trans hρ₀) (le_max_left ρ₀ ρ₁)).trans hV
  have hV₁ := (packetFour_resizedNormAt_le_of_weights_le
    (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0) hScale
    (le_max_right κ₀ κ₁) (zero_le_one.trans hρ₁) (le_max_right ρ₀ ρ₁)).trans hV
  let β (H : SourceCriticalHistory) (j : ℕ) := jetFlowLocalEncode (sourceSampledCausalCriticalBeta D V H j)
  obtain ⟨hLinear,hShell⟩ := hReference W s b P hs₃ i y
  refine criticalSampledResidual_twoHistory_of_complexBound D V β he hr hδ hA.le hB.le
    ((hVariation W s b P hs₂ i y).1 e r he he₂' hr) ?_ ?_ ?_
  · intro H _ hH j
    let l k : ℂ := H.lambda k
    have hl k : ‖l k‖ ≤ e := by
      simpa only [l,Complex.norm_real,Real.norm_eq_abs] using hH.1 k
    apply sourceSampledCausalCriticalBeta_eq_complex_add_reference_of_commonSlope D V H
      (hSlope D (criticalComplexPureHistory l) e he.le heSlope hLinear hl hShell).reference_slope
      _ j
    intro k hk
    have hz := (hScalar D l e he.le heScalar hLinear hl
      (fun z hz k => (hShell (fun _ => z) k hz).1.2) (k + 1)).2
    have h := norm_one_add_ge (x := criticalComplexScalarHistory D l (k + 1))
    change 1 + criticalComplexScalarHistory D l (k + 1) = 0 at hk
    rw [hk,norm_zero] at h
    linarith
  · intro H hH j
    exact (hSize W s b P hs₀ i y V e δ he he₀' hδ (hδe.trans (min_le_left _ _)) hV₀ H hH j).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by rw [show infraredScale D.shell 0 = D.shell.dStar.val by simp [infraredScale]]
            nlinarith only [sq_nonneg e,mul_nonneg he.le D.shell.dStar.property.le]) hA.le)
        (pow_nonneg criticalTailRatio_pos.le _))
  · intro H H' _ _ hH hH' h₀ v hv j
    obtain ⟨_,hq,hl⟩ := coefficientRgComplexHistoryOfReal_direction_of_small hr hH hH' h₀
    have hv' : 0 ≤ v := ENNReal.toReal_nonneg
    exact hLine W s b P hs₁ i y V e δ he he₁' hδ (hδe.trans (min_le_right _ _)) hV₁
      (coefficientRgComplexHistoryOfReal H) (coefficientRgComplexHistoryOfReal H') v (c * v)
      hv' (mul_nonneg hc hv') (add_pos_of_pos_of_nonneg hv (mul_nonneg hc hv'))
      (coefficientRgComplexHistoryOfReal_inDomain_of_small hr hH)
      (coefficientRgComplexHistoryOfReal_inDomain_of_small hr hH') hq hl j

end TiltedIsing.Impl.RG.Packet3
