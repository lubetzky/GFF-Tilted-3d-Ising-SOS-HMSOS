-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowWeightedForcing
public import TiltedIsing.Impl.RG.CriticalFlowHistoryLine
public import TiltedIsing.Impl.RG.CriticalFlowReferenceTerminal
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2SampledRestriction
import TiltedIsing.Impl.RG.CoefficientRgSampledCompactReferenceBounds
import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceCommonSlope
import TiltedIsing.Impl.RG.CoefficientRgCriticalHistoryDirections
import Mathlib.Tactic

/-! # Two real histories at a fixed native endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal

private theorem packetFour_normAt_le_of_weights_le {p : Fin 2 → ℝ × ℝ}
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
theorem physicalPacketFour_realResidualTwoHistory
    (support : ℝ) (hsupport : 0 < support) (κmax : {x : ℝ // 0 < x}) :
    ∃ S e₀ C : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < C ∧
      ∃ κ ρ : ℝ, 0 < κ ∧ κ ≤ κmax.val ∧ 1 ≤ ρ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let D := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (V : JetKernel D.shell.p) (e δ : ℝ), 0 < e → e ≤ e₀ → 0 ≤ δ → δ ≤ e ^ 2 →
          (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
            κ ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
          CriticalSampledTwoHistoryBounds
            (fun H j => jetFlowLocalEncode (sourceSampledCausalCriticalBeta D V H j) -
              criticalSampledTerminalFlat D H j)
            (infraredScale (criticalHalfCutoff D).shell 0) e e δ C := by
  obtain ⟨S₀,e₀,A,hS₀,he₀,hA,κ₀,ρ₀,hκ₀,hκ₀max,hρ₀,hSize⟩ :=
    physicalPacketFour_weightedNonreferenceForcing support hsupport κmax
  obtain ⟨S₁,e₁,hS₁,he₁,κ₁,ρ₁,hκ₁,hκ₁max,hρ₁,hLine⟩ :=
    physicalPacketFour_nonreferenceHistoryLine_on_member support hsupport κmax
  obtain ⟨S₂,e₂,B,_,hS₂,he₂,hB,_,hVariation⟩ :=
    physicalPacketFour_referenceTerminalEstimates support hsupport
  obtain ⟨S₃,m,K,hS₃,hm,hK,hReference⟩ :=
    physicalPacketFour_referenceShellBounds_before_member support hsupport
  obtain ⟨rSlope,hrSlope,hSlope⟩ := coefficientRgComplexReferenceReadout_uniform_of_shellBounds K hK hm
  obtain ⟨rScalar,_,hrScalar,_,hScalar⟩ := coefficientRgReferenceScalarHistory_le_of_shellControl
    K hK hm (by norm_num : (0 : ℝ) < 1/96) le_rfl
  let c := criticalFlowHistoryDecayConstant
  have hc : 0 ≤ c := inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  let C := 4 * A * (1 + c) + B
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨min S₀ (min S₁ (min S₂ S₃)), min e₀ (min e₁ (min e₂ (min rSlope rScalar))), C,
    lt_min hS₀ (lt_min hS₁ (lt_min hS₂ hS₃)),
    lt_min he₀ (lt_min he₁ (lt_min he₂ (lt_min hrSlope hrScalar))), hC,
    max κ₀ κ₁, max ρ₀ ρ₁, hκ₀.trans_le (le_max_left _ _), max_le hκ₀max hκ₁max,
    hρ₀.trans (le_max_left _ _), ?_⟩
  intro W s b P hs i y D V e δ he her hδ hδe hV
  simp only [le_min_iff] at hs her
  obtain ⟨hs₀,hs₁,hs₂,hs₃⟩ := hs
  obtain ⟨he₀',he₁',he₂',heSlope,heScalar⟩ := her
  have hScale : 0 ≤ infraredScale D.shell 0 :=
    (div_pos D.shell.dStar.property (by positivity) : 0 < infraredScale D.shell 0).le
  have hV₀ := (packetFour_normAt_le_of_weights_le
    (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0) hScale
    (le_max_left κ₀ κ₁) (zero_le_one.trans hρ₀) (le_max_left ρ₀ ρ₁)).trans hV
  have hV₁ := (packetFour_normAt_le_of_weights_le
    (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0) hScale
    (le_max_right κ₀ κ₁) (zero_le_one.trans hρ₁) (le_max_right ρ₀ ρ₁)).trans hV
  let β (H : SourceCriticalHistory) (j : ℕ) := jetFlowLocalEncode (sourceSampledCausalCriticalBeta D V H j)
  obtain ⟨hLinear,hShell⟩ := hReference W s b P hs₃ i y
  refine criticalSampledResidual_twoHistory_of_complexBound D V β he he.le hδ hA.le hB.le
    ((hVariation W s b P hs₂ i y).1 e e he he₂' he.le) ?_ ?_ ?_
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
    exact (hSize W s b P hs₀ i y V e δ he he₀' hδ hδe hV₀ H hH j).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by rw [show infraredScale D.shell 0 = D.shell.dStar.val by simp [infraredScale]]
            nlinarith only [sq_nonneg e,mul_nonneg he.le D.shell.dStar.property.le]) hA.le)
        (pow_nonneg criticalTailRatio_pos.le _))
  · intro H H' _ _ hH hH' h₀ v hv j
    obtain ⟨_,hq,hl⟩ := coefficientRgComplexHistoryOfReal_direction_of_small he.le hH hH' h₀
    have hv' : 0 ≤ v := ENNReal.toReal_nonneg
    exact hLine W s b P hs₁ i y V e δ he he₁' hδ hδe hV₁
      (coefficientRgComplexHistoryOfReal H) (coefficientRgComplexHistoryOfReal H') v (c * v)
      hv' (mul_nonneg hc hv') (add_pos_of_pos_of_nonneg hv (mul_nonneg hc hv'))
      (coefficientRgComplexHistoryOfReal_inDomain_of_small he.le hH)
      (coefficientRgComplexHistoryOfReal_inDomain_of_small he.le hH') hq hl j

/-- The flat-reference value estimate restores the terminal flat part
of the real forcing. Its difference uses the already bounded real
second derivative on twice the activity interval (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
theorem physicalPacketFour_realTwoHistory_of_flatReference
    (support : ℝ) (hsupport : 0 < support) (κmax : {x : ℝ // 0 < x})
    (hFlat :
      ∃ S e₀ C : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < C ∧
        ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
          (P : VacuumPacketOneMember W support s b), s.val ≤ S →
          ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
            let D := physicalNativeShellChart (movingNativeChart (P.O i y))
            ∀ (t : ℝ), |t| ≤ e₀ → ∀ j : ℕ,
              |normalizedPureReferenceBeta D (fun _ => t) j| ≤
                C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)) :
    ∃ S e₀ C : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < C ∧
      ∃ κ ρ : ℝ, 0 < κ ∧ κ ≤ κmax.val ∧ 1 ≤ ρ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let D := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (V : JetKernel D.shell.p) (e δ : ℝ), 0 < e → e ≤ e₀ → 0 ≤ δ → δ ≤ e ^ 2 →
          (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
            κ ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
          SourceCausalCriticalTwoHistory D V e e δ C := by
  obtain ⟨Sr,er,A,hSr,her,hA,κ,ρ,hκ,hκmax,hρ,hResidual⟩ :=
    physicalPacketFour_realResidualTwoHistory support hsupport κmax
  obtain ⟨Sd,ed,_,M,hSd,hed,_,hM,hTerminal⟩ :=
    physicalPacketFour_referenceTerminalEstimates support hsupport
  obtain ⟨Sf,ef,Cs,hSf,hef,hCs,hFlat⟩ := hFlat
  let Cd := 5 * Cs + M
  have hCd : 0 ≤ Cd := by dsimp only [Cd]; positivity
  let C := A + max Cs (Cd * criticalFlowHistoryDecayConstant)
  have hC : 0 < C := add_pos hA (hCs.trans_le (le_max_left _ _))
  refine ⟨min Sr (min Sd Sf),min er (min ed (ef/2)),C,
    lt_min hSr (lt_min hSd hSf),lt_min her (lt_min hed (half_pos hef)),hC,
    κ,ρ,hκ,hκmax,hρ,?_⟩
  intro W s b P hs i y D V e δ he he₀ hδ hδe hV
  simp only [le_min_iff] at hs he₀
  obtain ⟨hsr,hsd,hsf⟩ := hs
  obtain ⟨heR,heD,heF⟩ := he₀
  have hFlatValue j t (ht : |t| ≤ 2 * e) :=
    hFlat W s b P hsf i y t (ht.trans (by linarith)) j
  have hDerivative j t (ht : |t| ≤ 2 * e) :=
    (hTerminal W s b P hsd i y).2 j t
      (ht.trans (mul_le_mul_of_nonneg_left heD (by norm_num)))
  have hFlatDiff := coefficientRgSampledFlatDifference_of_commonDerivatives
    (fun (_ : Unit) j q => normalizedPureReferenceBeta D (fun _ => q) j)
    hCs.le hM he (fun _ => hFlatValue) (fun _ => hDerivative) ()
  exact criticalSampledTwoHistory_of_residual_and_flatBounds D
    (fun H j => jetFlowLocalEncode (sourceSampledCausalCriticalBeta D V H j))
    he he.le hδ hA.le hCs.le hCd
    (fun t ht j => hFlatValue j t (ht.trans (by linarith))) hFlatDiff
    (hResidual W s b P hsr i y V e δ he heR hδ hδe hV)

end TiltedIsing.Impl.RG.Packet3
