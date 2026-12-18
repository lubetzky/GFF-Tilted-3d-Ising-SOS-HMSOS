-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.GMT17Proposition10
public import TiltedIsing.Impl.RG.CriticalFlowResizedReference
public import TiltedIsing.Impl.RG.CriticalFlowResizedWeightedForcing
public import TiltedIsing.Impl.RG.CriticalFlowResizedHistoryLine
public import TiltedIsing.Impl.RG.CriticalFlowBackwardTails
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2SampledRestriction
import TiltedIsing.Impl.RG.CoefficientRgSampledCompactReferenceBounds
import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceCommonSlope
import TiltedIsing.Impl.RG.CoefficientRgCriticalHistoryDirections
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2SampledUniformReference
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2FlatDerivatives
import Mathlib.Tactic

/-! # Reference ratios and the real two-history estimates after resizing -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 TiltedIsing.Impl.Reference.GMT17Printed
open scoped ENNReal

/-- The native normalized reference beta varies along histories with
terminal flattening, and the flat part has a uniformly bounded second
derivative. A flat value estimate is used separately when estimating the
real flat difference (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
theorem physicalPacketFour_referenceTerminalEstimates_on_resizes
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S r B M : ℝ, 0 < S ∧ 0 < r ∧ 0 < B ∧ 0 ≤ M ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let base := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ base.shell.dStar.val),
          let D := criticalResizeCutoff base cut hcut
          (∀ e ρ : ℝ, 0 < e → e ≤ r → 0 ≤ ρ →
            let R (H : SourceCriticalHistory) j :=
              normalizedPureReferenceBeta D H.lambda j -
                normalizedPureReferenceBeta D (fun _ => H.lambda j) j
            (∀ H, SourceCriticalHistorySmall H e ρ → ∀ j,
              criticalFlowHistoryWeight j * |R H j| ≤ B * e * ρ) ∧
            ∀ H H', SourceCriticalHistorySmall H e ρ → SourceCriticalHistorySmall H' e ρ →
              H.lambda 0 = H'.lambda 0 → ∀ j,
              criticalFlowHistoryWeight j * |R H' j - R H j| ≤
                B * e * (sourceCriticalHistoryDistance H H').toReal) ∧
          ∀ (j : ℕ) (t : ℝ), |t| ≤ 2 * r →
            let f := fun u => normalizedPureReferenceBeta D (fun _ => u) j
            DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧ |deriv (deriv f) t| ≤ M := by
  obtain ⟨S,m,K,hS,hm,hK,hMember⟩ := packetFour_referenceShellBounds_on_resizes support hsupport
  obtain ⟨rβ,B,hrβ,hB,hVariation⟩ := normalizedPureReferenceBeta_terminalVariation_of_shellBounds K hK hm
  obtain ⟨r₀,M,hr₀,hM,hFlat⟩ := normalizedPureReferenceBeta_flat_secondDerivative_of_shellBounds K hK hm
  refine ⟨S,min rβ r₀,B,M,hS,lt_min hrβ hr₀,hB,hM,?_⟩
  intro W s b P hs i y base cut hcut D
  obtain ⟨hLinear,hShell⟩ := hMember W s b P hs i y cut hcut
  exact ⟨fun e ρ he her hρ => hVariation D hLinear hShell e ρ he (her.trans (min_le_left _ _)) hρ,
    fun j t ht => hFlat D hLinear hShell j t
      (ht.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)))⟩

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
theorem physicalPacketFour_realResidualTwoHistory_on_resizes
    (support : ℝ) (hsupport : 0 < support) (κmax : {x : ℝ // 0 < x}) :
    ∃ S e₀ C : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < C ∧
      ∃ κ ρ : ℝ, 0 < κ ∧ κ ≤ κmax.val ∧ 1 ≤ ρ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let base := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ base.shell.dStar.val),
          let D := criticalResizeCutoff base cut hcut
          ∀ (V : JetKernel D.shell.p) (e δ : ℝ), 0 < e → e ≤ e₀ → 0 ≤ δ → δ ≤ e ^ 2 →
          (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
            κ ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
          CriticalSampledTwoHistoryBounds
            (fun H j => jetFlowLocalEncode (sourceSampledCausalCriticalBeta D V H j) -
              criticalSampledTerminalFlat D H j)
            (infraredScale (criticalHalfCutoff D).shell 0) e e δ C := by
  obtain ⟨S₀,e₀,A,hS₀,he₀,hA,κ₀,ρ₀,hκ₀,hκ₀max,hρ₀,hSize⟩ :=
    physicalPacketFour_weightedNonreferenceForcing_on_resizes support hsupport κmax
  obtain ⟨S₁,e₁,hS₁,he₁,κ₁,ρ₁,hκ₁,hκ₁max,hρ₁,hLine⟩ :=
    physicalPacketFour_nonreferenceHistoryLine_on_resizes support hsupport κmax
  obtain ⟨S₂,e₂,B,_,hS₂,he₂,hB,_,hVariation⟩ :=
    physicalPacketFour_referenceTerminalEstimates_on_resizes support hsupport
  obtain ⟨S₃,m,K,hS₃,hm,hK,hReference⟩ :=
    packetFour_referenceShellBounds_on_resizes support hsupport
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
  intro W s b P hs i y base cut hcut D V e δ he her hδ hδe hV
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
  obtain ⟨hLinear,hShell⟩ := hReference W s b P hs₃ i y cut hcut
  refine criticalSampledResidual_twoHistory_of_complexBound D V β he he.le hδ hA.le hB.le
    ((hVariation W s b P hs₂ i y cut hcut).1 e e he he₂' he.le) ?_ ?_ ?_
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
    exact (hSize W s b P hs₀ i y cut hcut V e δ he he₀' hδ hδe hV₀ H hH j).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by rw [show infraredScale D.shell 0 = D.shell.dStar.val by simp [infraredScale]]
            nlinarith only [sq_nonneg e,mul_nonneg he.le D.shell.dStar.property.le]) hA.le)
        (pow_nonneg criticalTailRatio_pos.le _))
  · intro H H' _ _ hH hH' h₀ v hv j
    obtain ⟨_,hq,hl⟩ := coefficientRgComplexHistoryOfReal_direction_of_small he.le hH hH' h₀
    have hv' : 0 ≤ v := ENNReal.toReal_nonneg
    exact hLine W s b P hs₁ i y cut hcut V e δ he he₁' hδ hδe hV₁
      (coefficientRgComplexHistoryOfReal H) (coefficientRgComplexHistoryOfReal H') v (c * v)
      hv' (mul_nonneg hc hv') (add_pos_of_pos_of_nonneg hv (mul_nonneg hc hv'))
      (coefficientRgComplexHistoryOfReal_inDomain_of_small he.le hH)
      (coefficientRgComplexHistoryOfReal_inDomain_of_small he.le hH') hq hl j

/-- The flat-reference value estimate restores the terminal flat part
of the real forcing. Its difference uses the already bounded real
second derivative on twice the activity interval (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
theorem physicalPacketFour_realTwoHistory_on_resizes_of_proposition10
    (E : InfraredShellData) (support : ℝ) (hsupport : 0 < support)
    (κmax : {x : ℝ // 0 < x}) (hPrinted : GMT17Proposition10Input) :
    ∃ S e₀ C : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < C ∧
      ∃ κ ρ : ℝ, 0 < κ ∧ κ ≤ κmax.val ∧ 1 ≤ ρ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let base := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ base.shell.dStar.val),
          let D := criticalResizeCutoff base cut hcut
          ∀ (V : JetKernel D.shell.p) (e δ : ℝ), 0 < e → e ≤ e₀ → 0 ≤ δ → δ ≤ e ^ 2 →
          (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
            κ ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
          SourceCausalCriticalTwoHistory D V e e δ C := by
  obtain ⟨Sr,er,A,hSr,her,hA,κ,ρ,hκ,hκmax,hρ,hResidual⟩ :=
    physicalPacketFour_realResidualTwoHistory_on_resizes support hsupport κmax
  obtain ⟨Sd,ed,_,M,hSd,hed,_,hM,hTerminal⟩ :=
    physicalPacketFour_referenceTerminalEstimates_on_resizes support hsupport
  obtain ⟨Sf,ef,Cs,hSf,hef,hCs,hFlat⟩ :=
    physicalPacketFour_flatReferenceCancellation_on_resizes_of_proposition10 E support hsupport hPrinted
  let Cd := 5 * Cs + M
  have hCd : 0 ≤ Cd := by dsimp only [Cd]; positivity
  let C := A + max Cs (Cd * criticalFlowHistoryDecayConstant)
  have hC : 0 < C := add_pos hA (hCs.trans_le (le_max_left _ _))
  refine ⟨min Sr (min Sd Sf),min er (min ed (ef/2)),C,
    lt_min hSr (lt_min hSd hSf),lt_min her (lt_min hed (half_pos hef)),hC,
    κ,ρ,hκ,hκmax,hρ,?_⟩
  intro W s b P hs i y base cut hcut D V e δ he he₀ hδ hδe hV
  simp only [le_min_iff] at hs he₀
  obtain ⟨hsr,hsd,hsf⟩ := hs
  obtain ⟨heR,heD,heF⟩ := he₀
  have hFlatValue (j : ℕ) (t : ℝ) (ht : |t| ≤ 2 * e) :
      |normalizedPureReferenceBeta D (fun _ => t) j| ≤
        Cs * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) :=
    (hFlat W s b P hsf i y cut hcut t (ht.trans (by linarith)) j).trans_eq
      (congrArg (Cs * |t| ^ 2 * ·)
        ((Real.rpow_natCast _ _).symm.trans (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm))
  have hDerivative j t (ht : |t| ≤ 2 * e) :=
    (hTerminal W s b P hsd i y cut hcut).2 j t
      (ht.trans (mul_le_mul_of_nonneg_left heD (by norm_num)))
  have hFlatDiff := coefficientRgSampledFlatDifference_of_commonDerivatives
    (fun (_ : Unit) j q => normalizedPureReferenceBeta D (fun _ => q) j)
    hCs.le hM he (fun _ => hFlatValue) (fun _ => hDerivative) ()
  exact criticalSampledTwoHistory_of_residual_and_flatBounds D
    (fun H j => jetFlowLocalEncode (sourceSampledCausalCriticalBeta D V H j))
    he he.le hδ hA.le hCs.le hCd
    (fun t ht j => hFlatValue j t (ht.trans (by linarith))) hFlatDiff
    (hResidual W s b P hsr i y cut hcut V e δ he heR hδ hδe hV)

end TiltedIsing.Impl.RG.Packet3
