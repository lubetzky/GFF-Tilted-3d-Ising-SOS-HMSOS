-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedEndpointPrefixBudget
public import TiltedIsing.Impl.RG.CoefficientRgSampledBrouwerMemberBounds
import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensationReality
import Mathlib.Tactic

/-! # The certified history at the sampled fixed-zero matching point -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- Choose the Brouwer displacement bound from the common forcing constant.
At a permitted scalar tuple the matching point carries a history with the
member's fixed radius. Its causal equation, initial readout and tree
representation all use the same compensated first-step kernel
(§5.4.3 [`sec:physical-matching`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem coefficientRgSampledBrouwerHistoryInputs_of_twoHistory_and_finiteReadouts
    (hBrouwer : BrouwerFixedPointInput) {C L : ℝ} (hC : 0 < C) (hL : 0 < L) :
    ∃ M a B η Cₘ : ℝ, 0 < M ∧ 0 < a ∧ 0 < B ∧ 0 < η ∧ 0 < Cₘ ∧
      (∀ d : ℝ, 0 < d → B * d ≤ η →
        d ≤ B * d ∧ a * (B * d) ≤ B * d ∧
        d + criticalFlowHistoryDecayConstant * (a * (B * d)) ≤ B * d) ∧
      ∀ (MP : CoefficientRgMatchedFlowParameters) {d r eCert : ℝ}
        (D : DressedSourceParameter MP.s₀.val MP.bStar → AdaptedInfraredCutoffData)
        (U : ∀ y, JetKernel (D y).shell.p),
      MP.s₀.val / 2 ≤ η → 0 < MP.κ → 0 < MP.ρ → MP.ρ ≤ eCert →
      B * d ≤ eCert → eCert ≤ r → eCert ≤ MP.ε → a * (B * d) ≤ MP.ρ → Cₘ ≤ MP.C →
      0 < d → d ≤ 1 → B * d ≤ η → M * d < MP.bStar * MP.s₀.val → MP.s₀.val ≤ 1 →
      (∀ y, (D y).shell.dStar = MP.s₀) → (∀ y, (U y).FiniteAt MP.κ MP.ρ MP.s₀.val) →
      (∀ y, (U y).PhysicalReal) →
      (∀ y, CriticalLocalCoefficientsReal ((U y).localReadout (MP.s₀.val / 2))) →
      ((Continuous fun y => (U y).symbol 1 (jetQuadraticLabels 0) 0) ∧
        (Continuous fun y => ((U y).localReadout MP.s₀.val |>.slope 0 0,
          (U y).localReadout MP.s₀.val |>.slope 0 1))) →
      (∀ y, MP.s₀.val⁻¹ * ‖(U y).symbol 1 (jetQuadraticLabels 0) 0‖ +
        ‖((U y).localReadout MP.s₀.val |>.slope 0 0, (U y).localReadout MP.s₀.val |>.slope 0 1)‖ ≤ d) →
      let t := fun y => ((U y).localReadout (MP.s₀.val / 2)).quartic.re
      let V := fun y => coefficientRgCompensatedInitialInteraction (U y) MP.s₀.val y.val
      let e := B * d
      let u := a * e
      (∀ y, |t y| ≤ d) → d < r →
      (∀ y, |t y| + criticalFlowHistoryDecayConstant * MP.ρ ≤ eCert) →
      (∀ y, (V y).PhysicalReal) →
      (∀ y (ε ρ : ℝ), 0 < ε → ε ≤ r → 0 ≤ ρ →
        CoefficientRgSampledTwoHistoryBounds
          (fun H j => jetFlowLocalEncode (sourceSampledCausalCriticalBeta (D y) (V y) H j))
          (MP.s₀.val / 2) ε ρ d C) →
      criticalTailConstant * (C * (d + eCert * (MP.ρ + MP.s₀.val / 2) + eCert ^ 2)) ≤ MP.ρ / 2 →
      criticalTailConstant * (C * (eCert + MP.s₀.val / 2 + d / eCert)) ≤ 1 / 2 →
      (∀ y (l : ℕ → ℝ) e', 0 ≤ e' → e' ≤ r → (∀ j, |l j| ≤ e') →
        ∀ j, |(criticalCausalNormalization (criticalCanonicalNormalizationJet (D y) l)).z (j + 1)| ≤
          L * e' ^ 2) →
      (∀ y H, SourceCriticalHistorySmall H eCert MP.ρ →
        let R := criticalCausalNormalization (criticalCanonicalNormalizationJet (D y) H.lambda)
        let Dh := criticalHalfCutoff (D y)
        let g := criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff (D y) 0) false)
          R.z R.Z false
        let P := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ)))
        ∀ j, ConditionalRenormalizedTreesSampledRepresentationStatement (D y) g P (V y) MP.κ MP.ρ j) →
      (∀ j,
        let restrict : DressedSourceParameter MP.s₀.val MP.bStar × CoefficientRgHistoryCoordinateBall u →
            DressedSourceParameter MP.s₀.val MP.bStar × (Fin (j + 1) → CoefficientRgHistoryEntry) :=
          fun p => (p.1, fun i => p.2.val i.val)
        ContinuousOn (fun p => sourceCriticalForcingCoordinate (jetFlowLocalEncode
          (sourceSampledCausalCriticalBeta (D p.1) (U p.1)
            (sourceCriticalHistoryOfCoordinates (t p.1) (coefficientRgExtendHistoryEntries p.2)) j)))
            (Set.range restrict)) →
      ∃ (y : DressedSourceParameter MP.s₀.val MP.bStar) (x : SourceCriticalCoordinates),
        physicalChartParameterNorm y.val ≤ M * d ∧
        CoefficientRgSampledMatchedHistoryInputs MP (D y) (V y) (t y) d d x ∧
        ∀ x', ‖x'‖ ≤ MP.ρ → SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates (t y) x') →
          SourceCriticalForwardStep (sourceSampledCausalCriticalBeta (D y) (V y))
            (sourceCriticalHistoryOfCoordinates (t y) x') → x' = x := by
  obtain ⟨a, B, η, M, ha, hB, hη, hM, hPrefixBudget, solve⟩ :=
    coefficientRgSampledEndpointMatch_withPrefixBudget_of_twoHistory_and_finiteReadouts hBrouwer hC
  obtain ⟨Cₘ, hCₘ, certify⟩ := coefficientRgSampledBrouwerMemberBounds_of_history hC hL
  refine ⟨M, a, B, η, Cₘ, hM, ha, hB, hη, hCₘ, hPrefixBudget, ?_⟩
  intro MP d r eCert D U hsη hκ hρ hρε heε hεr hCertMP huρ hCₘMP hd hd₁ hdη hmargin hs₁ hS hFinite
    hReal hFirstReal hFirstCont hFirstSmall t V e u ht htr hInit hV hTwo hMap hLip hScalar hTrees hRead
  have hε : 0 < eCert := (mul_pos hB hd).trans_le heε
  have hOuter (y) : infraredScale (D y).shell 0 = MP.s₀.val := by simp [infraredScale, hS y]
  have hHalf (y) : infraredScale (criticalHalfCutoff (D y)).shell 0 = MP.s₀.val / 2 := by
    rw [criticalHalfCutoff_scale, infraredScale_succ, hOuter]
  have hBeta (y) : sourceSampledCausalCriticalBeta (D y) (V y) = sourceSampledCausalCriticalBeta (D y) (U y) := by
    funext H j
    have hU : (U y).FiniteAt MP.κ MP.ρ (infraredScale (D y).shell 0) := hOuter y ▸ hFinite y
    have h := sourceSampledCausalCriticalBeta_compensated_eq (D y) (U y) hκ hρ hU y.val H j
    simpa only [hOuter y] using h
  have hUForce (y) := hTwo y e u (mul_pos hB hd) (heε.trans hεr) (mul_pos ha (mul_pos hB hd)).le
  simp only [hBeta] at hUForce
  obtain ⟨y, x, hy, hx, hxReal, _, hxForward, hxInitial⟩ := solve D U MP.s₀.property hsη hκ hρ hd
    hdη hmargin (fun y => congrArg Subtype.val (hS y)) hFinite hReal hFirstReal hFirstCont hFirstSmall
    ht (fun y => (hUForce y).1) (fun y => (hUForce y).2) hRead
  let H := sourceCriticalHistoryOfCoordinates (t y) x
  have hxBall : ‖x‖ ≤ MP.ρ := hx.trans huρ
  have hxSmall : SourceCriticalHistorySmall H eCert MP.ρ :=
    sourceCriticalHistorySmall_of_coordinates hρ.le hρε (hInit y) x hxBall
  let MPh := { MP with ε := eCert }
  have hdScale : (D y).shell.dStar.val ≤ 1 := (congrArg Subtype.val (hS y)).trans_le hs₁
  have hsHistory : CoefficientRgSampledMatchedHistoryInputs MPh (D y) (V y) (t y) d d x ∧
      ∀ x', ‖x'‖ ≤ MP.ρ → SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates (t y) x') →
        SourceCriticalForwardStep (sourceSampledCausalCriticalBeta (D y) (V y))
          (sourceCriticalHistoryOfCoordinates (t y) x') → x' = x := by
    apply certify MPh (D y) (V y) (hV y) x (t y) d d r hCₘMP hd.le le_rfl hd₁ (ht y)
      hdScale hε hεr hρ.le hρε (hInit y) ((ht y).trans_lt htr) hxBall hxReal hxForward
    · rw [hHalf]
      exact hxInitial
    · simpa only [hHalf] using hTwo y
    · simpa only [MPh, hHalf] using hMap
    · simpa only [MPh, hHalf] using hLip
    · exact hScalar y H.lambda
    · exact hTrees y H hxSmall
  obtain ⟨history, unique⟩ := hsHistory
  have hWide : SourceCriticalHistorySmall H MP.ε MP.ρ :=
    ⟨fun j => (hxSmall.1 j).trans hCertMP, hxSmall.2.1, hxSmall.2.2.1, hρε.trans hCertMP⟩
  exact ⟨y, x, hy, ⟨history.real, history.forward, history.initial, hWide, history.weighted,
    history.matchedWeighted, history.scalar, history.trees⟩, unique⟩

/-- Enlarging the endpoint and matching rate budgets preserves the same
certified solution. This allows the compensation norm to use its own
uniform multiplicative constant at the selected point (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem CoefficientRgSampledMatchedHistoryInputs.mono_rates
    {MP : CoefficientRgMatchedFlowParameters} {D : AdaptedInfraredCutoffData}
    {V : JetKernel D.shell.p} {t δ δ' d d' : ℝ} {x : SourceCriticalCoordinates}
    (h : CoefficientRgSampledMatchedHistoryInputs MP D V t δ d x)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ δ') (hd : 0 ≤ d) (hd' : d ≤ d') :
    CoefficientRgSampledMatchedHistoryInputs MP D V t δ' d' x := by
  let s := infraredScale D.shell 0
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hLin : δ + s * |t| + t ^ 2 ≤ δ' + s * |t| + t ^ 2 := by linarith
  obtain ⟨B, hB, hw⟩ := h.weighted
  obtain ⟨A, hA, hz⟩ := h.scalar
  refine ⟨h.real, h.forward, h.initial, h.small,
    ⟨B, hB, hw.trans (mul_le_mul_of_nonneg_left hLin hB.le)⟩,
    h.matchedWeighted.trans (mul_le_mul_of_nonneg_left hd' MP.C_pos.le),
    ⟨A, hA, fun j => (hz j).trans (min_le_min ?_ ?_)⟩, h.trees⟩
  · apply mul_le_mul_of_nonneg_left _ hA.le
    exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hLin) 2
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hd' 2) MP.C_pos.le

end TiltedIsing.Impl.RG
