-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8ExplicitComparisonCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartS8Matched
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8ColdSeed
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportNativeInitialTrim
import TiltedIsing.Impl.RG.CriticalFlowNativeReference
import TiltedIsing.Impl.RG.CriticalFlowNativeRunningShellCaps
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartS8Action
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartS8InitialBounds
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped ENNReal Topology

local instance stoppedSelectedReserveMatchOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Use the native reference theorem on the quartic coordinates of the
selected causal flow. Its uniform decay bounds pay the reference smallness
condition at the critical-history exponent. -/
private theorem complexReferenceRatio_eq_of_selectedReferenceCap
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (hScale : S.s.val ≤ (criticalReference_admissible_on_packetOneMember
      S.support.val S.support.property).choose) :
    ∃ e : ℝ, 0 < e ∧
    ∀ {Nseed : ℕ} {β : ℝ} (p : S8SelectorPoint S Nseed β)
      {κ ρ C : ℝ} (M : CoefficientRgSampledMatchedBulkFlowOutput
        (physicalNativeShellChart (movingNativeChart (S.P.O p.i p.y))) κ ρ),
    M.FlowIsCausal → M.UniformBounds C criticalHistoryExponent →
    (2 + criticalFlowHistoryDecayConstant) * (C * M.dBeta) ≤ e →
    let D := physicalNativeShellChart (movingNativeChart (S.P.O p.i p.y))
    let H := M.flow.history
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    ∀ j, criticalComplexScalarHistory D (fun k => (H.lambda k : ℂ)) j = (R.z j : ℂ) := by
  obtain ⟨e, _, _, he, _, hRef⟩ :=
    (criticalReference_admissible_on_packetOneMember S.support.val S.support.property).choose_spec
  refine ⟨e, he, ?_⟩
  intro Nseed β p κ ρ C M hCausal hBounds hSmall D H R j
  obtain ⟨t, x, _, _, _, hHistory, _, _, _, _, _⟩ := hCausal
  have hInitial : H.lambda 0 = t := by
    change M.flow.history.lambda 0 = t
    rw [hHistory]
    exact criticalHistoryQuartic_zero t x.2.2
  have hCold (k : ℕ) :
      |H.lambda (k + 1) - H.lambda k| + |H.lambda k - M.flow.lambdaLimit| ≤
        C * M.dBeta * criticalTailRatio ^ k := by
    have hk := hBounds.2.1 k
    have hq : 0 ≤ criticalFlowQuadraticCoefficientNorm (H.q k) := by
      unfold criticalFlowQuadraticCoefficientNorm
      positivity
    change criticalFlowQuadraticCoefficientNorm (H.q k) +
      |H.lambda (k + 1) - H.lambda k| + |H.lambda k - M.flow.lambdaLimit| ≤
        C * M.dBeta * criticalTailRatio ^ k at hk
    linarith only [hk, hq]
  have hx : ‖x.2.2‖ ≤ C * M.dBeta := by
    apply lp.norm_le_of_forall_le' _
    intro k
    have hk := hCold k
    have hInc : criticalTailRatio ^ k * |x.2.2 k| = |H.lambda (k + 1) - H.lambda k| := by
      change _ = |M.flow.history.lambda (k + 1) - M.flow.history.lambda k|
      rw [hHistory]
      change _ = |criticalHistoryQuartic t x.2.2 (k + 1) - criticalHistoryQuartic t x.2.2 k|
      rw [criticalHistoryQuartic_step, criticalHistoryIncrement, abs_mul,
        abs_of_nonneg (pow_nonneg criticalTailRatio_pos.le k)]
    rw [Real.norm_eq_abs]
    apply le_of_mul_le_mul_left _ (pow_pos criticalTailRatio_pos k)
    calc
      _ = |H.lambda (k + 1) - H.lambda k| := hInc
      _ ≤ (C * M.dBeta) * criticalTailRatio ^ k :=
        le_trans (le_add_of_nonneg_right (abs_nonneg _)) hk
      _ = _ := mul_comm _ _
  have ht : |t| ≤ 2 * (C * M.dBeta) := by
    have h₀ := hCold 0
    rw [hInitial, pow_zero, mul_one] at h₀
    have hLimit := hBounds.2.2.1
    calc
      |t| ≤ |t - M.flow.lambdaLimit| + |M.flow.lambdaLimit| := by
        simpa only [sub_add_cancel] using abs_add_le (t - M.flow.lambdaLimit) M.flow.lambdaLimit
      _ ≤ _ := by linarith only [h₀, hLimit, abs_nonneg (H.lambda 1 - t)]
  have hGeom : 0 ≤ criticalFlowHistoryDecayConstant := by
    change 0 ≤ (1 - criticalTailRatio)⁻¹
    exact inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  have hQuartic : |t| + criticalFlowHistoryDecayConstant * ‖x.2.2‖ ≤ e := by
    calc
      _ ≤ 2 * (C * M.dBeta) + criticalFlowHistoryDecayConstant * (C * M.dBeta) :=
        add_le_add ht (mul_le_mul_of_nonneg_left hx hGeom)
      _ = (2 + criticalFlowHistoryDecayConstant) * (C * M.dBeta) := by ring
      _ ≤ e := hSmall
  change criticalComplexScalarHistory D (fun k => (M.flow.history.lambda k : ℂ)) j =
    ((criticalCausalNormalization (criticalCanonicalNormalizationJet D M.flow.history.lambda)).z j : ℂ)
  rw [hHistory]
  exact ((hRef W S.s S.b S.P hScale p.i p.y t e x he le_rfl hQuartic).1 j).1

/-- At a selected S-8 point, the ordinary seed, trim and primitive shells
suffice for the trajectory match. Both the original-action comparison and
the reference ratio identification apply to the same causal flow. -/
private theorem exists_matchedNativeTrajectory_of_selectedReferenceCap
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (hScale : S.s.val ≤ (criticalReference_admissible_on_packetOneMember
      S.support.val S.support.property).choose)
    (C : JetFlowConstants) (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C) :
    ∃ eRef eAct : ℝ, 0 < eRef ∧ 0 < eAct ∧
    ∀ {Nseed : ℕ} {β : ℝ} (p : S8SelectorPoint S Nseed β) (hw : p.Marked)
      (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert
        (S.P.K p.i) S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
          ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
      {κ ρ B : ℝ} (M : CoefficientRgSampledMatchedBulkFlowOutput
        (physicalNativeShellChart (movingNativeChart (S.P.O p.i p.y))) κ ρ),
    M.initialInteraction = p.kernel hw → (p.kernel hw).PhysicalReal →
    M.FlowIsCausal → M.UniformBounds B criticalHistoryExponent → 0 ≤ B →
    (2 + criticalFlowHistoryDecayConstant) * (B * M.dBeta) ≤ eRef →
    B * M.dBeta ^ 2 < 1/96 →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ eAct → B * M.dBeta ^ 2 ≤ eAct → 2 * B * M.dBeta ≤ eAct →
    let V := p.kernel hw
    let D := physicalNativeShellChart (movingNativeChart (S.P.O p.i p.y))
    let s := infraredScale D.shell
    let θ := Real.sqrt 2 * C.κ
    V.normAt θ C.ρ (s 0) ≤ ENNReal.ofReal eAct →
    (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt C.κ C.ρ (s 0) ≤
      ENNReal.ofReal (3*C.cS*δ) →
    (∀ k, SourceRGShellBounds D k C.κ C.c₁ C.cΓ (M.normalizedShells k)) →
    SourceRGShellBounds D 0 θ C.c₁ C.cΓ (M.normalizedShells 0) →
    ∃ c : SourceCriticalCoordinates,
      let T := p.toNativeTrajectory hm c
      T.IsMatched ∧ T.compensated = M.initialInteraction ∧
        T.history = M.flow.history ∧ T.normalization.Z = M.referenceNormalization ∧
        T.shells = M.normalizedShells ∧ T.prescription = M.prescribedHistory := by
  obtain ⟨eRef, hRef, hScalar⟩ := complexReferenceRatio_eq_of_selectedReferenceCap S hScale
  obtain ⟨eAct, hAct, hAction⟩ :=
    Packet8NativeTrajectoryAt.nativeAction_eq_sampled_of_causalMatch_and_budgets C hC
  refine ⟨eRef, eAct, hRef, hAct, ?_⟩
  intro Nseed β p hw hm κ ρ B M hV hReal hCausal hBounds hB hSmall hRatio
    δ hδ hδAct hRatioAct hLocal V D s θ hOrd hTrim hShell hShell₀
  have hRatioEq := fun j => hScalar p M hCausal hBounds hSmall j
  apply p.exists_matchedNativeTrajectory_of_causalMatch_and_action hw hm M hV hReal hCausal
    hBounds hRatio hRatioEq
  obtain ⟨c, hComp, hHist, hZ, hSh, hPresc⟩ :=
    p.exists_toNativeTrajectory_of_causalMatch hm M hw hV hCausal
  let T := p.toNativeTrajectory hm c
  have hTV : T.compensated = V := hComp.trans hV
  have hTR (j : ℕ) : criticalComplexScalarHistory T.native (fun k => (T.history.lambda k : ℂ)) j =
      (T.normalization.z j : ℂ) := by
    unfold Packet8NativeTrajectoryAt.normalization
    rw [hHist]
    exact hRatioEq j
  have hOrd' : T.compensated.normAt θ C.ρ (s 0) ≤ ENNReal.ofReal eAct := hTV.symm ▸ hOrd
  have hTrim' : (@JetKernel.trim (jetF54SamplingKernel D) _ T.compensated D.shell 0).normAt
      C.κ C.ρ (s 0) ≤ ENNReal.ofReal (3*C.cS*δ) := hTV.symm ▸ hTrim
  have hSh' k : SourceRGShellBounds D k C.κ C.c₁ C.cΓ (T.shells k) := by
    rw [show T.shells = _ from hSh]
    exact hShell k
  have hSh₀' : SourceRGShellBounds D 0 θ C.c₁ C.cΓ (T.shells 0) := by
    rw [show T.shells = _ from hSh]
    exact hShell₀
  have hEq := hAction T M hComp hHist hZ hCausal (hTV.symm ▸ hReal) hB
    (by norm_num [criticalHistoryExponent]) hBounds hTR
    eAct δ hδ hδAct le_rfl hRatioAct hLocal hOrd' hTrim' hSh' hSh₀'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hSampled⟩ := hCausal
  intro j
  change Quotient.mk (sourceRGActionSetoid D j)
    (PhysicalT2BulkHistory.normalized (movingNativeChart T.outer) V j) = M.flow.action.action j
  calc
    _ = Quotient.mk (sourceRGActionSetoid D j)
        (PhysicalT2BulkHistory.normalized (movingNativeChart T.outer) T.compensated j) :=
      congrArg (fun V => Quotient.mk (sourceRGActionSetoid D j)
        (PhysicalT2BulkHistory.normalized (movingNativeChart T.outer) V j)) hTV.symm
    _ = coefficientRgSampledIntegratedAction D T.shells T.prescription T.compensated j := hEq j
    _ = _ := by rw [show T.shells = _ from hSh, show T.prescription = _ from hPresc,
      show T.compensated = _ from hComp]; exact (hSampled j).symm

/-- The stopped preflight matches the selected native trajectory using its
ordinary cold seed and primitive shell caps. The match and the sampled
shell estimates are at the same calculus constants. -/
theorem s8Stopped_matchedTrajectory_of_selectedSampledReserve
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {pressure : {v : ℝ // 0 < v}} (hG : S8SelectedReceiverGuards S pressure)
    {hL : FreeLiquidLawExistenceInput} {hP : HoneycombTorusParitySignInput} {lo : ℝ} {hlo : 0 < lo}
    (hCap : S8SelectedStoppedPreflightLegacy S hL hP lo hlo)
    {I : ℝ} (C : JetFlowConstants) (hSampled : S8SelectedStoppedSampledReserveAt S lo I C)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ K cPlanar Etrim : ℝ, 0 < K ∧ 0 < cPlanar ∧ 0 < Etrim ∧ C.κ ≤ S.κ.val ∧
      C.κ ≤ K ∧ 2 * C.ρ ≤ S.ρ ∧ @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C ∧
      lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar ≤ C.cΓ ∧
      50 * Real.sqrt (lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar) ≤ C.ρ ∧
    ∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β) (hw : p.Marked),
    let d := coefficientRgMovingScale S.Cd S.cd β
    ∃ (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert
      (S.P.K p.i) S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤ ENNReal.ofReal d),
    let D := physicalNativeShellChart (movingNativeChart (S.P.O p.i p.y))
    ∀ {κ ρ : ℝ} (flow : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ),
    flow.initialInteraction = p.kernel hw → (p.kernel hw).PhysicalReal → flow.FlowIsCausal →
    flow.UniformBounds B criticalHistoryExponent → flow.dBeta ≤ d → ‖p.y.val‖ ≤ S.Y * d →
    ∃ c : SourceCriticalCoordinates, let T := p.toNativeTrajectory hm c
      T.IsMatched ∧ T.compensated = p.kernel hw ∧ T.history = flow.flow.history ∧
      T.normalization.Z = flow.referenceNormalization ∧ T.shells = flow.normalizedShells ∧
      T.prescription = flow.prescribedHistory ∧
      (@JetKernel.trim (jetF54SamplingKernel D) _ T.compensated D.shell 0).normAt C.κ C.ρ
        (infraredScale D.shell 0) ≤ ENNReal.ofReal (Etrim * d) ∧
      (∀ j, |T.normalization.z j| ≤ 1 / 192) ∧
      ∀ j, SourceRGShellBounds D j K C.c₁ cPlanar (T.shells j) ∧
        SourceRGShellBounds D j (Real.sqrt 2 * C.κ) C.c₁ C.cΓ (T.shells j) ∧
        SourceRGShellBounds D j C.κ C.c₁ C.cΓ (T.shells j) := by
  obtain ⟨cap, ε, K, cPlanar, _, _, hε, hκ, hρ, hK, hCalc, hPlanar, hCost, hDegree, hShell⟩ :=
    hSampled
  obtain ⟨eRef, eAct, hRef, hAct, hMatch⟩ :=
    exists_matchedNativeTrajectory_of_selectedReferenceCap S hCap.reference C hCalc
  obtain ⟨Bseed, hBseed, hCold⟩ :=
    s8Stopped_compensatedSeed_of_stoppedPreflight hCap C hκ hρ hG.scale_le_one
  have hSqrtLower : 1 ≤ Real.sqrt (2 : ℝ) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hNarrow : C.κ ≤ K := (le_mul_of_one_le_left C.κ_pos.le hSqrtLower).trans hK
  have hGram : cPlanar ≤ C.cΓ := (show cPlanar ≤ lastMode_physicalShellGramCost
    S.H.val I lo C.c₁ cPlanar from le_max_left ..).trans hCost
  have hTrimPos : 0 < C.cR := zero_lt_one.trans_le (@JetFlowCalculusBounds.cR_ge_one lastMode_commonF54SamplingKernel C hCalc)
  let Etrim := C.cR * Bseed
  let L := Etrim / (3 * C.cS)
  have hEtrim : 0 < Etrim := mul_pos hTrimPos hBseed
  have hL : 0 < L := div_pos hEtrim (by positivity [C.cS_pos])
  refine ⟨K, cPlanar, Etrim, C.κ_pos.trans_le hNarrow, hPlanar, hEtrim, hκ, hNarrow,
    hρ, hCalc, hCost, hDegree, ?_⟩
  have hDecay := firstBulkRate_tendsto_zero S.Cd S.cd S.cd.property
  change Tendsto (coefficientRgMovingScale S.Cd S.cd) atTop (𝓝 0) at hDecay
  have hLinear (a e : ℝ) (he : 0 < e) :
      ∀ᶠ β : ℝ in atTop, a * coefficientRgMovingScale S.Cd S.cd β ≤ e :=
    (by simpa only [mul_zero] using (tendsto_const_nhds (x := a)).mul hDecay :
      Tendsto (fun β => a * coefficientRgMovingScale S.Cd S.cd β) atTop (𝓝 0)).eventually_le_const he
  have hQuadratic : ∀ᶠ β : ℝ in atTop,
      B * coefficientRgMovingScale S.Cd S.cd β ^ 2 ≤ min ε (min eAct (1 / 192)) :=
    (by simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using
      (tendsto_const_nhds (x := B)).mul (hDecay.pow 2) :
      Tendsto (fun β => B * coefficientRgMovingScale S.Cd S.cd β ^ 2) atTop (𝓝 0)).eventually_le_const
      (lt_min hε (lt_min hAct (by norm_num)))
  filter_upwards [hCold, hG.point_markedBudget, hQuadratic,
    hLinear ((2 + criticalFlowHistoryDecayConstant) * B) eRef hRef,
    hLinear (2 * B) eAct hAct, hLinear Bseed eAct hAct, hLinear L eAct hAct]
    with β hCold hMarked hQuad hReference hLocal hSeedSmall hTrimSmall
  intro Nseed p hw d
  refine ⟨hMarked p, ?_⟩
  intro D κ ρ flow hV hReal hCausal hBounds hFlow hy
  obtain ⟨c₀, _, _, hZ₀, hSh₀, _⟩ := p.exists_toNativeTrajectory_of_causalMatch (hMarked p) flow hw hV hCausal
  let T₀ := p.toNativeTrajectory (hMarked p) c₀
  obtain ⟨_, hSeed⟩ := hCold p (hMarked p) c₀ hy
  have hd : 0 ≤ d := flow.dBeta_pos.le.trans hFlow
  have hQuadFlow : B * flow.dBeta ^ 2 ≤ min ε (min eAct (1 / 192)) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ flow.dBeta_pos.le hFlow _) hB).trans hQuad
  have hz := T₀.scalar_cap_of_matched flow hZ₀ hBounds
  have hShellWide j : SourceRGShellBounds D j K C.c₁ cPlanar (flow.normalizedShells j) := by
    rw [← hSh₀]
    exact hShell p.i p.y T₀.normalization.z T₀.normalization.z_zero
      (fun j => (hz j).trans (hQuadFlow.trans (min_le_left ..))) j
  have hShells j : SourceRGShellBounds D j (Real.sqrt 2 * C.κ) C.c₁ C.cΓ (flow.normalizedShells j) ∧
      SourceRGShellBounds D j C.κ C.c₁ C.cΓ (flow.normalizedShells j) :=
    ⟨lastMode_sourceShellBounds_weakenWeight
      (mul_nonneg (Real.sqrt_nonneg _) C.κ_pos.le) hK ((hShellWide j).gram_mono hGram),
      lastMode_sourceShellBounds_weakenWeight C.κ_pos.le hNarrow ((hShellWide j).gram_mono hGram)⟩
  have hSqrt : Real.sqrt 2 * C.κ ≤ 2 * C.κ :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) C.κ_pos.le
  have hs : 0 ≤ infraredScale D.shell 0 := div_nonneg D.shell.dStar.property.le (by positivity)
  have hρ₀ : 0 ≤ C.ρ := zero_le_one.trans C.rho_ge_one
  have hSeedAt := ((T₀.compensated.normAt_le_of_spatialWeight_le hs hSqrt).trans
    (T₀.compensated.normAt_le_of_degreeWeight_le hs hρ₀
      (le_mul_of_one_le_left hρ₀ (by norm_num)))).trans hSeed
  have hSeedLower := hSeedAt.trans (ENNReal.ofReal_le_ofReal hSeedSmall)
  have hTrimActual := (nativeInitialF54Trim_norm_le_of_outerCalculus T₀.outer T₀.compensated C hCalc).trans
    (mul_le_mul_right hSeedAt _)
  rw [← ENNReal.ofReal_mul hTrimPos.le, ← mul_assoc] at hTrimActual
  have hTrimEq : Etrim * d = 3 * C.cS * (L * d) := by
    dsimp only [L]
    field_simp [C.cS_pos.ne']
  have hTrimBound := hTrimActual.trans_eq (congrArg ENNReal.ofReal hTrimEq)
  rw [p.toNativeTrajectory_compensated (hMarked p) c₀ hw] at hSeedLower hTrimBound
  have hReferenceFlow : (2 + criticalFlowHistoryDecayConstant) * (B * flow.dBeta) ≤ eRef := by
    have hDecayConst : 0 ≤ criticalFlowHistoryDecayConstant :=
      inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
    have hCoeff : 0 ≤ (2 + criticalFlowHistoryDecayConstant) * B := by positivity
    simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hFlow hCoeff).trans hReference
  obtain ⟨c, hMatched, hComp, hHist, hNorm, hSh, hPresc⟩ :=
    hMatch p hw (hMarked p) flow hV hReal hCausal hBounds hB hReferenceFlow
      ((hQuadFlow.trans ((min_le_right ..).trans (min_le_right ..))).trans_lt (by norm_num))
      (L * d) (mul_nonneg hL.le hd) hTrimSmall (hQuadFlow.trans ((min_le_right ..).trans (min_le_left ..)))
      ((mul_le_mul_of_nonneg_left hFlow (by positivity)).trans hLocal)
      hSeedLower hTrimBound (fun j => (hShells j).2) (hShells 0).1
  let T := p.toNativeTrajectory (hMarked p) c
  have hT : T.compensated = T₀.compensated :=
    hComp.trans (hV.trans (p.toNativeTrajectory_compensated (hMarked p) c₀ hw).symm)
  have hTrimFinal : (@JetKernel.trim (jetF54SamplingKernel D) _ T.compensated D.shell 0).normAt
      C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (Etrim * d) := by
    rw [hT]
    exact hTrimActual
  have hRatioFinal j : |T.normalization.z j| ≤ 1 / 192 :=
    ((T.scalar_cap_of_matched flow hNorm hBounds) j).trans
      (hQuadFlow.trans ((min_le_right ..).trans (min_le_right ..)))
  refine ⟨c, hMatched, hComp.trans hV, hHist, hNorm, hSh, hPresc, hTrimFinal, hRatioFinal, ?_⟩
  intro j
  rw [hSh]
  exact ⟨hShellWide j, hShells j⟩

end TiltedIsing.Impl.RG.Packet3
