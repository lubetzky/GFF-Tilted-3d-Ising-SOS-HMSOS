-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledPhysicalFrameC3
public import TiltedIsing.Impl.RG.WitnessMovingC3MatchedUniform
import TiltedIsing.Impl.RG.WitnessMovingDiagPlanarVacuum
import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3Production
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformBounds
import Mathlib.Tactic

/-! # Uniform C.3 realization at the finite-volume seed rate -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann Lozenge Filter RG.Weak51 RG.Packet3

local instance lastModeF54SampledRealizedUniformC3Order : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

set_option backward.isDefEq.respectTransparency false in
private theorem realizedC3Member_of_compensatedOutput
    {A : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hβ : β ∈ A.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ A.parameterRange)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    (MP : CoefficientRgMatchedFlowParameters) (P : C3FirstStepMember W support MP.s₀ MP.bStar)
    (i : W.weights) (sites : ℕ ≃ HexCoord) (y : DressedSourceParameter MP.s₀.val MP.bStar)
    (O : CoefficientRgMatchedBulkFlowOutput (P.O i y) MP.κ MP.ρ)
    (hMember : O.IsMatchedFlowMemberC3 MP A β hβ ξ hξ i.val)
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (hSep : ∀ ω ω', ω ≠ ω' →
      2 * MP.r.val < momentumTorusDistance ((P.O i y).shell.p ω) ((P.O i y).shell.p ω'))
    (hAnchor : anchoredKernelNorm (movingFirstStepSignedKernel Q (P.K i) P.packingSize
      (P.packing i) 1 sites y) MP.a MP.c ≠ ⊤)
    (hComp : O.InitialFromCompensated (movingFirstStepPhysicalInteraction Q P.packingSize
      (P.packing i) (P.K i) y sites MP.a MP.c MP.r (P.O i y).shell.p hSep hAnchor).toJetKernel
      MP.s₀.val y.val) :
    let E : DressedDispersionSourceExactZeroFamily :=
      ⟨P.source i, MP.s₀, MP.bStar, P.hb, P.exactZeroScale i, P.exactZeroRadius i⟩
    ∃ M : LastModeSampledNormalizationMember E,
      M.chart = P.O i M.param ∧ M.param = y ∧
      LastModeRealizedSampledMemberAtC3 hβ hξ (P.K i) MP MP.s₀.val sites M ∧
      M.ultravioletScalar = ∑' j,
        lastMode_movingPlanarVacuumRootTerm Q P.packingSize (P.packing i) (P.K i) y 0 j := by
  intro E
  obtain ⟨hBeta, -, hCd, hcd, -, -, -, hBounds, -, hCausal, -⟩ := hMember
  have hd : O.dBeta = coefficientRgMovingScale MP.Cd MP.cd β := by
    rw [O.dBeta_eq, hCd, hcd, hBeta]
    rfl
  obtain ⟨-, hFlow, hLimit, hRatio⟩ := hBounds
  obtain ⟨t, x, hReal, hStep, hInit, hHistory, -, hZ, -⟩ := hCausal
  have hTuned : LastModeSampledTunedHistoryAt (P.O i y) O.initialInteraction O.flow.history MP β := by
    apply lastMode_sampledTunedHistoryAt_of_causalRatio (P.O i y) O.initialInteraction O.flow.history
      MP β O.referenceNormalization O.referenceNormalization_pos O.flow.lambdaLimit
    · rw [hHistory]
      exact hZ
    · rw [hHistory]
      exact hReal
    · rw [hHistory]
      dsimp only
      intro j
      simpa only [sourceSampledCausalCriticalBeta, coefficientRgSampledIntegratedKernel] using hStep j
    · rw [hHistory]
      exact hInit
    · simpa only [hd] using hRatio
    · simpa only [hd] using hFlow
    · simpa only [hd] using hLimit
  let Δuv := ∑' j, lastMode_movingPlanarVacuumRootTerm Q P.packingSize (P.packing i) (P.K i) y 0 j
  obtain ⟨hScale, hCenters, hSymbol, _, hA, hProfile⟩ := P.chart i y
  let M := lastMode_sampledNormalizationMemberOfPhysicalChart E y (P.O i y) O.initialInteraction
    O.flow.history Δuv hCenters hSymbol hA
  exact ⟨M, rfl, rfl, ⟨congrArg Subtype.val hScale, P.outerProfile i y, hA, hProfile,
    hTuned, Q, P.packingSize, P.packing i, hSep, hAnchor, hComp, rfl⟩, rfl⟩

/-- Project the jointly selected physical members on their original charts. -/
theorem packet6_realizedMembers_of_matchedMembers_uniformC3
    (F : Family) {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    (MP : CoefficientRgMatchedFlowParameters) (P : C3FirstStepMember W support MP.s₀ MP.bStar)
    (hMatch : Packet6MatchedMembersOnSlopesC3 F MP P) :
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K)
      (i : W.weights) (sites : ℕ ≃ HexCoord),
      ∃ M : LastModeSampledNormalizationMember
        ⟨P.source i, MP.s₀, MP.bStar, P.hb, P.exactZeroScale i, P.exactZeroRadius i⟩,
        M.chart = P.O i M.param ∧
        LastModeRealizedSampledMemberAtC3 hβ (coefficientRgSlopeMemSlice F.range ξ.property β)
          (P.K i) MP MP.s₀.val sites M := by
  filter_upwards [hMatch] with β hβMatch hβ ξ i sites
  obtain ⟨y, O, hMember, _, Q, hSep, hAnchor, hComp⟩ := hβMatch hβ ξ i sites
  obtain ⟨M, hChart, _, hRealized, _⟩ :=
    realizedC3Member_of_compensatedOutput hβ
      (coefficientRgSlopeMemSlice F.range ξ.property β) MP P i sites y O hMember Q hSep hAnchor hComp
  exact ⟨M, hChart, hRealized⟩

/-- Reduce the decay exponent while retaining the same physical member. -/
theorem lastMode_realizedSampledMemberAtC3_of_le_movingExponent
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} (hβ : β ∈ A.betaRange) {ξ : Ξ} (hξ : ξ ∈ A.parameterRange)
    {E : DressedDispersionSourceExactZeroFamily} {Cf : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter E.s₀.val E.bStar) Cf)
    (MP : CoefficientRgMatchedFlowParameters) (s : ℝ) (sites : ℕ ≃ HexCoord)
    (M : LastModeSampledNormalizationMember E) (cd : ℝ) (hcd : 0 < cd) (hle : cd ≤ MP.cd) :
    LastModeRealizedSampledMemberAtC3 hβ hξ K MP s sites M →
    LastModeRealizedSampledMemberAtC3 hβ hξ K { MP with cd := cd, cd_pos := hcd } s sites M := by
  intro h
  obtain ⟨hs, hp, hA, hχ, hTuned, Q, L, packing, hSep, hAnchor, hV, hUV⟩ := h
  refine ⟨hs, hp, hA, hχ, ?_, Q, L, packing, hSep, hAnchor, hV, hUV⟩
  obtain ⟨hStep, hLocal, hReal, hRatio, limit, hFlow, hLimit⟩ := hTuned
  have hScale : coefficientRgMovingScale MP.Cd MP.cd β ≤ coefficientRgMovingScale MP.Cd cd β :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hle) (Real.rpow_nonneg (A.beta_positive β hβ).le _)))
      MP.Cd_pos.le
  have hn : 0 ≤ coefficientRgMovingScale MP.Cd MP.cd β :=
    mul_nonneg MP.Cd_pos.le (Real.exp_pos _).le
  refine ⟨hStep, hLocal, hReal, ?_, limit, ?_, ?_⟩
  · intro j
    exact (hRatio j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hn hScale 2) MP.C_pos.le)
  · intro j
    exact (hFlow j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hScale MP.C_pos.le) (by positivity))
  · exact hLimit.trans (mul_le_mul_of_nonneg_left hScale MP.C_pos.le)

end TiltedIsing.Impl.Transfer
