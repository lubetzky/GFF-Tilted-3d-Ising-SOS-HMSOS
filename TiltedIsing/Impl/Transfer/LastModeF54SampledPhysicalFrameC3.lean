-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledRealizedMember
public import TiltedIsing.Impl.Transfer.LastModeF54SampledPhysicalFrame
public import TiltedIsing.Impl.Reference.GMT17NativeShellProfile

/-! # Realized sampled members and frame applicability for the C.3 profile -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge Filter

/-- The realized sampled member for the C.3 cutoff, with the tuned history,
compensated first step and planar ultraviolet scalar at the same parameter. -/
@[expose] def LastModeRealizedSampledMemberAtC3
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] {A : RGAdmissible Ξ}
    {β : ℝ} (hβ : β ∈ A.betaRange) {ξ : Ξ} (hξ : ξ ∈ A.parameterRange)
    {E : DressedDispersionSourceExactZeroFamily} {C₁ : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter E.s₀.val E.bStar) C₁)
    (MP : CoefficientRgMatchedFlowParameters) (s : ℝ) (sites : ℕ ≃ HexCoord)
    (M : LastModeSampledNormalizationMember E) : Prop :=
  let D := M.chart
  D.shell.dStar.val = s ∧ D.shell.chi = TiltedIsing.Impl.Reference.GMT17NativeShell.unitProfile ∧
  (∀ q, D.A q = physicalDispersionCoordinateMap (E.physicalSetup M.param) q) ∧
  (∀ q, D.shell.chi q = (E.physicalSetup M.param).chi q) ∧
  LastModeSampledTunedHistory M MP β ∧
  ∃ (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching),
  ∃ hsep : ∀ ν ν', ν ≠ ν' → 2 * MP.r.val < momentumTorusDistance (D.shell.p ν) (D.shell.p ν'),
  ∃ hanchor : anchoredKernelNorm
    (movingFirstStepSignedKernel Q K L packing 1 sites M.param) MP.a MP.c ≠ ⊤,
  M.interaction = coefficientRgCompensatedInitialInteraction
    (movingFirstStepPhysicalInteraction Q L packing K M.param sites MP.a MP.c MP.r
      D.shell.p hsep hanchor).toJetKernel s M.param.val ∧
  M.ultravioletScalar = ∑' i, lastMode_movingPlanarVacuumRootTerm Q L packing K M.param 0 i

/-- Applicability of the fixed calculus on a member with the C.3 cutoff. -/
@[expose] def LastModeSampledFrameCalculus.SupportsC3
    {H : ℝ} (B : LastModeSampledFrameCalculus H) {W : Set NormalizedLiquidWeight}
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x}) : Prop :=
  ∀ (w : W) (M : LastModeSampledNormalizationMember (F w)),
    M.chart.shell.dStar.val = s.val → M.chart.shell.chi = TiltedIsing.Impl.Reference.GMT17NativeShell.unitProfile →
      Real.sqrt 2 * ‖M.chart.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H) ≤ B.lo ∧
      LastModeSampledFrameShellsAt M H B.lo B.inverseBound B.planarGram B.ratioCap B.flow B.vacuum

end TiltedIsing.Impl.Transfer
