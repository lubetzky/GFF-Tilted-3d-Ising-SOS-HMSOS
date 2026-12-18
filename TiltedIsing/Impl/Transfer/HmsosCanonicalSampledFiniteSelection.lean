-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledRetainedPreflight
public import TiltedIsing.Impl.Transfer.LastModeF54CommonCutoff
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgMarkedEnvelopeTail
import Mathlib.Tactic

/-! # Shared selection for the finite sampled comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

/-- Compact constants in the regular and exceptional ultraviolet budgets,
fixed before the sampled member and its torus (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
structure HmsosSampledFiniteUVData where
  cutoff : {x : ℝ // 0 < x}
  pressure : {x : ℝ // 0 < x}
  exteriorMass : {x : ℝ // 0 < x}
  exteriorRate : {x : ℝ // 0 < x}

/-- The compact first step satisfies all three exterior charge bounds at
probe radius one. -/
@[expose] def HmsosSampledFiniteUVData.FirstStep
    (A : HmsosSampledFiniteUVData) {U : Set NormalizedLiquidWeight} {d e m : ℝ}
    (F : HmsosSampledNormalizationFirstStep U d e m) : Prop :=
  F.constants.scale ≤ A.cutoff.val ∧
  (∀ w ∈ U, A.pressure.val ≤ freeDimerPressure w.toLiquidHoneycombWeights) ∧
  F.constants.scale ≤ witnessMovingFatCutoffCap A.pressure.val 1 ∧
  1 * lastMode_ultravioletExteriorCost F.constants * Real.sqrt F.constants.scale ≤ A.pressure.val / 128 ∧
  firstStepFamilyExternalCostConstant F.constants (2 * Real.exp 1 * 1) *
    Real.sqrt F.constants.scale ≤ A.pressure.val / 32 ∧
  1 * Real.exp 1 * (3 * Real.exp 1 * A.exteriorMass.val) * Real.sqrt F.constants.scale ≤ A.pressure.val / 32

/-- The physical ultraviolet chart and the comparison use the same outer
scale, native covariance and external multiplier. -/
@[expose] def HmsosSampledFiniteUVMemberAt
    {U : Set NormalizedLiquidWeight} {d e m : ℝ}
    (F : HmsosSampledNormalizationFirstStep U d e m) (v : U)
    (M : LastModeSampledNormalizationMember (F.exactZero v)) : Prop :=
  M.chart.shell.dStar.val = F.s.val ∧
  (sourceFastSetup (F.exactZero v).toFast M.param).mu = kasteleynSymbol (F.cut v).cutoff.weights ∧
  (∀ x, (F.family v).covariance.kernel M.param x =
    dressedSourceFastSpatialMatrixElement (F.exactZero v).toFast M.param x) ∧
  (∀ k, (F.family v).externalMultiplier M.param k =
    firstStepFamilyPeriodicExternal (F.cut v).cutoff.weights (F.cut v).profile.toFun
      (2 * (F.cut v).cutoff.d.val) k)

set_option backward.isDefEq.respectTransparency false in
/-- Prepare the separate UV cutoff before the first step and retain the
literal member equalities needed by the physical seed. -/
@[expose] noncomputable def hmsosSampledFiniteUVConsumer_of_externalInputs
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : CoefficientRgCompactLiquidWeightSet) :
    HmsosSampledBulkConsumer K hK W where
  Data := HmsosSampledFiniteUVData
  common F _ _ data := data.FirstStep F
  P := fun {_ _ _} F {_ _ _ _ _ _} hw _ M _ _ =>
    HmsosSampledFiniteUVMemberAt F ⟨_, ⟨_, hw, rfl⟩⟩ M
  prepare := by
    intro ord A
    let D := (FH K hK).slice 0
    let U := pressureWeightCoordinates '' W.weights
    obtain ⟨p, cap, mass, rate, hp, hcap, hmass, hrate, _, hpressure, hmargins⟩ :=
      lastMode_commonF54Cutoff_withExceptionalReserve_of_exteriorBounds D
        (hmsosCoefficientRgMarkedEnvelopeFamily (expandedSlopes K hK) (expandedSlopes_positive K hK))
        hexistence hparity U (hmsosCanonicalSampledWeights_compact W)
        1 1 A.extExponent A.extBound.val one_pos one_pos A.extBound.property
    let one : {x : ℝ // 0 < x} := ⟨1, one_pos⟩
    let dUV : {x : ℝ // 0 < x} := ⟨cap, hcap⟩
    let caps : HmsosSampledBulkConsumerCaps :=
      ⟨one, 0, one, one, dUV, dUV, one, 0⟩
    refine ⟨caps, fun F hF => ⟨1, one_pos, fun MP hMP => ?_⟩⟩
    let data : HmsosSampledFiniteUVData := ⟨dUV, ⟨p, hp⟩, ⟨mass, hmass⟩, ⟨rate, hrate⟩⟩
    obtain ⟨hFat, hReg, hPlan, hExcept, _⟩ :=
      hmargins F.constants F.externalExponent_le F.externalMass_le hF.outer_le
    refine ⟨data, fun _ => one, ⟨hF.outer_le, hpressure, hFat, hReg, hPlan, hExcept⟩, 0, ?_⟩
    intro r hr β hlarge hβ ξ hξ w hw Q hOrd h
    let v : U := ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩
    let M := h.choose
    have hReady := h.choose_spec.choose_spec.choose_spec.choose_spec.1
    refine ⟨hReady.1, ?_, F.covariance_eq v M.param, ?_⟩
    · rw [(F.cut_eq v).1]
      funext q
      change (F.exactZero v).source.chart.D.μ (physicalPlaneToComplex q) = _
      simpa only [F.chart_eq v, kasteleynFamilyChart] using
        kasteleynBareDispersion_plane v.val.toLiquidHoneycombWeights q
    · intro k
      rw [(F.cut_eq v).1, (F.cut_eq v).2.1, (F.cut_eq v).2.2]
      exact F.exterior_eq v M.param k

/-- The normalization and UV preflights act on one first step, so their
cutoff caps are intersected before the bulk member is chosen. -/
@[expose] noncomputable def hmsosSampledFiniteConsumer_of_externalInputs
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : CoefficientRgCompactLiquidWeightSet) :
    HmsosSampledBulkConsumer K hK W :=
  (hmsosSampledRetainedNormalizationConsumer_of_externalInputs hexistence hparity K hK W 0).and
    (hmsosSampledFiniteUVConsumer_of_externalInputs hexistence hparity K hK W)

/-- The finite comparison uses the exact choice of the generic selector
with the combined normalization and UV consumer. -/
@[expose] noncomputable def hmsosCanonicalSampledFiniteBulkV2_of_externalInputs_and_S2
    (hBrouwer : BrouwerFixedPointInput) (hS2 : S2)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : CoefficientRgCompactLiquidWeightSet) :
    HmsosCanonicalPhysicalBulkFamily K hK W :=
  Classical.choose (hmsosCanonicalSampledBulkJointV2_of_externalInputs_and_S2
    hBrouwer hS2 hexistence hparity K hK W
    (hmsosSampledFiniteConsumer_of_externalInputs hexistence hparity K hK W))

/-- The finite-comparison selection with the consumer certificate
unfolded. The frame, signed ultraviolet summation, disc and source-flow
bounds all refer to the selected bulk point. -/
theorem hmsosCanonicalSampledFiniteSelectionV2_of_externalInputs_and_S2
    (hBrouwer : BrouwerFixedPointInput) (hS2 : S2)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : CoefficientRgCompactLiquidWeightSet) :
    let B := hmsosCanonicalSampledFiniteBulkV2_of_externalInputs_and_S2
      hBrouwer hS2 hexistence hparity K hK W
    HmsosCanonicalSampledBulkTaylor B ∧ HmsosCanonicalSampledBulkOneSource B ∧
      HmsosCanonicalSampledBulkDiscControl B ∧ HmsosCanonicalSampledBulkFixedMark B ∧
      ∃ (d e m : ℝ) (F : HmsosSampledNormalizationFirstStep
          (pressureWeightCoordinates '' W.weights) d e m) (ord : LinearOrder FieldOccurrence),
        B.MP.s₀ = F.s ∧ B.MP.bStar = F.b.val ∧
        ∃ (hAt : ∀ β hlarge hβ ξ hξ w hw,
            let Q := B.bulk β hlarge hβ ξ hξ w hw
            Q.ord = ord ∧ HmsosCanonicalSampledBulkFrameAt F ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩ Q)
          (data : HmsosSampledStoppedNormalizationData) (uv : HmsosSampledFiniteUVData),
          (letI := ord
           LastModeSampledStoppedReadoutsWithPolynomialFor ((FH K hK).slice 0) _ F.exactZero data.lo.val
             (fun _ hβ _ hξ v M =>
               LastModeRealizedSampledMemberAt hβ hξ (F.family v) B.MP F.s.val F.sites M)
             data.C (coefficientRgMovingScale B.MP.Cd B.MP.cd) data.Cr data.Cu) ∧
          (∀ w ∈ pressureWeightCoordinates '' W.weights,
            data.pressure.val ≤ freeDimerPressure w.toLiquidHoneycombWeights) ∧
          B.MP.c.val * lastMode_ultravioletExteriorCost F.constants * Real.sqrt F.constants.scale ≤
            data.pressure.val / 128 ∧
          2 * data.C.ρ * Real.sqrt F.s.val ≤ B.MP.c.val ∧ B.MP.c.val = 1 ∧
          16 * data.C.κ * Real.sqrt F.s.val ≤ F.constants.rowExponent ∧
          16 * data.C.κ * Real.sqrt F.s.val ≤ F.constants.externalExponent ∧
          384 * data.C.κ ≤ data.pressure.val ∧
          uv.FirstStep F ∧
          ∀ β hlarge hβ ξ hξ w hw,
            let Q := B.bulk β hlarge hβ ξ hξ w hw
            let v : pressureWeightCoordinates '' W.weights :=
              ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩
            let frame := (hAt β hlarge hβ ξ hξ w hw).2
            let M := frame.choose
            letI := Q.ord
            HmsosCanonicalSampledBulkNativeSourceAt F v Q frame B.r ∧
            (∃ N₀ : ℕ, LastModeSampledStoppedReadoutWithPolynomialAt hβ
              (coefficientRgMemSliceParameterRange (FH K hK) hξ β) v.val M N₀ data.lo.val data.C
              (coefficientRgMovingScale B.MP.Cd B.MP.cd β) data.Cr data.Cu) ∧
            HmsosSampledNormalizationUVScalarAt hβ
              (coefficientRgMemSliceParameterRange (FH K hK) hξ β) F v Q M
              (fun E => ⟨B.r E, B.r_pos E⟩) data ∧
            (∀ E, B.r E ≤ data.pressure.val / 64) ∧
            HmsosSampledFiniteUVMemberAt F v M := by
  intro B
  obtain ⟨hT, hOne, hDisc, hFixed, d, e, m, F, ord, hs, hb, hAt, data, hCommon, hNative, hP⟩ :=
    Classical.choose_spec (hmsosCanonicalSampledBulkJointV2_of_externalInputs_and_S2
      hBrouwer hS2 hexistence hparity K hK W
      (hmsosSampledFiniteConsumer_of_externalInputs hexistence hparity K hK W))
  obtain ⟨⟨_, hFrame, hPressure, hCost, hDegree, hActivity, hRow, hExterior, hSpatial⟩, hUV⟩ := hCommon
  exact ⟨hT, hOne, hDisc, hFixed, d, e, m, F, ord, hs, hb, hAt, data.1, data.2,
    hFrame, hPressure, hCost, hDegree, hActivity, hRow, hExterior, hSpatial, hUV,
    fun β hlarge hβ ξ hξ w hw =>
      ⟨hNative β hlarge hβ ξ hξ w hw, (hP β hlarge hβ ξ hξ w hw).1.1,
        (hP β hlarge hβ ξ hξ w hw).1.2.1, (hP β hlarge hβ ξ hξ w hw).1.2.2,
        (hP β hlarge hβ ξ hξ w hw).2⟩⟩

end TiltedIsing.Impl.Transfer
