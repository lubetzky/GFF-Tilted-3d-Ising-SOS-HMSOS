-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledPhysicalNormalization
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgMarkedEnvelopeTail
import TiltedIsing.Impl.Transfer.InteractingWitnessFourCharacter
import TiltedIsing.Impl.RG.HmsosRgShapeCollection

/-! # The compact sampled last-mode readouts on the HMSOS family -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge Filter

/-- Specialize the physical readout producer to the constant HMSOS
family. Every sufficiently large temperature is active. The marked
envelope is supplied by the model (§5.5.2 [`sec:finite-volume-sources`]). -/
theorem hmsosSampledPhysicalReadouts_of_realizedSampledPhysicalFamily
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (activity : {x : ℝ // 0 < x}) (extExponent extBound : ℝ) (hExtBound : 0 < extBound) :
    let A := (FH K hK).slice 0
    ∃ dCommon > 0,
    ∀ (E : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (hscale : ∀ w, (E w).s₀.val = s.val)
    (hchart : ∀ w, (E w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (cutOf : W → TorusFirstStepCutoff) (C₁ : FirstStepFamilyConstants)
    (hcut : ∀ w, (cutOf w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ (cutOf w).cutoff.d.1 = C₁.scale)
    (_hExtExponent : C₁.externalExponent ≤ extExponent) (_hExtMass : C₁.externalMass ≤ extBound)
    (Cfast rowRadius rowMass : ℝ) (hCfast : 0 < Cfast) (hrowRadius : 0 < rowRadius)
    (hrowMass : 0 < rowMass)
    (hfast : ∀ w z, ∀ k ∈ momentumSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup (E w).toFast z) k‖ ≤ Cfast)
    (hrow : ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight rowRadius x *
        ‖dressedSourceFastSpatialMatrixElement (E w).toFast z x‖) ∧
      firstStepPlanarWeightedNorm rowRadius (dressedSourceFastSpatialMatrixElement (E w).toFast z) ≤
        rowMass)
    (sites : ℕ ≃ HexCoord)
    (κMax : ℝ) (hκMax : 0 < κMax)
    (_hCommon : C₁.scale ≤ dCommon)
    (_hSupport : ∀ w, firstStepFamilyMovingSupportConstant (E w).source * (E w).s₀.val ≤ C₁.scale),
    ∃ (C Cvac : JetFlowConstants) (aTrim : {x : ℝ // 0 < x})
      (trimRate a cD Cuv bUV aB cB BB bB Buv bEx η sE Bsc bSc : ℝ),
      C.κ ≤ κMax ∧ Cvac.κ = C.κ ∧ (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ ∧
      0 < trimRate ∧ 0 < a ∧ 0 < cD ∧ 0 < Cuv ∧ 0 < bUV ∧ 0 < aB ∧ 0 < cB ∧
      0 < BB ∧ 0 < bB ∧ 0 < Buv ∧ 0 < bEx ∧ 0 < η ∧ 0 < sE ∧ 0 < Bsc ∧ 0 < bSc ∧
    ∀ (MP : CoefficientRgMatchedFlowParameters) (_hActivity : MP.c = activity)
      (_hDegreeReserve : 4 * Cvac.ρ * Real.sqrt s.val ≤ MP.c.val),
    s.val ≤ 1 → MP.cd < trimRate →
    ∀ (KF : ∀ w : W, FirstStepFamilyData (DressedSourceParameter (E w).s₀.val (E w).bStar) C₁),
    (∀ w, (KF w).weights = w.val.toLiquidHoneycombWeights) →
    (∀ w z x, (KF w).covariance.kernel z x = dressedSourceFastSpatialMatrixElement (E w).toFast z x) →
    (∀ w z k, (KF w).externalMultiplier z k =
      firstStepFamilyPeriodicExternal w.val.toLiquidHoneycombWeights firstParametersProfile.toFun
        (2 * C₁.scale) k) →
    (∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ A.betaRange, ∀ ξ (hξ : ξ ∈ A.parameterRange) (w : W),
      ∃ M, LastModeRealizedSampledMemberAt hβ hξ (KF w) MP s.val sites M) →
    Nonempty (LastModeSampledPhysicalReadoutFamily A W MP) := by
  let A := (FH K hK).slice 0
  obtain ⟨cap, hcap, ready⟩ := lastMode_sampledPhysicalReadouts_of_realizedSampledPhysicalFamily
    A hexistence hparity W hW activity extExponent extBound hExtBound
    (hmsosCoefficientRgMarkedEnvelopeFamily (expandedSlopes K hK) (expandedSlopes_positive K hK))
  refine ⟨cap, hcap, fun E s hscale hchart cutOf C₁ hcut hExp hMass
    Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow sites κMax hκMax hcap hSupport => ?_⟩
  obtain ⟨C, Cvac, aTrim, trimRate, a, cD, Cuv, bUV, aB, cB, BB, bB, Buv, bEx, η, sE, Bsc, bSc,
    hκ, hκv, hρ, ht, ha, hcD, hCuv, hbUV, haB, hcB, hBB, hbB, hBuv, hbEx, hη, hsE,
    hBsc, hbSc, read⟩ := ready E s hscale hchart cutOf C₁ hcut hExp hMass
      Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow sites κMax hκMax hcap hSupport
  refine ⟨C, Cvac, aTrim, trimRate, a, cD, Cuv, bUV, aB, cB, BB, bB, Buv, bEx, η, sE, Bsc, bSc,
    hκ, hκv, hρ, ht, ha, hcD, hCuv, hbUV, haB, hcB, hBB, hbB, hBuv, hbEx, hη, hsE,
    hBsc, hbSc, ?_⟩
  intro MP hActivity hDegree hsMax hTrim KF hW' hCov hExt hRealized
  rcases read MP hActivity hDegree hsMax hTrim KF hW' hCov hExt hRealized with
    hInactive | hReadouts
  · let D := hmsosRgVerifiedCore (expandedSlopes K hK) (expandedSlopes_positive K hK)
    have hActive : ∀ᶠ β : ℝ in atTop, β ∈ A.betaRange := eventually_ge_atTop D.betaThreshold
    obtain ⟨β, hInactive, hActive⟩ := (hInactive.and hActive).exists
    exact (hInactive hActive).elim
  · exact hReadouts

/-- Pin the two-sided HMSOS normalization to the physical dispersion and
bulk scalar of these very readouts (Lemma 5.38 [`lem:deleted-determinant-comparison`]; eq. (5.51) [`eq:canonical-normalization-bound`]). -/
theorem hmsosSampledNormalization_with_memberData_of_physicalReadouts
    (hparity : HoneycombTorusParitySignInput) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W) (MP : CoefficientRgMatchedFlowParameters)
    (R : LastModeSampledPhysicalReadoutFamily ((FH K hK).slice 0) W MP) :
    let A := (FH K hK).slice 0
    ∃ (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ)),
      CanonicalNormalizationBoundPinned A W Dsp Δ ∧
      ∀ β (hb : β ∈ A.betaRange) ξ (hx : ξ ∈ A.parameterRange) (w : W),
        let m := R.member β hb ξ hx w
        Dsp β ξ w.val.toLiquidHoneycombWeights =
          rgDressedFourierDispersion ((R.exactZero w).physicalSetup m.param) ∧
        Δ β ξ w.val.toLiquidHoneycombWeights = lastMode_sampledBulkScalar
          m.chart m.interaction m.history R.constants.ρ R.constants.cΓ m.ultravioletScalar := by
  let A := (FH K hK).slice 0
  have hrec (T : RGTorusShape) (hT : T ∈ A.tori) (w : W) :
      RgFourCharacterReconstruction T w.val.toLiquidHoneycombWeights := by
    let p := hmsosRgShapePeriods T hT
    exact rgFourCharacterReconstruction_of_diagonal hparity p.1 p.2.1 p.2.2
      (hmsosRgShapePeriods_lattice T hT) w.val.toLiquidHoneycombWeights
  exact canonicalNormalizationBoundPinned_with_memberData_of_sampledStoppedReadouts A W hW
    R.exactZero R.s R.lo R.s_pos R.lo_pos R.scale_le R.chart_eq R.member R.constants _
    (firstBulkRate_tendsto_zero MP.Cd MP.cd MP.cd_pos) hrec R.Cr R.Cu R.Cr_nonneg R.Cu_nonneg R.readout

end TiltedIsing.Impl.Transfer
