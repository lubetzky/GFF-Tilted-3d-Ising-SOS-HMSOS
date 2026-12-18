-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledPhysicalNormalization
public import TiltedIsing.Impl.Transfer.LastModeF54SampledPhysicalMemberProjection
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantKasteleyn
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgMarkedEnvelopeTail
import TiltedIsing.Impl.RG.HmsosRgShapeCollection
import TiltedIsing.Impl.Transfer.WitnessMovingCompactFastUniform

/-! # HMSOS normalization at a common physical selection -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Filter

/-- The compact physical cutoff and signed first-step family. The cutoff,
fast kernel, and exterior multiplier use the same source and scales
(Lemma 5.27 [`lem:moving-first-integration`]). -/
structure HmsosSampledNormalizationFirstStep
    (W : Set NormalizedLiquidWeight) (cap extExponent extBound : ℝ) where
  s : {x : ℝ // 0 < x}
  b : {x : ℝ // 0 < x}
  exactZero : W → DressedDispersionSourceExactZeroFamily
  s_eq : ∀ w, (exactZero w).s₀ = s
  b_eq : ∀ w, (exactZero w).bStar = b.val
  chart_eq : ∀ w, (exactZero w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights
  s_le_one : s.val ≤ 1
  constants : FirstStepFamilyConstants
  scale_le : constants.scale ≤ cap
  externalExponent_le : constants.externalExponent ≤ extExponent
  externalMass_le : constants.externalMass ≤ extBound
  support_le : ∀ w, firstStepFamilyMovingSupportConstant
    (exactZero w).source * (exactZero w).s₀.val ≤ constants.scale
  cut : W → TorusFirstStepCutoff
  cut_eq : ∀ w, (cut w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
    (cut w).profile = firstParametersProfile ∧ (cut w).cutoff.d.val = constants.scale
  family : ∀ w : W, FirstStepFamilyData
    (DressedSourceParameter (exactZero w).s₀.val (exactZero w).bStar) constants
  weights_eq : ∀ w, (family w).weights = w.val.toLiquidHoneycombWeights
  covariance_eq : ∀ w y x, (family w).covariance.kernel y x =
    dressedSourceFastSpatialMatrixElement (exactZero w).toFast y x
  exterior_eq : ∀ w y k, (family w).externalMultiplier y k =
    firstStepFamilyPeriodicExternal w.val.toLiquidHoneycombWeights firstParametersProfile.toFun
      (2 * constants.scale) k
  sites : ℕ ≃ HexCoord
  κMax : {x : ℝ // 0 < x}

/-- Reindex the selected first-step family at the shared matched scales.
Only the type of its parameter changes. -/
@[expose] def HmsosSampledNormalizationFirstStep.familyAt
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (w : W) (s : {x : ℝ // 0 < x}) (b : ℝ) (hs : S.s = s) (hb : S.b.val = b) :
    FirstStepFamilyData (DressedSourceParameter s.val b) S.constants :=
  cast (congrArg₂ (fun (u : {x : ℝ // 0 < x}) v =>
    FirstStepFamilyData (DressedSourceParameter u.val v) S.constants)
    ((S.s_eq w).trans hs) ((S.b_eq w).trans hb)) (S.family w)

theorem HmsosSampledNormalizationFirstStep.familyAt_heq
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (w : W) (s : {x : ℝ // 0 < x}) (b : ℝ) (hs : S.s = s) (hb : S.b.val = b) :
    HEq (S.familyAt w s b hs hb) (S.family w) := by
  unfold HmsosSampledNormalizationFirstStep.familyAt
  exact cast_heq _ _

/-- Common numerical requirements of the sampled UV and vacuum comparisons. -/
structure HmsosSampledNormalizationGuards where
  vacuumDegree : ℝ
  trimRate : {x : ℝ // 0 < x}
  activityRate : {x : ℝ // 0 < x}

/-- The matched flow uses the selected scales and pays the common degree
reserve and temperature rates. -/
@[expose] def HmsosSampledNormalizationGuards.Accepts
    (G : HmsosSampledNormalizationGuards) {W : Set NormalizedLiquidWeight}
    {cap extExponent extBound : ℝ} (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (activity : {x : ℝ // 0 < x}) (MP : CoefficientRgMatchedFlowParameters) : Prop :=
  MP.s₀ = S.s ∧ MP.bStar = S.b.val ∧ MP.c = activity ∧
  4 * G.vacuumDegree * Real.sqrt S.s.val ≤ MP.c.val ∧
  MP.cd < G.trimRate.val ∧ MP.cd ≤ G.activityRate.val

/-- The realized sampled history on the exact compensated first-step input.
The pointwise Lean premise in the side-by-side carrier is recorded in
the docstring of lastMode_sampledNormalizationMemberOfPhysicalChart.
Its physical chart and causal fields supply this projection without
changing the history, interaction, or scales. -/
@[expose] def HmsosRealizedSampledMemberFamily
    [LinearOrder FieldOccurrence]
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters) : Prop :=
  let A := (FH K hK).slice 0
  ∀ᶠ β : ℝ in atTop,
    ∀ (hβ : β ∈ A.betaRange) ξ (hξ : ξ ∈ A.parameterRange) (w : W),
      ∃ M, LastModeRealizedSampledMemberAt (E := S.exactZero w) hβ hξ
        (S.family w) MP S.s.val S.sites M

/-- The conclusion of the normalization display on one compact slope and weight set. -/
@[expose] def HmsosSampledNormalizationOn
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : Set NormalizedLiquidWeight) : Prop :=
  ∃ (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ)),
    CanonicalNormalizationBoundPinned ((FH K hK).slice 0) W Dsp Δ

/-- Prepare the UV seed, both trims, the shell and Gram budget, and the
stopping estimates before the shared matched flow and realized member.
The HMSOS family is constant in temperature, so one eventual threshold
serves its slices. -/
theorem hmsosSampledNormalization_prepareUniform
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : Set NormalizedLiquidWeight)
    (hW : IsCompact W) (activity : {x : ℝ // 0 < x})
    (extExponent extBound : ℝ) (hExtBound : 0 < extBound) :
    ∃ cap : {x : ℝ // 0 < x},
      ∀ S : HmsosSampledNormalizationFirstStep W cap.val extExponent extBound,
      ∃ G : HmsosSampledNormalizationGuards,
      G.activityRate = G.trimRate ∧
      ∀ MP, G.Accepts S activity MP →
        let A := (FH K hK).slice 0
        ∃ (lo : ℝ) (C : JetFlowConstants) (Cr Cu : ℝ), 0 < lo ∧ 0 ≤ Cr ∧ 0 ≤ Cu ∧
          LastModeSampledStoppedReadoutsFor A W S.exactZero lo
            (fun _ hβ _ hξ w M => LastModeRealizedSampledMemberAt hβ hξ (S.family w) MP S.s.val S.sites M)
            C (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu := by
  let A := (FH K hK).slice 0
  obtain ⟨cap, hcap, prepare⟩ := lastMode_sampledPhysicalReadoutsFor_of_compensatedFamily
    A hexistence hparity W hW activity extExponent extBound hExtBound
    (hmsosCoefficientRgMarkedEnvelopeFamily (expandedSlopes K hK) (expandedSlopes_positive K hK))
  refine ⟨⟨cap, hcap⟩, fun S => ?_⟩
  have hs (w : W) : (S.exactZero w).s₀.val = S.s.val := congrArg Subtype.val (S.s_eq w)
  obtain ⟨Cfast, aRow, Mrow, hCfast, haRow, hMrow, hfast, hrow⟩ :=
    witnessMovingFastAndWeightedMass_uniform W hW (fun w => (S.exactZero w).toFast)
      S.s.val 3 1 S.s.property (by norm_num) one_pos (fun w => (hs w).ge) S.chart_eq
      (fun w n k => by
        have hn : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        simpa only [one_pow, mul_one] using
          (lastMode_kasteleynSymbol_iteratedFDeriv_le_three w.val.toLiquidHoneycombWeights n k).trans
            (by nlinarith only [hn, sq_nonneg ((n.factorial : ℝ) - 1)]))
  obtain ⟨C, Cvac, _, trimRate, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hTrim, _, _, _, _, _, _, _, _, _, _, _, _, _, _, read⟩ :=
    prepare S.exactZero S.s hs S.chart_eq S.cut S.constants S.cut_eq S.externalExponent_le
      S.externalMass_le Cfast aRow Mrow hCfast haRow hMrow (fun w z k _ => hfast w z k)
      hrow S.sites S.κMax.val S.κMax.property S.scale_le S.support_le
  refine ⟨⟨Cvac.ρ, ⟨trimRate, hTrim⟩, ⟨trimRate, hTrim⟩⟩, rfl, fun MP hMP => ?_⟩
  obtain ⟨_, _, hc, hreserve, htrim, _⟩ := hMP
  obtain ⟨lo, Cr, Cu, hlo, hCr, hCu, hRead⟩ :=
    read MP hc hreserve S.s_le_one htrim S.family S.weights_eq S.covariance_eq S.exterior_eq
  exact ⟨lo, C, Cr, Cu, hlo, hCr, hCu, hRead⟩

/-- Select a member at each physical point from the common stopped
estimates. The reference temperature supplies only the off-tail default. -/
private theorem hmsosSampledPhysicalReadouts_select
    [LinearOrder FieldOccurrence]
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters) (C : JetFlowConstants)
    (lo Cr Cu : ℝ) (hlo : 0 < lo) (hCr : 0 ≤ Cr) (hCu : 0 ≤ Cu)
    (hRead : LastModeSampledStoppedReadoutsFor ((FH K hK).slice 0) W S.exactZero lo
      (fun _ hβ _ hξ w M => LastModeRealizedSampledMemberAt hβ hξ (S.family w) MP S.s.val S.sites M)
      C (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu)
    (hRealized : HmsosRealizedSampledMemberFamily K hK S MP) :
    Nonempty (LastModeSampledPhysicalReadoutFamily ((FH K hK).slice 0) W MP) := by
  let A := (FH K hK).slice 0
  let D := hmsosRgVerifiedCore (expandedSlopes K hK) (expandedSlopes_positive K hK)
  have hActive : ∀ᶠ β : ℝ in atTop, β ∈ A.betaRange := eventually_ge_atTop D.betaThreshold
  obtain ⟨β, hRealizedAt, hβ⟩ := (hRealized.and hActive).exists
  obtain ⟨member, hMember⟩ := lastMode_selectRealizedSampledFamily A S.exactZero S.family MP
    S.s.val S.sites β hβ (hRealizedAt hβ) hRealized
  exact ⟨⟨S.exactZero, S.s.val, lo, S.s.property, hlo, fun w => (congrArg Subtype.val (S.s_eq w)).ge,
    S.chart_eq, member, C, Cr, Cu, hCr, hCu, hRead.select member hMember⟩⟩

/-- Select one member from the prepared common estimates. -/
theorem hmsosSampledNormalization_prepare
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : Set NormalizedLiquidWeight)
    (hW : IsCompact W) (activity : {x : ℝ // 0 < x})
    (extExponent extBound : ℝ) (hExtBound : 0 < extBound) :
    ∃ cap : {x : ℝ // 0 < x},
      ∀ S : HmsosSampledNormalizationFirstStep W cap.val extExponent extBound,
      ∃ G : HmsosSampledNormalizationGuards,
      ∀ MP, G.Accepts S activity MP →
        HmsosRealizedSampledMemberFamily K hK S MP →
          Nonempty (LastModeSampledPhysicalReadoutFamily ((FH K hK).slice 0) W MP) := by
  let A := (FH K hK).slice 0
  obtain ⟨cap, prepare⟩ := hmsosSampledNormalization_prepareUniform
    hexistence hparity K hK W hW activity extExponent extBound hExtBound
  refine ⟨cap, fun S => ?_⟩
  obtain ⟨G, _, read⟩ := prepare S
  refine ⟨G, fun MP hMP hRealized => ?_⟩
  obtain ⟨lo, C, Cr, Cu, hlo, hCr, hCu, hRead⟩ := read MP hMP
  exact hmsosSampledPhysicalReadouts_select K hK S MP C lo Cr Cu hlo hCr hCu hRead hRealized

/-- The cap from the common ultraviolet and winding preflight. -/
@[expose] noncomputable def hmsosSampledNormalizationCutoffCap
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : Set NormalizedLiquidWeight)
    (hW : IsCompact W) (activity : {x : ℝ // 0 < x})
    (extExponent extBound : ℝ) (hExtBound : 0 < extBound) : {x : ℝ // 0 < x} :=
  (hmsosSampledNormalization_prepareUniform hexistence hparity K hK W hW
    activity extExponent extBound hExtBound).choose

/-- The guards from the preflight at the selected physical cutoff. -/
@[expose] noncomputable def hmsosSampledNormalizationGuards
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : Set NormalizedLiquidWeight)
    (hW : IsCompact W) (activity : {x : ℝ // 0 < x})
    (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
    (S : HmsosSampledNormalizationFirstStep W
      (hmsosSampledNormalizationCutoffCap hexistence hparity K hK W hW
        activity extExponent extBound hExtBound).val extExponent extBound) :
    HmsosSampledNormalizationGuards :=
  ((hmsosSampledNormalization_prepareUniform hexistence hparity K hK W hW
    activity extExponent extBound hExtBound).choose_spec S).choose

/-- The finite ultraviolet estimates use the torus-size cutoff at fixed
temperature. Only the initial trims constrain the temperature exponent. -/
theorem hmsosSampledNormalizationGuards_activityRate_eq_trimRate
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : Set NormalizedLiquidWeight)
    (hW : IsCompact W) (activity : {x : ℝ // 0 < x})
    (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
    (S : HmsosSampledNormalizationFirstStep W
      (hmsosSampledNormalizationCutoffCap hexistence hparity K hK W hW
        activity extExponent extBound hExtBound).val extExponent extBound) :
    let G := hmsosSampledNormalizationGuards hexistence hparity K hK W hW activity
      extExponent extBound hExtBound S
    G.activityRate = G.trimRate :=
  ((hmsosSampledNormalization_prepareUniform hexistence hparity K hK W hW
    activity extExponent extBound hExtBound).choose_spec S).choose_spec.1

/-- Read the common estimates at the very cutoff and guards of the
physical preflight. The eventual size cutoff precedes each realized
sampled member on that compensated first step. -/
theorem hmsosSampledPhysicalReadoutsFor_of_preflight
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : Set NormalizedLiquidWeight)
    (hW : IsCompact W) (activity : {x : ℝ // 0 < x})
    (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
    (S : HmsosSampledNormalizationFirstStep W
      (hmsosSampledNormalizationCutoffCap hexistence hparity K hK W hW
        activity extExponent extBound hExtBound).val extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters)
    (hMP : (hmsosSampledNormalizationGuards hexistence hparity K hK W hW activity
      extExponent extBound hExtBound S).Accepts S activity MP) :
    ∃ (lo : ℝ) (C : JetFlowConstants) (Cr Cu : ℝ), 0 < lo ∧ 0 ≤ Cr ∧ 0 ≤ Cu ∧
      LastModeSampledStoppedReadoutsFor ((FH K hK).slice 0) W S.exactZero lo
        (fun _ hβ _ hξ w M => LastModeRealizedSampledMemberAt hβ hξ (S.family w) MP S.s.val S.sites M)
        C (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu := by
  exact ((hmsosSampledNormalization_prepareUniform hexistence hparity K hK W hW
    activity extExponent extBound hExtBound).choose_spec S).choose_spec.2 MP hMP

/-- Apply the prepared estimates to a member family at the chosen
cutoff and shared scalar record. This passes the same member through the
UV seed, both trims and the terminal partition readout. -/
theorem hmsosSampledNormalizationOn_of_preparedMemberFamily
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : Set NormalizedLiquidWeight)
    (hW : IsCompact W) (activity : {x : ℝ // 0 < x})
    (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
    (S : HmsosSampledNormalizationFirstStep W
      (hmsosSampledNormalizationCutoffCap hexistence hparity K hK W hW
        activity extExponent extBound hExtBound).val extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters)
    (hMP : (hmsosSampledNormalizationGuards hexistence hparity K hK W hW activity
      extExponent extBound hExtBound S).Accepts S activity MP)
    (hRealizedSampledMember : HmsosRealizedSampledMemberFamily K hK S MP) :
    HmsosSampledNormalizationOn K hK W := by
  obtain ⟨lo, C, Cr, Cu, hlo, hCr, hCu, hRead⟩ :=
    hmsosSampledPhysicalReadoutsFor_of_preflight hexistence hparity K hK W hW activity
      extExponent extBound hExtBound S MP hMP
  obtain ⟨R⟩ := hmsosSampledPhysicalReadouts_select K hK S MP C lo Cr Cu hlo hCr hCu hRead
    hRealizedSampledMember
  obtain ⟨Dsp, Δ, hbound, _⟩ :=
    hmsosSampledNormalization_with_memberData_of_physicalReadouts hparity K hK W hW MP R
  exact ⟨Dsp, Δ, hbound⟩

/-- A compact physical selection with a realized sampled family at the
calculated UV and winding guards. The cutoff, fast family and matched
parameters precede the temperature, weight and chart parameter
(§5.5.2 [`sec:finite-volume-sources`]). -/
@[expose] def HmsosRealizedSampledPhysicalSelection
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput) : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W),
    ∃ (activity : {x : ℝ // 0 < x}) (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
      (S : HmsosSampledNormalizationFirstStep W
        (hmsosSampledNormalizationCutoffCap hexistence hparity K hK W hW
          activity extExponent extBound hExtBound).val extExponent extBound)
      (MP : CoefficientRgMatchedFlowParameters),
      (hmsosSampledNormalizationGuards hexistence hparity K hK W hW activity
        extExponent extBound hExtBound S).Accepts S activity MP ∧
      HmsosRealizedSampledMemberFamily K hK S MP

/-- The named compact physical selection gives the common stopped
readouts at its matched parameters (Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledPhysicalReadouts_of_realizedSampledPhysicalSelection
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hRealized : HmsosRealizedSampledPhysicalSelection hexistence hparity)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : Set NormalizedLiquidWeight)
    (hW : IsCompact W) :
    ∃ MP, Nonempty (LastModeSampledPhysicalReadoutFamily ((FH K hK).slice 0) W MP) := by
  obtain ⟨activity, extExponent, extBound, hExtBound, S, MP, hMP, hMember⟩ := hRealized K hK W hW
  obtain ⟨lo, C, Cr, Cu, hlo, hCr, hCu, hRead⟩ :=
    hmsosSampledPhysicalReadoutsFor_of_preflight hexistence hparity K hK W hW activity
      extExponent extBound hExtBound S MP hMP
  exact ⟨MP, hmsosSampledPhysicalReadouts_select K hK S MP C lo Cr Cu hlo hCr hCu hRead hMember⟩

/-- Conditional producer of the two-sided HMSOS normalization. The
common physical selection realizes the sampled member on the exact
compensated input. The lower bound uses a good twist and the upper
bound uses four-character reconstruction (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem hmsosCanonicalNormalizationBound_of_realizedSampledPhysicalSelection
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hRealized : HmsosRealizedSampledPhysicalSelection hexistence hparity) :
    HmsosCanonicalNormalizationBound := by
  intro K hK W hW
  obtain ⟨activity, extExponent, extBound, hExtBound, S, MP, hMP, hMember⟩ := hRealized K hK W hW
  exact hmsosSampledNormalizationOn_of_preparedMemberFamily hexistence hparity K hK W hW
    activity extExponent extBound hExtBound S MP hMP hMember

end TiltedIsing.Impl.Transfer
