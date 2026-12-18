-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationProducer
public import TiltedIsing.Impl.Transfer.LastModeF54SampledPhysicalFrame
import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationFastRows
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgMarkedEnvelopeTail
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantKasteleyn
import TiltedIsing.Impl.Transfer.WitnessMovingCompactFastUniform
import Mathlib.Tactic

/-! # Common numerical guards and framed readouts for the HMSOS sampled first step -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

/-- The vacuum degree available with the preselected calculus, before the
compact first step and its outer scale are fixed. -/
@[expose] def LastModeSampledFrameCalculus.degreeCeiling
    {H : ℝ} (B : LastModeSampledFrameCalculus H) : {r : ℝ // 1 < r} :=
  ⟨B.vacuum.ρ, by linarith only [B.flow.rho_ge_one, B.degree_le]⟩

/-- The reciprocal of the advance degree ceiling is an admissible trim
parameter. -/
@[expose] noncomputable def LastModeSampledFrameCalculus.trimParameter
    {H : ℝ} (B : LastModeSampledFrameCalculus H) : ConditionalRGDegreeParameter :=
  ⟨B.degreeCeiling.val⁻¹, inv_pos.mpr (zero_lt_one.trans B.degreeCeiling.property),
    inv_lt_one_of_one_lt₀ B.degreeCeiling.property⟩

/-- With the activity and calculus fixed, the degree guard holds at
every positive scale below a common positive cap. -/
theorem LastModeSampledFrameCalculus.exists_degreeScaleCap
    {H : ℝ} (B : LastModeSampledFrameCalculus H) {c : ℝ} (hc : 0 < c) :
    ∃ d > 0, ∀ s : ℝ, s ≤ d → 4 * B.degreeCeiling.val * Real.sqrt s ≤ c := by
  let a := 4 * B.degreeCeiling.val
  have ha : 0 < a := mul_pos (by norm_num) (zero_lt_one.trans B.degreeCeiling.property)
  refine ⟨(c / a) ^ 2, by positivity, fun s hs => ?_⟩
  calc
    a * Real.sqrt s ≤ a * Real.sqrt ((c / a) ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) ha.le
    _ = c := by rw [Real.sqrt_sq (div_nonneg hc.le ha.le), mul_div_cancel₀ _ ha.ne']

/-- Numerical guards at the selected first step. The calculi are supplied
before this step, so the pressure and UV selection cannot change them. -/
structure HmsosSampledNormalizationFrameGuards
    (W : Set NormalizedLiquidWeight) (Cf : FirstStepFamilyConstants) (activity : ℝ)
    {H : ℝ} (B : LastModeSampledFrameCalculus H) where
  trimRate : {r : ℝ // 0 < r}
  pressure : {p : ℝ // 0 < p}
  spatialCap : {x : ℝ // 0 < x}
  pressure_le : ∀ w ∈ W, pressure.val ≤ freeDimerPressure w.toLiquidHoneycombWeights
  exteriorCost_le :
    activity * lastMode_ultravioletExteriorCost Cf * Real.sqrt Cf.scale ≤ pressure.val / 128

/-- The flow calculus of the selected frame. -/
abbrev HmsosSampledNormalizationFrameGuards.flow
    {W : Set NormalizedLiquidWeight} {Cf : FirstStepFamilyConstants} {c H : ℝ}
    {B : LastModeSampledFrameCalculus H} (_G : HmsosSampledNormalizationFrameGuards W Cf c B) :=
  B.flow

/-- The vacuum calculus of the selected frame. -/
abbrev HmsosSampledNormalizationFrameGuards.vacuum
    {W : Set NormalizedLiquidWeight} {Cf : FirstStepFamilyConstants} {c H : ℝ}
    {B : LastModeSampledFrameCalculus H} (_G : HmsosSampledNormalizationFrameGuards W Cf c B) :=
  B.vacuum

/-- The frame at the selected first step retains the advance degree
ceiling. -/
theorem HmsosSampledNormalizationFrameGuards.vacuum_le_degreeCeiling
    {W : Set NormalizedLiquidWeight} {Cf : FirstStepFamilyConstants} {c H : ℝ}
    {B : LastModeSampledFrameCalculus H} (G : HmsosSampledNormalizationFrameGuards W Cf c B) :
    G.vacuum.ρ ≤ B.degreeCeiling.val :=
  le_rfl

/-- The advance degree condition gives the strict shell reserve at the
actual flow weight of the selected frame (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosSampledNormalizationFrameGuards.flowDegreeReserve
    {W : Set NormalizedLiquidWeight} {Cf : FirstStepFamilyConstants} {c H s : ℝ}
    {B : LastModeSampledFrameCalculus H} (G : HmsosSampledNormalizationFrameGuards W Cf c B)
    (hs : 0 < s) (h : 4 * B.degreeCeiling.val * Real.sqrt s ≤ c) :
    (5 / 2 : ℝ) * G.flow.ρ * Real.sqrt s < c := by
  have hdiff : (5 / 2 : ℝ) * G.flow.ρ < 4 * B.degreeCeiling.val := by
    change (5 / 2 : ℝ) * B.flow.ρ < 4 * B.vacuum.ρ
    linarith only [B.degree_le, B.flow.rho_ge_one]
  exact (mul_lt_mul_of_pos_right hdiff (Real.sqrt_pos.2 hs)).trans_le h

/-- The cutoff cap, pressure floor and exterior decay rate available
before choosing the stopped calculus or the physical first step. -/
structure HmsosSampledNormalizationFrameNumerics where
  cutoff : {d : ℝ // 0 < d}
  pressure : {p : ℝ // 0 < p}
  exteriorRate : {r : ℝ // 0 < r}

/-- A positive normalized rate for each row and a positive lower bound on
the cutoff in units of the outer scale give one spatial cap for the
calculus, chosen before the outer scale. -/
theorem HmsosSampledNormalizationFrameNumerics.exists_spatialCap
    (N : HmsosSampledNormalizationFrameNumerics) {row exterior support : ℝ}
    (hRow : 0 < row) (hExterior : 0 < exterior) (hSupport : 0 < support) :
    ∃ κMax > 0, ∀ {Cf : FirstStepFamilyConstants} {s κ : ℝ},
      s ≤ 1 → 0 ≤ κ → κ ≤ κMax →
      row * Real.sqrt s ≤ Cf.rowExponent →
      exterior * Real.sqrt s ≤ Cf.externalExponent →
      support * s ≤ Cf.scale →
      LastModeSampledSpatialBudget Cf N.pressure.val N.exteriorRate.val Cf.rowExponent s κ := by
  let cap := min (min (row / 16) (exterior / 16))
    (min (N.exteriorRate.val * Real.sqrt support / 4) (min (1 / 16) (N.pressure.val / 384)))
  have hcap : 0 < cap := by
    unfold cap
    exact lt_min (lt_min (by positivity) (by positivity)) (lt_min
      (by positivity [N.exteriorRate.property]) (lt_min (by norm_num) (by positivity [N.pressure.property])))
  refine ⟨cap, hcap, fun {Cf s κ} hs hκ hκMax hrow hext hcut => ?_⟩
  have hκrow : 16 * κ ≤ row := by
    have h := hκMax.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith only [h]
  have hκext : 16 * κ ≤ exterior := by
    have h := hκMax.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith only [h]
  have hκcut : 4 * κ ≤ N.exteriorRate.val * Real.sqrt support := by
    have h := hκMax.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [h]
  have hκone : 16 * κ ≤ 1 := by
    have h := hκMax.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith only [h]
  have hκpress : 384 * κ ≤ N.pressure.val := by
    have h := hκMax.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [h]
  have hr := (mul_le_mul_of_nonneg_right hκrow (Real.sqrt_nonneg s)).trans hrow
  have he := (mul_le_mul_of_nonneg_right hκext (Real.sqrt_nonneg s)).trans hext
  have hd := Real.sqrt_le_sqrt hcut
  rw [Real.sqrt_mul hSupport.le] at hd
  refine ⟨hs, hκ, hr, he, ?_, ?_, hκone, hκpress⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith only [hκ]) (Real.sqrt_nonneg s)).trans hr
  · calc
      _ ≤ (N.exteriorRate.val * Real.sqrt support) * Real.sqrt s :=
        mul_le_mul_of_nonneg_right hκcut (Real.sqrt_nonneg s)
      _ = N.exteriorRate.val * (Real.sqrt support * Real.sqrt s) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hd N.exteriorRate.property.le

/-- The exterior cutoff cap is fixed before the first step. Use the
preselected calculus and its degree ceiling for the actual framed readout.
At the selected step only the UV spatial and temperature guards remain,
along with applicability of the common shell bounds. -/
theorem hmsosSampledNormalizationFrame_prepare_of_externalInputs_and_calculus
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : Set NormalizedLiquidWeight)
    (hW : IsCompact W) (activity : {x : ℝ // 0 < x})
    (extExponent extBound : ℝ) (hExtBound : 0 < extBound) :
    ∃ N : HmsosSampledNormalizationFrameNumerics,
      ∀ (B : LastModeSampledFrameCalculus ((FH K hK).slice 0).shapeConstant)
        (S : HmsosSampledNormalizationFirstStep W N.cutoff.val extExponent extBound),
      ∃ G : HmsosSampledNormalizationFrameGuards W S.constants activity.val B,
      G.pressure = N.pressure ∧
      (∀ κ, LastModeSampledSpatialBudget S.constants N.pressure.val N.exteriorRate.val
        S.constants.rowExponent S.s.val κ → κ ≤ G.spatialCap.val) ∧
      (
      G.flow.κ ≤ G.spatialCap.val → B.Supports S.exactZero S.s →
      ∀ (MP : CoefficientRgMatchedFlowParameters), MP.c = activity →
        4 * B.degreeCeiling.val * Real.sqrt S.s.val ≤ MP.c.val → MP.cd < G.trimRate.val →
        ∃ Cr Cu : ℝ, 0 ≤ Cr ∧ 0 ≤ Cu ∧
          LastModeSampledStoppedReadoutsWithFrameFor ((FH K hK).slice 0) W S.exactZero B.lo
            (fun _ hβ _ hξ w M =>
              LastModeRealizedSampledMemberAt hβ hξ (S.family w) MP S.s.val S.sites M)
            G.flow (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu) := by
  let A := (FH K hK).slice 0
  obtain ⟨cap, hcap, p, extRate, hp, hExtRate, prepare⟩ :=
    lastMode_sampledPhysicalReadoutsWithFrameFor_of_compensatedFamily_and_shells
      A hexistence hparity W hW activity extExponent extBound hExtBound
      (hmsosCoefficientRgMarkedEnvelopeFamily (expandedSlopes K hK) (expandedSlopes_positive K hK))
  refine ⟨⟨⟨cap, hcap⟩, ⟨p, hp⟩, ⟨extRate, hExtRate⟩⟩, fun B S => ?_⟩
  have hs (w : W) : (S.exactZero w).s₀.val = S.s.val := congrArg Subtype.val (S.s_eq w)
  obtain ⟨Cfast, _, _, hCfast, _, _, hfast, _⟩ :=
    witnessMovingFastAndWeightedMass_uniform W hW (fun w => (S.exactZero w).toFast)
      S.s.val 3 1 S.s.property (by norm_num) one_pos (fun w => (hs w).ge) S.chart_eq
      (fun w n k => by
        have hn : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        simpa only [one_pow, mul_one] using
          (lastMode_kasteleynSymbol_iteratedFDeriv_le_three w.val.toLiquidHoneycombWeights n k).trans
            (by nlinarith only [hn, sq_nonneg ((n.factorial : ℝ) - 1)]))
  obtain ⟨trimRate, κCap, hTrim, hκCap, hpress, hCost, hSpatial, read⟩ :=
    prepare B S.exactZero S.s hs S.chart_eq S.cut S.constants S.cut_eq S.externalExponent_le
      S.externalMass_le Cfast S.constants.rowExponent S.constants.rowMass hCfast
      S.constants.rowExponent_pos S.constants.rowMass_pos (fun w z k _ => hfast w z k)
      S.fastRows S.sites S.scale_le S.support_le
  refine ⟨⟨⟨trimRate, hTrim⟩, ⟨p, hp⟩, ⟨κCap, hκCap⟩, hpress, hCost⟩,
    rfl, hSpatial, fun hκ hShells MP hc hReserve hRate => ?_⟩
  have hε : B.vacuum.ρ ≤ B.trimParameter.val⁻¹ := by
    change B.vacuum.ρ ≤ (B.degreeCeiling.val⁻¹)⁻¹
    rw [inv_inv]
    exact le_rfl
  have hTrimReserve : 4 / B.trimParameter.val * Real.sqrt S.s.val ≤ MP.c.val := by
    change 4 / B.degreeCeiling.val⁻¹ * Real.sqrt S.s.val ≤ MP.c.val
    simpa only [div_inv_eq_mul] using hReserve
  exact read hκ hShells MP hc B.trimParameter hε hTrimReserve S.s_le_one hRate
    S.family S.weights_eq S.covariance_eq S.exterior_eq

/-- The preflight bounds used to choose the spatial and degree constants
before the small outer scale. -/
@[expose] noncomputable def hmsosSampledNormalizationFrameNumerics
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : Set NormalizedLiquidWeight)
    (hW : IsCompact W) (activity : {x : ℝ // 0 < x})
    (extExponent extBound : ℝ) (hExtBound : 0 < extBound) : HmsosSampledNormalizationFrameNumerics :=
  (hmsosSampledNormalizationFrame_prepare_of_externalInputs_and_calculus hexistence hparity K hK W hW
    activity extExponent extBound hExtBound).choose

/-- The framed preflight cutoff cap available before the compact physical
first step is selected. -/
@[expose] noncomputable def hmsosSampledNormalizationFrameCutoffCap
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : Set NormalizedLiquidWeight)
    (hW : IsCompact W) (activity : {x : ℝ // 0 < x})
    (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
    (_B : LastModeSampledFrameCalculus ((FH K hK).slice 0).shapeConstant) : {x : ℝ // 0 < x} :=
  (hmsosSampledNormalizationFrameNumerics hexistence hparity K hK W hW
    activity extExponent extBound hExtBound).cutoff

/-- Read the numerical guards at the selected compact first step while
retaining both preselected calculi. -/
@[expose] noncomputable def hmsosSampledNormalizationFrameGuards
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : Set NormalizedLiquidWeight)
    (hW : IsCompact W) (activity : {x : ℝ // 0 < x})
    (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
    (B : LastModeSampledFrameCalculus ((FH K hK).slice 0).shapeConstant)
    (S : HmsosSampledNormalizationFirstStep W
      (hmsosSampledNormalizationFrameCutoffCap hexistence hparity K hK W hW
        activity extExponent extBound hExtBound B).val extExponent extBound) :
    HmsosSampledNormalizationFrameGuards W S.constants activity.val B :=
  ((hmsosSampledNormalizationFrame_prepare_of_externalInputs_and_calculus hexistence hparity K hK W hW
    activity extExponent extBound hExtBound).choose_spec B S).choose

/-- Discharge the selected preflight's spatial guard using the pressure
and exterior bounds already chosen before the first step. -/
theorem hmsosSampledNormalizationFrame_spatialCap_of_budget
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : Set NormalizedLiquidWeight)
    (hW : IsCompact W) (activity : {x : ℝ // 0 < x})
    (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
    (B : LastModeSampledFrameCalculus ((FH K hK).slice 0).shapeConstant)
    (S : HmsosSampledNormalizationFirstStep W
      (hmsosSampledNormalizationFrameCutoffCap hexistence hparity K hK W hW
        activity extExponent extBound hExtBound B).val extExponent extBound) :
    let N := hmsosSampledNormalizationFrameNumerics hexistence hparity K hK W hW
      activity extExponent extBound hExtBound
    let G := hmsosSampledNormalizationFrameGuards hexistence hparity K hK W hW
      activity extExponent extBound hExtBound B S
    LastModeSampledSpatialBudget S.constants N.pressure.val N.exteriorRate.val
      S.constants.rowExponent S.s.val B.flow.κ → G.flow.κ ≤ G.spatialCap.val := by
  intro N G h
  exact ((hmsosSampledNormalizationFrame_prepare_of_externalInputs_and_calculus hexistence hparity
    K hK W hW activity extExponent extBound hExtBound).choose_spec B S).choose_spec.2.1 _ h

/-- Choose a spatial threshold before the calculus and the physical first
step. At the selected first step the normalized row and cutoff bounds
discharge the spatial guard of the actual preflight frame. -/
theorem hmsosSampledNormalizationFrame_exists_spatialCap_of_scaledRows
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : Set NormalizedLiquidWeight)
    (hW : IsCompact W) (activity : {x : ℝ // 0 < x})
    (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
    {row exterior support : ℝ} (hRow : 0 < row) (hExterior : 0 < exterior)
    (hSupport : 0 < support) :
    ∃ κMax > 0, ∀ (B : LastModeSampledFrameCalculus ((FH K hK).slice 0).shapeConstant)
      (S : HmsosSampledNormalizationFirstStep W
        (hmsosSampledNormalizationFrameCutoffCap hexistence hparity K hK W hW
          activity extExponent extBound hExtBound B).val extExponent extBound),
      B.flow.κ ≤ κMax →
      row * Real.sqrt S.s.val ≤ S.constants.rowExponent →
      exterior * Real.sqrt S.s.val ≤ S.constants.externalExponent →
      support * S.s.val ≤ S.constants.scale →
      let G := hmsosSampledNormalizationFrameGuards hexistence hparity K hK W hW
        activity extExponent extBound hExtBound B S
      G.flow.κ ≤ G.spatialCap.val := by
  let N := hmsosSampledNormalizationFrameNumerics hexistence hparity K hK W hW
    activity extExponent extBound hExtBound
  obtain ⟨κMax, hMax, hSpatial⟩ := N.exists_spatialCap hRow hExterior hSupport
  refine ⟨κMax, hMax, fun B S hκ hrow hext hcut => ?_⟩
  exact hmsosSampledNormalizationFrame_spatialCap_of_budget hexistence hparity K hK W hW
    activity extExponent extBound hExtBound B S
    (hSpatial S.s_le_one B.flow.κ_pos.le hκ hrow hext hcut)

/-- At the preflight's guards, every admissible physical member has a
framed stopped readout on the same compact first step. -/
theorem hmsosSampledPhysicalReadoutsWithFrameFor_of_preflight
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : Set NormalizedLiquidWeight)
    (hW : IsCompact W) (activity : {x : ℝ // 0 < x})
    (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
    (B : LastModeSampledFrameCalculus ((FH K hK).slice 0).shapeConstant)
    (S : HmsosSampledNormalizationFirstStep W
      (hmsosSampledNormalizationFrameCutoffCap hexistence hparity K hK W hW
        activity extExponent extBound hExtBound B).val extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters) (hc : MP.c = activity) :
    let G := hmsosSampledNormalizationFrameGuards hexistence hparity K hK W hW
      activity extExponent extBound hExtBound B S
    G.flow.κ ≤ G.spatialCap.val → B.Supports S.exactZero S.s →
    4 * B.degreeCeiling.val * Real.sqrt S.s.val ≤ MP.c.val → MP.cd < G.trimRate.val →
    ∃ Cr Cu : ℝ, 0 ≤ Cr ∧ 0 ≤ Cu ∧
      LastModeSampledStoppedReadoutsWithFrameFor ((FH K hK).slice 0) W S.exactZero B.lo
        (fun _ hβ _ hξ w M => LastModeRealizedSampledMemberAt hβ hξ (S.family w) MP S.s.val S.sites M)
        G.flow (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu := by
  intro G hκ hShells
  exact ((hmsosSampledNormalizationFrame_prepare_of_externalInputs_and_calculus hexistence hparity
    K hK W hW activity extExponent extBound hExtBound).choose_spec B S).choose_spec.2.2 hκ hShells MP hc

end TiltedIsing.Impl.Transfer
