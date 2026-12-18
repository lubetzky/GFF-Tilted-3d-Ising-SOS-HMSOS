-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationProducer
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedRate
import TiltedIsing.Impl.RG.CoefficientRgSampledPhysicalConstants
import TiltedIsing.Impl.RG.CoefficientSplitting
import Mathlib.Tactic

/-! # Normalization at the realized sampled member -/

public section
namespace TiltedIsing.Impl.Transfer
open RG Dimers Lozenge Filter

/-- The tuned history is the causal history of the same sampled member. -/
private theorem tunedHistoryAt_of_sampledMatchedMember
    [LinearOrder FieldOccurrence] {D : AdaptedInfraredCutoffData}
    (MP : CoefficientRgMatchedFlowParameters) {F : RGAdmissible (ℝ × ℝ)}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : ℝ × ℝ}
    {hξ : ξ ∈ F.parameterRange} {w : LiquidHoneycombWeights}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ)
    (h : O.IsMatchedFlowMember MP F β hβ ξ hξ w) :
    LastModeSampledTunedHistoryAt D O.initialInteraction O.flow.history MP β := by
  obtain ⟨hβO, -, hCd, hcd, -, -, -, hBounds, -, hCausal, -⟩ := h
  have hd : O.dBeta = coefficientRgMovingScale MP.Cd MP.cd β := by
    rw [O.dBeta_eq, hCd, hcd, hβO]
    rfl
  obtain ⟨-, hFlow, hLimit, hRatio⟩ := hBounds
  obtain ⟨t, x, hReal, hStep, hInit, hH, -, hZ, -⟩ := hCausal
  apply lastMode_sampledTunedHistoryAt_of_causalRatio D O.initialInteraction O.flow.history
    MP β O.referenceNormalization O.referenceNormalization_pos O.flow.lambdaLimit
  · rw [hH]
    exact hZ
  · rw [hH]
    exact hReal
  · rw [hH]
    dsimp only
    intro j
    simpa only [sourceSampledCausalCriticalBeta, coefficientRgSampledIntegratedKernel] using hStep j
  · rw [hH]
    exact hInit
  · simpa only [hd] using hRatio
  · simpa only [hd] using hFlow
  · simpa only [hd] using hLimit

private theorem sampledMember_tie_at_exactZero
    [LinearOrder FieldOccurrence] {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {w : LiquidHoneycombWeights}
    {s t : {u : ℝ // 0 < u}} {b d : ℝ} {a c r : {u : ℝ // 0 < u}}
    {C : FirstStepFamilyConstants}
    {K : FirstStepFamilyData (DressedSourceParameter s.val b) C}
    {K' : FirstStepFamilyData (DressedSourceParameter t.val d) C}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ)
    (hs : s = t) (hb : b = d) (hK : HEq K K')
    (htie : O.TiedToMatchedMemberAt F β hβ ξ hξ w s b a c r C K) :
    O.TiedToMatchedMemberAt F β hβ ξ hξ w t d a c r C K' := by
  subst t d
  cases hK
  exact htie

/-- The specified first-step tie supplies the compensated input and the
realized member on its original chart and causal history. -/
theorem lastMode_realizedSampledMemberAt_of_I103Tie
    [LinearOrder FieldOccurrence] {D : AdaptedInfraredCutoffData}
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange}
    (w : LiquidHoneycombWeights) (MP : CoefficientRgMatchedFlowParameters)
    (E : DressedDispersionSourceExactZeroFamily) (hE : E.source.chart = kasteleynFamilyChart w)
    (hs : MP.s₀ = E.s₀) (hb : MP.bStar = E.bStar)
    {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter MP.s₀.val MP.bStar) C)
    (KE : FirstStepFamilyData (DressedSourceParameter E.s₀.val E.bStar) C)
    (hK : HEq K KE) (sites : ℕ ≃ HexCoord)
    (O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ)
    (hmember : O.IsMatchedFlowMember MP F β hβ ξ hξ w)
    (htie : O.TiedToMatchedMemberAt F β hβ ξ hξ w MP.s₀ MP.bStar MP.a MP.c MP.r C K) :
    ∃ M : LastModeSampledNormalizationMember E,
      LastModeRealizedSampledMemberAt hβ hξ KE MP E.s₀.val sites M ∧ M.chart = D ∧
      M.history = O.flow.history ∧
      HEq M.interaction O.initialInteraction := by
  have ht := sampledMember_tie_at_exactZero O hs hb hK htie
  obtain ⟨hpos, Wt, hfast, hbfast, L, packing, z, _, _, _, _, _, _, hscale,
    hpoints, hsymbol, hlinear, hmatrix, hprofile, hp, hinit⟩ := ht
  obtain ⟨Q⟩ := propFermionInputCoefficientSplitting F β hβ ξ hξ
  obtain ⟨hanchor, hV⟩ := hinit Q sites
  let fast := kasteleynMovingFastFamilyOf w Wt E.s₀ E.bStar hpos hfast hbfast
  have hchart : S2PhysicalChart fast z D :=
    ⟨Subtype.ext hscale, hpoints.symm, hsymbol, hlinear, hmatrix, hprofile⟩
  have hOuter : infraredScale D.shell 0 = E.s₀.val := by simp [infraredScale, hscale]
  obtain ⟨M, hM, _, hD, hHistory, hInteraction⟩ := lastMode_realizedSampledMemberAt_of_physicalFastChart
    Q L packing w MP E hE hs.symm fast rfl rfl z z rfl KE sites D
    O.initialInteraction O.flow.history hp hanchor (hOuter.symm ▸ hV) hchart
    (tunedHistoryAt_of_sampledMatchedMember MP O hmember)
  exact ⟨M, hM, hD, hHistory, hInteraction⟩

/-- Pointwise port retaining the displayed compensated input. -/
theorem lastMode_realizedSampledMemberAt_of_I103
    [LinearOrder FieldOccurrence] {D : AdaptedInfraredCutoffData}
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange}
    (w : LiquidHoneycombWeights) (MP : CoefficientRgMatchedFlowParameters)
    (E : DressedDispersionSourceExactZeroFamily) (hE : E.source.chart = kasteleynFamilyChart w)
    (hs : MP.s₀ = E.s₀) (hb : MP.bStar = E.bStar)
    {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter MP.s₀.val MP.bStar) C)
    (KE : FirstStepFamilyData (DressedSourceParameter E.s₀.val E.bStar) C)
    (hK : HEq K KE) (sites : ℕ ≃ HexCoord)
    (U : JetKernel D.shell.p) (y : DressedSourceParameter MP.s₀.val MP.bStar)
    (O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ)
    (hmember : O.IsMatchedFlowMember MP F β hβ ξ hξ w)
    (hInitial : O.InitialFromCompensated U MP.s₀.val y.val)
    (htie : O.TiedToMatchedMemberAt F β hβ ξ hξ w MP.s₀ MP.bStar MP.a MP.c MP.r C K) :
    ∃ M : LastModeSampledNormalizationMember E,
      LastModeRealizedSampledMemberAt hβ hξ KE MP E.s₀.val sites M ∧ M.chart = D ∧
      M.history = O.flow.history ∧
      HEq M.interaction (coefficientRgCompensatedInitialInteraction U MP.s₀.val y.val) := by
  obtain ⟨M, hM, hChart, hHistory, hInteraction⟩ :=
    lastMode_realizedSampledMemberAt_of_I103Tie w MP E hE hs hb K KE hK sites O hmember htie
  exact ⟨M, hM, hChart, hHistory, hInteraction.trans (heq_of_eq hInitial)⟩

/-- A compact weight lift and the tie to the selected first step realize
an arbitrary displayed symbol at that step. Equality holds at every
momentum, including the full momentum square required. -/
theorem hmsosI103SampledDispersionRealized_of_lift_and_firstStepTie
    [LinearOrder FieldOccurrence] {D : AdaptedInfraredCutoffData}
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange}
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters) (hs : MP.s₀ = S.s) (hb : MP.bStar = S.b.val)
    {w : LiquidHoneycombWeights} (v : W) (hw : v.val.toLiquidHoneycombWeights = w)
    (P : PhysicalDispersionSetup) (hSymbol : ∀ k, D.shell.D k = physicalDressedDispersion P k)
    (O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ)
    (hMember : O.IsMatchedFlowMember MP F β hβ ξ hξ w)
    (hTie : O.TiedToMatchedMemberAt F β hβ ξ hξ w MP.s₀ MP.bStar MP.a MP.c MP.r
      S.constants (S.familyAt v MP.s₀ MP.bStar hs.symm hb.symm)) :
    ∃ M : LastModeSampledNormalizationMember (S.exactZero v),
      LastModeRealizedSampledMemberAt hβ hξ (S.family v) MP S.s.val S.sites M ∧
      ∀ k, physicalDressedDispersion P k = physicalDressedDispersion ((S.exactZero v).physicalSetup M.param) k := by
  subst w
  obtain ⟨M, hM, hChart, _, _⟩ :=
    lastMode_realizedSampledMemberAt_of_I103Tie v.val.toLiquidHoneycombWeights MP (S.exactZero v)
      (S.chart_eq v) (hs.trans (S.s_eq v).symm) (hb.trans (S.b_eq v).symm) _ (S.family v)
      (S.familyAt_heq v MP.s₀ MP.bStar hs.symm hb.symm) S.sites O hMember hTie
  refine ⟨M, ?_, fun k => (hSymbol k).symm.trans ?_⟩
  · simpa only [S.s_eq v] using hM
  · exact congrFun ((congrArg (fun C => C.shell.D) hChart).symm.trans M.symbol_eq) k

/-- Compact realization of sampled member with the same first-step
family and matched scalars required by the HMSOS normalization producer. -/
@[expose] def HmsosRealizedI103SampledPhysicalSelection
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput) : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W),
    ∃ (activity : {x : ℝ // 0 < x}) (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
      (S : HmsosSampledNormalizationFirstStep W
        (hmsosSampledNormalizationCutoffCap hexistence hparity K hK W hW
          activity extExponent extBound hExtBound).val extExponent extBound)
      (MP : CoefficientRgMatchedFlowParameters),
      ∃ hMP : (hmsosSampledNormalizationGuards hexistence hparity K hK W hW activity
        extExponent extBound hExtBound S).Accepts S activity MP,
      let F := (FH K hK).slice 0
      ∀ᶠ β : ℝ in atTop,
        ∀ (hβ : β ∈ F.betaRange) ξ (hξ : ξ ∈ F.parameterRange) (w : W),
        let KF := S.familyAt w MP.s₀ MP.bStar hMP.1.symm hMP.2.1.symm
        ∃ (D : AdaptedInfraredCutoffData) (U : JetKernel D.shell.p)
          (y : DressedSourceParameter MP.s₀.val MP.bStar)
          (O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ),
          O.IsMatchedFlowMember MP F β hβ ξ hξ w.val.toLiquidHoneycombWeights ∧
          O.InitialFromCompensated U MP.s₀.val y.val ∧
          O.TiedToMatchedMemberAt F β hβ ξ hξ w.val.toLiquidHoneycombWeights
            MP.s₀ MP.bStar MP.a MP.c MP.r S.constants KF

/-- A compact realization of the signed sampled members supplies
the selection premise at the same cutoff and scalar record. -/
theorem hmsosRealizedSampledPhysicalSelection_of_I103
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hRealized : HmsosRealizedI103SampledPhysicalSelection hexistence hparity) :
    HmsosRealizedSampledPhysicalSelection hexistence hparity := by
  intro K hK W hW
  obtain ⟨activity, extExponent, extBound, hExtBound, S, MP, hMP, hFamily⟩ :=
    hRealized K hK W hW
  refine ⟨activity, extExponent, extBound, hExtBound, S, MP, hMP, ?_⟩
  filter_upwards [hFamily] with β hβFamily
  intro hβ ξ hξ w
  obtain ⟨D, U, y, O, hMember, hInitial, hTie⟩ := hβFamily hβ ξ hξ w
  obtain ⟨M, hM, -⟩ := lastMode_realizedSampledMemberAt_of_I103 w.val.toLiquidHoneycombWeights MP
    (S.exactZero w) (S.chart_eq w) (hMP.1.trans (S.s_eq w).symm)
    (hMP.2.1.trans (S.b_eq w).symm) _
    (S.family w) (S.familyAt_heq w MP.s₀ MP.bStar hMP.1.symm hMP.2.1.symm)
    S.sites U y O hMember hInitial hTie
  simpa only [S.s_eq w] using Exists.intro M hM

/-- Choose the shared temperature and spatial rates and winding amplitude.
The degree reserve is a condition on the selected cutoff and activity;
changing the temperature exponent leaves that reserve fixed. -/
theorem hmsosI103SampledPhysicalConstants_of_degreeReserve
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (G : HmsosSampledNormalizationGuards) (activity : {x : ℝ // 0 < x})
    (MP₀ : CoefficientRgMatchedFlowParameters)
    (hs : MP₀.s₀ = S.s) (hb : MP₀.bStar = S.b.val) (hc : MP₀.c = activity)
    (hreserve : 4 * G.vacuumDegree * Real.sqrt S.s.val ≤ activity.val)
    {H cstar trimRate a cB BB bB Cuv cUV Buv bUV η : ℝ}
    (hH : 0 < H) (hcstar : 0 < cstar) (hTrim : 0 < trimRate)
    (ha : 0 < a) (hcB : 0 < cB) (hBB : 0 ≤ BB) (hbB : 0 < bB)
    (hCuv : 0 ≤ Cuv) (hcUV : 0 < cUV) (hBuv : 0 ≤ Buv) (hbUV : 0 < bUV)
    (hη : 0 < η) :
    ∃ (cd : ℝ) (hcd : 0 < cd) (uvRate B : ℝ),
      let MP := { MP₀ with cd := cd, cd_pos := hcd }
      let s := MP.s₀.val
      let aExceptional := 2 * η * min cstar (18 * H)⁻¹
      G.Accepts S activity MP ∧ 0 < uvRate ∧ 0 < B ∧ MP.cd < trimRate ∧
      MP.cd ≤ min bB (min cUV bUV) ∧
      uvRate ≤ min (min cB a / Real.sqrt (6 * H * s)) (aExceptional / Real.sqrt s) ∧
      (s ^ 2)⁻¹ * (BB + Cuv + Buv) ≤ B * MP.Cd ∧
      ∀ β : ℝ, 0 ≤ β →
        coefficientRgMovingScale MP₀.Cd MP₀.cd β ≤ coefficientRgMovingScale MP.Cd MP.cd β := by
  let ceiling := min trimRate (min G.trimRate.val G.activityRate.val)
  have hCeiling : 0 < ceiling := lt_min hTrim (lt_min G.trimRate.property G.activityRate.property)
  obtain ⟨cd, hcd, uvRate, B, hu, hB, hRate, hTemperature, hVolume, hAmplitude, hMonotone⟩ :=
    coefficientRgSampledPhysicalConstants_of_producerRates MP₀ hH hcstar hCeiling
      ha hcB hBB hbB hCuv hcUV hBuv hbUV hη
  refine ⟨cd, hcd, uvRate, B, ?_, hu, hB, hRate.trans_le (min_le_left _ _),
    hTemperature, hVolume, hAmplitude, hMonotone⟩
  refine ⟨hs, hb, hc, ?_, hRate.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
    hRate.le.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  exact (congrArg Subtype.val hc).symm ▸ hreserve

/-- The implication in the normalization preflight admits a witness with
an unpayable degree reserve. A bound on the selected vacuum degree needs
information beyond the preflight implication. -/
theorem hmsosSampledNormalizationPreflight_exists_infeasibleGuards
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (activity : {x : ℝ // 0 < x}) (P : CoefficientRgMatchedFlowParameters → Prop) :
    ∃ G : HmsosSampledNormalizationGuards,
      (∀ MP, G.Accepts S activity MP → P MP) ∧
      (∀ MP, ¬ G.Accepts S activity MP) := by
  let u := 4 * Real.sqrt S.s.val
  have hu : 0 < u := mul_pos (by norm_num) (Real.sqrt_pos.2 S.s.property)
  let G : HmsosSampledNormalizationGuards :=
    ⟨activity.val / u + 1, ⟨1, one_pos⟩, ⟨1, one_pos⟩⟩
  have hinfeasible (MP : CoefficientRgMatchedFlowParameters) : ¬ G.Accepts S activity MP := by
    rintro ⟨_, _, hc, hreserve, _, _⟩
    change 4 * (activity.val / u + 1) * Real.sqrt S.s.val ≤ MP.c.val at hreserve
    rw [hc, mul_comm 4, mul_assoc] at hreserve
    change (activity.val / u + 1) * u ≤ activity.val at hreserve
    rw [add_mul, div_mul_cancel₀ _ hu.ne', one_mul] at hreserve
    linarith only [hreserve, hu]
  exact ⟨G, fun MP h => (hinfeasible MP h).elim, hinfeasible⟩

/-- Realization at one compact first-step record, retaining the literal
member, its compensated endpoint and the tie to that record. -/
@[expose] def HmsosI103SampledMembersAt
    [LinearOrder FieldOccurrence]
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (MP₀ : CoefficientRgMatchedFlowParameters)
    (hs : MP₀.s₀ = S.s) (hb : MP₀.bStar = S.b.val) : Prop :=
  let F := (FH K hK).slice 0
  ∀ᶠ β : ℝ in atTop,
    ∀ (hβ : β ∈ F.betaRange) ξ (hξ : ξ ∈ F.parameterRange) (w : W),
    let KF := S.familyAt w MP₀.s₀ MP₀.bStar hs.symm hb.symm
    ∃ (D : AdaptedInfraredCutoffData) (U : JetKernel D.shell.p)
      (y : DressedSourceParameter MP₀.s₀.val MP₀.bStar)
      (O : CoefficientRgSampledMatchedBulkFlowOutput D MP₀.κ MP₀.ρ),
      O.IsMatchedFlowMember MP₀ F β hβ ξ hξ w.val.toLiquidHoneycombWeights ∧
      O.InitialFromCompensated U MP₀.s₀.val y.val ∧
      O.TiedToMatchedMemberAt F β hβ ξ hξ w.val.toLiquidHoneycombWeights
        MP₀.s₀ MP₀.bStar MP₀.a MP₀.c MP₀.r S.constants KF

/-- The compact first step, degree reserve and realized base family, with
the exponent supplied by the common comparison. The base family keeps
the original first-step record and the coefficient and normalization
histories at the original exponent. -/
@[expose] def HmsosI103RatePreparedPhysicalSelection
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput) : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W),
    ∃ (activity : {x : ℝ // 0 < x}) (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
      (S : HmsosSampledNormalizationFirstStep W
        (hmsosSampledNormalizationCutoffCap hexistence hparity K hK W hW
          activity extExponent extBound hExtBound).val extExponent extBound)
      (MP₀ : CoefficientRgMatchedFlowParameters),
    ∃ (hs : MP₀.s₀ = S.s) (hb : MP₀.bStar = S.b.val),
      MP₀.c = activity ∧
      let G := hmsosSampledNormalizationGuards hexistence hparity K hK W hW activity
        extExponent extBound hExtBound S
      4 * G.vacuumDegree * Real.sqrt S.s.val ≤ activity.val ∧
      (∃ cd : ℝ, 0 < cd ∧ cd ≤ MP₀.cd ∧ cd < min G.trimRate.val G.activityRate.val) ∧
      HmsosI103SampledMembersAt K hK S MP₀ hs hb

/-- The literal sampled members at the selected first step survive a
relaxation of the common temperature exponent. The compensated initial
interaction and its exact first-step tie are preserved. -/
theorem hmsosI103SampledMembersAt_of_baseRate
    [LinearOrder FieldOccurrence]
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (MP₀ : CoefficientRgMatchedFlowParameters)
    (hs : MP₀.s₀ = S.s) (hb : MP₀.bStar = S.b.val)
    (cd : ℝ) (hcd : 0 < cd) (hle : cd ≤ MP₀.cd)
    (hBase : HmsosI103SampledMembersAt K hK S MP₀ hs hb) :
    HmsosI103SampledMembersAt K hK S { MP₀ with cd := cd, cd_pos := hcd } hs hb := by
  unfold HmsosI103SampledMembersAt at hBase ⊢
  filter_upwards [hBase] with β hβFamily
  intro hβ ξ hξ w
  obtain ⟨D, U, y, O, hMember, hInitial, hTie⟩ := hβFamily hβ ξ hξ w
  exact ⟨D, U, y, _, O.isMatchedFlowMember_withMovingExponent MP₀ hMember cd hcd hle,
    hInitial, hTie⟩

/-- The exact pointwise member family at the selected first step
supplies the pointwise realization. -/
theorem hmsosRealizedSampledMemberFamily_of_I103MembersAt
    [LinearOrder FieldOccurrence]
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters)
    (hs : MP.s₀ = S.s) (hb : MP.bStar = S.b.val)
    (hBase : HmsosI103SampledMembersAt K hK S MP hs hb) :
    HmsosRealizedSampledMemberFamily K hK S MP := by
  unfold HmsosI103SampledMembersAt at hBase
  unfold HmsosRealizedSampledMemberFamily
  filter_upwards [hBase] with β hβFamily
  intro hβ ξ hξ w
  obtain ⟨D, U, y, O, hMember, hInitial, hTie⟩ := hβFamily hβ ξ hξ w
  obtain ⟨M, hM, -⟩ := lastMode_realizedSampledMemberAt_of_I103 w.val.toLiquidHoneycombWeights MP
    (S.exactZero w) (S.chart_eq w) (hs.trans (S.s_eq w).symm)
    (hb.trans (S.b_eq w).symm) _ (S.family w)
    (S.familyAt_heq w MP.s₀ MP.bStar hs.symm hb.symm) S.sites U y O hMember hInitial hTie
  simpa only [S.s_eq w] using Exists.intro M hM

/-- The same realized signed histories satisfy the member predicate after
the common temperature exponent is relaxed. -/
theorem hmsosRealizedSampledMemberFamily_of_baseRate
    [LinearOrder FieldOccurrence]
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (MP₀ : CoefficientRgMatchedFlowParameters)
    (hs : MP₀.s₀ = S.s) (hb : MP₀.bStar = S.b.val)
    (cd : ℝ) (hcd : 0 < cd) (hle : cd ≤ MP₀.cd)
    (hBase : HmsosI103SampledMembersAt K hK S MP₀ hs hb) :
    HmsosRealizedSampledMemberFamily K hK S { MP₀ with cd := cd, cd_pos := hcd } := by
  exact hmsosRealizedSampledMemberFamily_of_I103MembersAt K hK S _ hs hb
    (hmsosI103SampledMembersAt_of_baseRate K hK S MP₀ hs hb cd hcd hle hBase)

/-- The rate prepared before temperature gives a compact selection of
literal sampled members, with their first-step ties. -/
theorem hmsosRealizedI103SampledPhysicalSelection_of_ratePreparedFamily
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hBase : HmsosI103RatePreparedPhysicalSelection hexistence hparity) :
    HmsosRealizedI103SampledPhysicalSelection hexistence hparity := by
  intro K hK W hW
  obtain ⟨activity, extExponent, extBound, hExtBound, S, MP₀, hs, hb, hc, hDegree,
    ⟨cd, hcd, hle, hRates⟩, hBaseFamily⟩ := hBase K hK W hW
  let MP := { MP₀ with cd := cd, cd_pos := hcd }
  have hMP : (hmsosSampledNormalizationGuards hexistence hparity K hK W hW
      activity extExponent extBound hExtBound S).Accepts S activity MP :=
    ⟨hs, hb, hc, hc.symm ▸ hDegree, hRates.trans_le (min_le_left _ _),
      hRates.le.trans (min_le_right _ _)⟩
  exact ⟨activity, extExponent, extBound, hExtBound, S, MP, hMP,
    hmsosI103SampledMembersAt_of_baseRate K hK S MP₀ hs hb cd hcd hle hBaseFamily⟩

/-- At the exponent supplied before temperature by the joint comparison,
the realized base family provides exactly the normalization selection.
The change of rate preserves the signed endpoint, the first-step family
and the sampled causal history. -/
theorem hmsosRealizedSampledPhysicalSelection_of_ratePreparedFamily
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hBase : HmsosI103RatePreparedPhysicalSelection hexistence hparity) :
    HmsosRealizedSampledPhysicalSelection hexistence hparity :=
  hmsosRealizedSampledPhysicalSelection_of_I103 hexistence hparity
    (hmsosRealizedI103SampledPhysicalSelection_of_ratePreparedFamily hexistence hparity hBase)

end TiltedIsing.Impl.Transfer
