-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawInput
public import TiltedIsing.Impl.Transfer.HmsosSampledPhysicalSelection
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledBulkUniformResponse
public import TiltedIsing.Impl.Transfer.HmsosCanonicalBulkSourceSummands
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2Proposal
import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedDispersion
import Mathlib.Tactic.Linarith

/-! # Physical bulk source data on the compact sampled member family -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Filter
open scoped ENNReal

/-- The remaining physical Taylor estimate on the selected first step.
The input kernel at each member is the moving kernel of that same family.
The chart and compensated endpoint use the same moving parameter.
Both constants and the support-indexed radii precede the temperature,
slope and weight (Lemma 5.33 [`lem:source-shell-summability`]; Theorem 5.34 [`thm:bulk-source-functional`]). -/
@[expose] def HmsosSampledPhysicalBulkRunningTaylorAt
    [LinearOrder FieldOccurrence] (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {U : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep U cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters) (hs : MP.s₀ = S.s) (hb : MP.bStar = S.b.val)
    (C c : ℝ) (r : Finset CoefficientRgEdge → ℝ) : Prop :=
  let F := FH K hK
  ∀ᶠ β : ℝ in atTop,
    ∀ (hβ : β ∈ (F.slice β).betaRange) ξ (hξ : ξ ∈ (F.slice β).parameterRange) (v : U),
    let Kf := S.familyAt v MP.s₀ MP.bStar hs.symm hb.symm
    ∀ (D : AdaptedInfraredCutoffData) (O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ),
      O.IsMatchedFlowMember MP (F.slice β) β hβ ξ hξ v.val.toLiquidHoneycombWeights →
      O.TiedToMatchedMemberAt (F.slice β) β hβ ξ hξ v.val.toLiquidHoneycombWeights
        MP.s₀ MP.bStar MP.a MP.c MP.r S.constants Kf →
      ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
        (y : DressedSourceParameter MP.s₀.val MP.bStar)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        (hp : ∀ ω ω', ω ≠ ω' →
          2 * MP.r.val < momentumTorusDistance (D.shell.p ω) (D.shell.p ω'))
        (hnorm : anchoredKernelNorm (movingFirstStepSignedKernel Q Kf L M 1 S.sites y)
          MP.a MP.c ≠ ⊤),
        (∃ (hbStar : 0 < MP.bStar)
          (V : DressedSourceWitness (kasteleynDressedDispersionSourceData v.val.toLiquidHoneycombWeights))
          (hsFast : MP.s₀.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith _ V))
          (hbFast : MP.bStar ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith _ V)),
          let fast := kasteleynMovingFastFamilyOf v.val.toLiquidHoneycombWeights V
            MP.s₀ MP.bStar hbStar hsFast hbFast
          S2PhysicalChart fast y D ∧
            ∀ x, Kf.covariance.kernel y x = dressedSourceFastSpatialMatrixElement fast y x) →
        O.InitialFromCompensated (movingFirstStepPhysicalInteraction Q L M Kf y S.sites
          MP.a MP.c MP.r D.shell.p hp hnorm).toJetKernel MP.s₀.val y.val →
        let kernel := movingFirstStepBulkKernel Q Kf L M S.sites y
        let G (j : ℕ) (E : Finset CoefficientRgEdge) := sourceRGSourceOnlyScaleTerm D
          O.toProduction.normalizedShells O.toProduction.prescribedHistory
          O.initialInteraction (F := E) (coefficientRgFirstStepSourceField kernel D.shell.p) j
        (∀ j E, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (G j E) p 0 (ENNReal.ofReal (r E))) ∧
        (∀ (j m : ℕ) (e : Fin m → CoefficientRgEdge), ‖coefficientRgSourceTupleReadout (G j) e‖ ≤
          C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
            Real.exp (-c * Real.sqrt (infraredScale D.shell j * coefficientRgEdgeTupleDiameter e))) ∧
        ∀ (j : ℕ) (e : Fin 2 → CoefficientRgEdge), ‖coefficientRgSourceTupleReadout (G j) e‖ ≤ C ^ 2 *
          ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j - k) *
            ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (2 * k) *
            Real.exp (-c * Real.sqrt (infraredScale D.shell k * coefficientRgEdgeTupleDiameter e))

/-- Conditional assembly of the bulk family on the sampled members.
The ultraviolet disc comes from the positive pressure margin on the
selected first step. The response uses one common constant and keeps
the exact compensated chart, signed first-step kernel, and prescribed
history of each member (Theorem 5.34 [`thm:bulk-source-functional`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem hmsosCanonicalPhysicalBulkFamily_of_sampledMembers_and_physicalTaylor
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {U : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep U cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters) (hs : MP.s₀ = S.s) (hb : MP.bStar = S.b.val)
    (hWeights : pressureWeightCoordinates '' W.weights ⊆ U)
    (hBase : HmsosI103SampledMembersAt K hK S MP hs hb)
    {p : ℝ} (hp : 0 < p) (hfloor : ∀ v : U, p ≤ freeDimerPressure v.val.toLiquidHoneycombWeights)
    (hcost : firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * 1) *
      Real.sqrt S.constants.scale ≤ p / 32)
    {C c : ℝ} {r : Finset CoefficientRgEdge → ℝ}
    (hC : 0 < C) (hc : 0 < c) (hr : ∀ E, 0 < r E)
    (hTaylor : HmsosSampledPhysicalBulkRunningTaylorAt K hK S MP hs hb C c r) :
    Nonempty (HmsosCanonicalPhysicalBulkFamily K hK W) := by
  classical
  let order : LinearOrder FieldOccurrence := inferInstance
  let F := FH K hK
  obtain ⟨R, hR, hUV⟩ := hmsosSampledBulkSourceSummands_of_pressureMargin_and_externalInputs
    F hexistence hparity S MP hs hb hp hfloor hcost
  obtain ⟨Cu, cu, Ru, hCu, hcu, hRu, hUVTaylor⟩ :=
    hmsosSampledBulkUltravioletTaylor_of_pressureMargin_and_externalInputs
      F hexistence hparity S MP hs hb hp hfloor hcost
  let C' := max C Cu
  let c' := min c cu
  have hC' : 0 < C' := hC.trans_le (le_max_left _ _)
  have hc' : 0 < c' := lt_min hc hcu
  obtain ⟨Cr, hCr, hResponse⟩ := hmsosCanonicalSampledBulkUniformResponse_of_physicalTaylorOn hC' hc'
  let r' (E : Finset CoefficientRgEdge) := min (r E) (min R Ru)
  let rB (E : Finset CoefficientRgEdge) := min (r' E) (1 / (2 * C' * ((E.card : ℝ) + 1)))
  have hr' (E) : 0 < r' E := lt_min (hr E) (lt_min hR hRu)
  have hrB (E) : 0 < rB E := lt_min (hr' E) (by positivity)
  have hrR (E) : rB E ≤ R := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrU (E) : r' E ≤ Ru := (min_le_right _ _).trans (min_le_right _ _)
  have hexp {a : ℝ} (ha : c' ≤ a) (x : ℝ) : Real.exp (-a * Real.sqrt x) ≤
      Real.exp (-c' * Real.sqrt x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (Real.sqrt_nonneg _))
  unfold HmsosI103SampledMembersAt at hBase
  unfold HmsosSampledPhysicalBulkRunningTaylorAt at hTaylor
  obtain ⟨threshold, hThreshold⟩ := eventually_atTop.mp (hBase.and (hTaylor.and (hUV.and hUVTaylor)))
  let β₀ := max 1 threshold
  have hAt (β : ℝ) (hlarge : β₀ ≤ β) (hβ : β ∈ (F.slice β).betaRange)
      (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights) (hw : w ∈ W.weights) :
      ∃ P : HmsosCanonicalPhysicalBulkAt (F.slice β) β hβ ξ
          (coefficientRgMemSliceParameterRange F hξ β) MP w,
        P.response.C = Cr ∧ P.response.s₀ = MP.s₀.val ∧
        ∀ E, (P.response.sourceFunctional E).radius = rB E := by
    let v : U := ⟨pressureWeightCoordinates w, hWeights ⟨w, hw, rfl⟩⟩
    have hv : v.val.toLiquidHoneycombWeights = w := by cases w; rfl
    let Kf := S.familyAt v MP.s₀ MP.bStar hs.symm hb.symm
    let hξ' := coefficientRgMemSliceParameterRange F hξ β
    obtain ⟨hMember, hT, hSource, hUT⟩ := hThreshold β ((le_max_right _ _).trans hlarge)
    obtain ⟨D, _, _, O, hO, _, hTie⟩ := hMember hβ ξ hξ' v
    obtain ⟨hbStar, witness, hsFast, hbFast, L, M, y, hOne, hScale, hMargin, hW, hFast, hExt,
      hOuter, hCenters, hD, hLinear, hA, hChi, hSep, hInit⟩ := hTie
    obtain ⟨Q⟩ := propFermionInputCoefficientSplitting (F.slice β) β hβ ξ hξ'
    obtain ⟨hNorm, hV⟩ := hInit Q S.sites
    have hTie' : O.TiedToMatchedMemberAt (F.slice β) β hβ ξ hξ' v.val.toLiquidHoneycombWeights
        MP.s₀ MP.bStar MP.a MP.c MP.r S.constants Kf :=
      ⟨hbStar, witness, hsFast, hbFast, L, M, y, hOne, hScale, hMargin, hW, hFast, hExt,
        hOuter, hCenters, hD, hLinear, hA, hChi, hSep, hInit⟩
    let kernel := movingFirstStepBulkKernel Q Kf L M S.sites y
    let O' := O.toProduction
    let fast := kasteleynMovingFastFamilyOf v.val.toLiquidHoneycombWeights witness
      MP.s₀ MP.bStar hbStar hsFast hbFast
    have hChart : S2PhysicalChart fast y D :=
      ⟨Subtype.ext hOuter, hCenters.symm, hD, hLinear, hA, hChi⟩
    obtain ⟨hg, hPoint, hMerge⟩ := hT hβ ξ hξ' v D O hO hTie' L M y Q hSep hNorm
      ⟨hbStar, witness, hsFast, hbFast, hChart, hFast y⟩ hV
    obtain ⟨hu, hUVPoint⟩ := hUT hβ ξ hξ' Q v y L M
    have hOuterScale : infraredScale D.shell 0 = MP.s₀.val := by simp [infraredScale, hOuter]
    have hTaylor' : CoefficientRgSourceShellPhysicalTaylorOn D O'.normalizedShells
        O'.prescribedHistory O'.initialInteraction kernel C' c' r' := by
      refine ⟨hr', ?_, ?_, ?_, ?_, ?_⟩
      · intro E
        obtain ⟨P, hP⟩ := hu E
        exact ⟨P, hP.mono (ENNReal.ofReal_pos.mpr (hr' E)) (ENNReal.ofReal_le_ofReal (hrU E))⟩
      · intro j E
        obtain ⟨P, hP⟩ := hg j E
        exact ⟨P, hP.mono (ENNReal.ofReal_pos.mpr (hr' E))
          (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩
      · intro j m e
        refine (hPoint j m e).trans (mul_le_mul ?_ (hexp (min_le_left _ _) _) (by positivity)
          (by positivity))
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC.le (le_max_left _ _) _) (by positivity)
      · intro m e
        rw [hOuterScale]
        exact (hUVPoint m e).trans (mul_le_mul (pow_le_pow_left₀ hCu.le (le_max_right _ _) _)
          (hexp (min_le_right _ _) _) (by positivity) (by positivity))
      · intro j e
        refine (hMerge j e).trans (mul_le_mul (pow_le_pow_left₀ hC.le (le_max_left _ _) _) ?_
          (Finset.sum_nonneg fun k _ => by positivity) (by positivity))
        exact Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hexp (min_le_left _ _) _) (by positivity)
    obtain ⟨B, hBC, hBs, hBr, hBu, hBg⟩ := hResponse Q Kf L M S.sites y D O'.normalizedShells
      O'.prescribedHistory O'.initialInteraction r' hTaylor'
    have hPhys : ∃ P : HmsosCanonicalPhysicalBulkAt (F.slice β) β hβ ξ hξ' MP
        v.val.toLiquidHoneycombWeights, P.response = B := by
      refine ⟨{
        response := B
        cutoff := D
        matched := O'
        ord := order
        member := (O.isMatchedFlowMember_toProduction_iff MP (F.slice β) β hβ ξ hξ'
          v.val.toLiquidHoneycombWeights).mpr hO
        dispersion := rgDressedFourierDispersion (sourceFastSetup fast y)
        dispersion_eq := fun k => (rgDressedFourierDispersion_projection _ k).trans (hD k).symm
        kernel := kernel
        physical := ?_
        ultraviolet_eq := hBu
        shell_eq := hBg }, rfl⟩
      refine ⟨S.constants, Kf, hbStar, witness, hsFast, hbFast, L, M, S.sites, y, hOne, hScale,
        hMargin, hW, hFast, hExt, hOuter, hCenters, hD, hLinear, hA, hChi, hSep, ?_⟩
      intro Q'
      obtain ⟨hNorm', hV'⟩ := hInit Q' S.sites
      refine ⟨hNorm', hV', fun E a ha V => ?_⟩
      exact hSource hβ ξ hξ' Q' Q v y L M E a
        (ha.trans_le ((hBr E).le.trans (hrR E))) V
    obtain ⟨P, hP⟩ := hPhys
    have hBs' : B.s₀ = MP.s₀.val := hBs.trans hOuterScale
    have hExists : ∃ P : HmsosCanonicalPhysicalBulkAt (F.slice β) β hβ ξ hξ' MP
        v.val.toLiquidHoneycombWeights,
        P.response.C = Cr ∧ P.response.s₀ = MP.s₀.val ∧
        ∀ E, (P.response.sourceFunctional E).radius = rB E :=
      ⟨P, hP ▸ hBC, hP ▸ hBs', fun E => hP ▸ hBr E⟩
    exact hv ▸ hExists
  let bulk β hlarge hβ ξ hξ w hw := Classical.choose (hAt β hlarge hβ ξ hξ w hw)
  refine ⟨{
    MP := MP
    Cr := Cr
    s₀ := MP.s₀.val
    Cr_pos := hCr
    s₀_pos := MP.s₀.property
    r := rB
    r_pos := hrB
    β₀ := β₀
    β₀_pos := zero_lt_one.trans_le (le_max_left _ _)
    bulk := bulk
    uniform := fun β hlarge hβ ξ hξ w hw => ?_ }⟩
  obtain ⟨hbc, hbs, hbr⟩ := Classical.choose_spec (hAt β hlarge hβ ξ hξ w hw)
  exact ⟨hbc.le, hbs.ge, fun E => (hbr E).ge⟩

end TiltedIsing.Impl.Transfer

end
