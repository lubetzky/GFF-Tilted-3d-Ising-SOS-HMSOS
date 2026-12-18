-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawInput
public import TiltedIsing.Impl.RG.CoefficientRgSampledBulkSourceBounds
public import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationProducer
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceKernel
import all TiltedIsing.Impl.Transfer.HmsosSampledPhysicalSelection
public import TiltedIsing.External.BrouwerFixedPoint
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2Proposal
import TiltedIsing.Impl.Transfer.HmsosSampledBulkShellPreflight
import TiltedIsing.Impl.Transfer.HmsosSampledFixedWeightReadoutContinuity
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledFramedReadout
import TiltedIsing.Impl.Transfer.HmsosSampledCutoffGeometry
import TiltedIsing.Impl.Transfer.HmsosSampledFixedWeightSeed
import TiltedIsing.Impl.Transfer.HmsosSampledFramedTwoHistory
import TiltedIsing.Impl.Transfer.HmsosSampledSelectedTuneAt
import TiltedIsing.Impl.Transfer.HmsosSampledFixedZeroSelection
import TiltedIsing.Impl.Transfer.HmsosSampledSelectedTuningChart
import TiltedIsing.Impl.Transfer.HmsosSampledTuningCalculus
import TiltedIsing.Impl.Transfer.HmsosSampledTuningReference
import TiltedIsing.Impl.Transfer.HmsosSampledFastChart
import TiltedIsing.Impl.Transfer.HmsosSampledSignedChart
import TiltedIsing.Impl.Transfer.HmsosSampledTuningFrameWeights
import TiltedIsing.Impl.Transfer.HmsosSampledTuningAnchor
import TiltedIsing.Impl.Transfer.LastModeF54SampledSelectedRows
import TiltedIsing.Impl.RG.CoefficientRgSampledTuningAnnulus
import TiltedIsing.Impl.RG.CoefficientRgSampledUniformSmallOuterShells
import TiltedIsing.Impl.Lozenge.PlaneFlip
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic

/-! # The compact sampled bulk family with its Taylor certificate -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Filter Set
open scoped ENNReal Topology

/-- The Taylor and merger conjunct of the sampled bulk source bounds,
uniform on the support-indexed disc. All constants precede temperature,
slope and weight. The cutoff, history and kernel are those of the very
bulk family passed to the finite-volume comparison (Lemma 5.33 [`lem:source-shell-summability`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]; Theorem 5.34 [`thm:bulk-source-functional`]). -/
@[expose] def HmsosCanonicalSampledBulkTaylor
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    (B : HmsosCanonicalPhysicalBulkFamily K hK W) : Prop :=
  ∃ (C c : ℝ) (r₀ : Finset CoefficientRgEdge → ℝ),
    0 < C ∧ 0 < c ∧ (∀ E, B.r E ≤ r₀ E) ∧
    ∀ β hlarge hβ ξ hξ w hw,
      let P := B.bulk β hlarge hβ ξ hξ w hw
      letI := P.ord
      CoefficientRgSourceShellPhysicalTaylorOn P.cutoff P.matched.normalizedShells
        P.matched.prescribedHistory P.matched.initialInteraction P.kernel C c r₀ ∧
      ∀ E, B.r E ≤ (P.response.sourceFunctional E).smallerRadius

/-- Restrict the compact first-step record to the law's requested weights.
All physical data are inherited from the same first-step record. -/
private def sampledFirstStep_restrict
    {U W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep U cap extExponent extBound) (h : W ⊆ U) :
    HmsosSampledNormalizationFirstStep W cap extExponent extBound :=
  let i : W → U := fun w => ⟨w.val, h w.property⟩
  { s := S.s
    b := S.b
    exactZero := S.exactZero ∘ i
    s_eq := fun w => S.s_eq (i w)
    b_eq := fun w => S.b_eq (i w)
    chart_eq := fun w => S.chart_eq (i w)
    s_le_one := S.s_le_one
    constants := S.constants
    scale_le := S.scale_le
    externalExponent_le := S.externalExponent_le
    externalMass_le := S.externalMass_le
    support_le := fun w => S.support_le (i w)
    cut := S.cut ∘ i
    cut_eq := fun w => S.cut_eq (i w)
    family := fun w => S.family (i w)
    weights_eq := fun w => S.weights_eq (i w)
    covariance_eq := fun w => S.covariance_eq (i w)
    exterior_eq := fun w => S.exterior_eq (i w)
    sites := S.sites
    κMax := S.κMax }

/-- The normalization member attached to this bulk point uses the same
physical cutoff, causal history, compensated interaction and moving
source kernel (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; §5.5.2 [`sec:finite-volume-sources`]). -/
@[expose] def HmsosCanonicalSampledBulkFrameAt
    {U : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep U cap extExponent extBound) (v : U)
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : ℝ × ℝ}
    {hξ : ξ ∈ F.parameterRange} {MP : CoefficientRgMatchedFlowParameters} {w : LiquidHoneycombWeights}
    (P : HmsosCanonicalPhysicalBulkAt F β hβ ξ hξ MP w) : Prop :=
  letI := P.ord
  ∃ (M : LastModeSampledNormalizationMember (S.exactZero v))
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching),
    LastModeRealizedSampledMemberAt hβ hξ (S.family v) MP S.s.val S.sites M ∧
    M.chart = P.cutoff ∧ M.history = P.matched.flow.history ∧
    HEq M.interaction P.matched.initialInteraction ∧
    P.kernel = movingFirstStepBulkKernel Q (S.family v) L packing S.sites M.param

/-- The normalization view of the actual chosen bulk members, uniformly
on the same compact physical first step (§5.5.2 [`sec:finite-volume-sources`]). -/
@[expose] def HmsosCanonicalSampledBulkFrame
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    (B : HmsosCanonicalPhysicalBulkFamily K hK W) : Prop :=
  ∃ (cap extExponent extBound : ℝ)
    (S : HmsosSampledNormalizationFirstStep (pressureWeightCoordinates '' W.weights)
      cap extExponent extBound) (ord : LinearOrder FieldOccurrence),
    B.MP.s₀ = S.s ∧ B.MP.bStar = S.b.val ∧
    ∀ β hlarge hβ ξ hξ w hw,
      let P := B.bulk β hlarge hβ ξ hξ w hw
      P.ord = ord ∧ HmsosCanonicalSampledBulkFrameAt S ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩ P

private theorem sampledBulk_reindexEndpoint
    [LinearOrder FieldOccurrence]
    {s₁ s₂ : {x : ℝ // 0 < x}} {b₁ b₂ : ℝ} (hs : s₁ = s₂) (hb : b₁ = b₂)
    {C : FirstStepFamilyConstants}
    {K₁ : FirstStepFamilyData (DressedSourceParameter s₁.val b₁) C}
    {K₂ : FirstStepFamilyData (DressedSourceParameter s₂.val b₂) C}
    (hK : HEq K₁ K₂)
    {y₁ : DressedSourceParameter s₁.val b₁} {y₂ : DressedSourceParameter s₂.val b₂}
    (hy : y₁.val = y₂.val)
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : ℝ × ℝ}
    {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (D : AdaptedInfraredCutoffData)
    (a c r : {x : ℝ // 0 < x})
    (hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (D.shell.p ω) (D.shell.p ω'))
    (V : JetKernel D.shell.p)
    (h₁ : anchoredKernelNorm (movingFirstStepSignedKernel Q K₁ L packing 1 sites y₁) a c ≠ ⊤)
    (hV : V = coefficientRgCompensatedInitialInteraction
      (movingFirstStepPhysicalInteraction Q L packing K₁ y₁ sites a c r D.shell.p hp h₁).toJetKernel
        (infraredScale D.shell 0) y₁.val) :
    ∃ h₂ : anchoredKernelNorm (movingFirstStepSignedKernel Q K₂ L packing 1 sites y₂) a c ≠ ⊤,
      V = coefficientRgCompensatedInitialInteraction
        (movingFirstStepPhysicalInteraction Q L packing K₂ y₂ sites a c r D.shell.p hp h₂).toJetKernel
          (infraredScale D.shell 0) y₂.val ∧
      movingFirstStepBulkKernel Q K₁ L packing sites y₁ = movingFirstStepBulkKernel Q K₂ L packing sites y₂ := by
  subst s₂ b₂
  cases hK
  have hy' : y₁ = y₂ := Subtype.ext hy
  subst y₂
  exact ⟨h₁, hV, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Conditional assembly of the bulk family on the sampled members.
The ultraviolet disc comes from the positive pressure margin on the
selected first step. The response uses one common constant and keeps
the exact compensated chart, signed first-step kernel, and prescribed
history of each member (Theorem 5.34 [`thm:bulk-source-functional`]; §5.5.2 [`sec:finite-volume-sources`]). -/
private theorem hmsosCanonicalSampledBulkTaylor_of_sampledMembers_and_physicalTaylor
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
    ∃ B : HmsosCanonicalPhysicalBulkFamily K hK W,
      HmsosCanonicalSampledBulkTaylor B ∧ HmsosCanonicalSampledBulkFrame B := by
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
  let radius (E : Finset CoefficientRgEdge) := min (r' E) (1 / (2 * C' * ((E.card : ℝ) + 1)))
  let rB (E : Finset CoefficientRgEdge) := radius E / 2
  have hr' (E) : 0 < r' E := lt_min (hr E) (lt_min hR hRu)
  have hRadius (E : Finset CoefficientRgEdge) : 0 < radius E := lt_min (hr' E) (by positivity)
  have hrB (E : Finset CoefficientRgEdge) : 0 < rB E := half_pos (hRadius E)
  have hrB' (E : Finset CoefficientRgEdge) : rB E ≤ r' E :=
    (half_le_self (hRadius E).le).trans (min_le_left _ _)
  have hrR (E : Finset CoefficientRgEdge) : radius E ≤ R :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrU (E) : r' E ≤ Ru := (min_le_right _ _).trans (min_le_right _ _)
  have hexp {a : ℝ} (ha : c' ≤ a) (x : ℝ) : Real.exp (-a * Real.sqrt x) ≤
      Real.exp (-c' * Real.sqrt x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (Real.sqrt_nonneg _))
  unfold HmsosI103SampledMembersAt at hBase
  unfold HmsosSampledPhysicalBulkRunningTaylorAt at hTaylor
  obtain ⟨threshold, hThreshold⟩ := eventually_atTop.mp (hBase.and (hTaylor.and (hUV.and hUVTaylor)))
  let β₀ := max 1 threshold
  let S' := sampledFirstStep_restrict S hWeights
  have hAt (β : ℝ) (hlarge : β₀ ≤ β) (hβ : β ∈ (F.slice β).betaRange)
      (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights) (hw : w ∈ W.weights) :
      ∃ P : HmsosCanonicalPhysicalBulkAt (F.slice β) β hβ ξ
          (coefficientRgMemSliceParameterRange F hξ β) MP w,
        P.response.C = Cr ∧ P.response.s₀ = MP.s₀.val ∧
        (∀ E, (P.response.sourceFunctional E).radius = radius E) ∧
        (∀ E, (P.response.sourceFunctional E).smallerRadius = rB E) ∧
        (letI := P.ord; CoefficientRgSourceShellPhysicalTaylorOn P.cutoff
          P.matched.normalizedShells P.matched.prescribedHistory
          P.matched.initialInteraction P.kernel C' c' r') ∧
        P.ord = order ∧ HmsosCanonicalSampledBulkFrameAt S' ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩ P := by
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
    obtain ⟨B₀, hBC, hBs, hBr, hBu, hBg⟩ := hResponse Q Kf L M S.sites y D O'.normalizedShells
      O'.prescribedHistory O'.initialInteraction r' hTaylor'
    choose T hTC hTr _ _ using fun E =>
      coefficientRgSourceTaylorControl_of_physicalTaylorOn hC' hc'.le hTaylor' E
    have hTrad (E : Finset CoefficientRgEdge) : (T E).radius = radius E := by
      rw [CoefficientRgSourceTaylorControl.radius, hTC E, hTr E]
    let tailFunctional (E : Finset CoefficientRgEdge) : CoefficientRgFiniteSourceFunctional E :=
      let f := B₀.sourceFunctional E
      let t := (T E).functional
      { f with
        smallerRadius := rB E
        smallerRadius_pos := hrB E
        smallerRadius_lt := by rw [hBr E]; exact half_lt_self (hRadius E)
        tailConstant := t.tailConstant
        tailConstant_pos := t.tailConstant_pos
        infrared_tail := by
          intro a ha j
          have ha' : ‖a‖ < radius E := ha.trans_lt (half_lt_self (hRadius E))
          have hEq : f.limit a = t.limit a := by
            rw [f.series_eq a (by rwa [hBr E]), t.series_eq a (by
              change ‖a‖ < (T E).radius
              rwa [hTrad E])]
            rw [hBu E, hBg E]
            rfl
          have ht : ‖a‖ ≤ t.smallerRadius := by
            change ‖a‖ ≤ (T E).radius / 2
            rwa [hTrad E]
          have htail := t.infrared_tail a ht j
          change ‖f.limit a - _‖ ≤ _
          rw [hEq, hBu E, hBg E]
          exact htail }
    let B : HmsosCanonicalAnalyticBulkResponse :=
      { B₀ with sourceFunctional := tailFunctional }
    let E := S.exactZero v
    have hsE : MP.s₀ = E.s₀ := hs.trans (S.s_eq v).symm
    have hbE : MP.bStar = E.bStar := hb.trans (S.b_eq v).symm
    let z : DressedSourceParameter E.s₀.val E.bStar :=
      ⟨y.val, by rw [← hsE, ← hbE]; exact y.property⟩
    have hV' : O.initialInteraction = coefficientRgCompensatedInitialInteraction
        (movingFirstStepPhysicalInteraction Q L M Kf y S.sites MP.a MP.c MP.r D.shell.p
          hSep hNorm).toJetKernel (infraredScale D.shell 0) y.val := by
      rw [hOuterScale]
      exact hV
    have hKf : HEq Kf (S.family v) := S.familyAt_heq v MP.s₀ MP.bStar hs.symm hb.symm
    obtain ⟨hNativeNorm, hNativeV, hNativeKernel⟩ := sampledBulk_reindexEndpoint hsE hbE
      hKf (y₁ := y) (y₂ := z) rfl Q L M S.sites D MP.a MP.c MP.r hSep O.initialInteraction hNorm hV'
    obtain ⟨M₀, hM₀, hParam, hChart₀, hHistory₀, hInteraction₀⟩ :=
      lastMode_realizedSampledMemberAt_of_physicalFastChart Q L M v.val.toLiquidHoneycombWeights
        MP E (S.chart_eq v) hsE.symm fast rfl hsE y z rfl (S.family v) S.sites D O.initialInteraction
        O.flow.history hSep hNativeNorm hNativeV hChart (tunedHistoryAt_of_sampledMatchedMember MP O hO)
    have hM : LastModeRealizedSampledMemberAt hβ hξ' (S.family v) MP S.s.val S.sites M₀ :=
      (S.s_eq v) ▸ hM₀
    have hPhys : ∃ P : HmsosCanonicalPhysicalBulkAt (F.slice β) β hβ ξ hξ' MP
        v.val.toLiquidHoneycombWeights, P.response = B ∧
          (letI := P.ord; CoefficientRgSourceShellPhysicalTaylorOn P.cutoff
            P.matched.normalizedShells P.matched.prescribedHistory
            P.matched.initialInteraction P.kernel C' c' r') ∧
          P.ord = order ∧ HmsosCanonicalSampledBulkFrameAt S v P := by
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
        shell_eq := hBg }, rfl, hTaylor', rfl, ?_⟩
      · refine ⟨S.constants, Kf, hbStar, witness, hsFast, hbFast, L, M, S.sites, y, hOne, hScale,
        hMargin, hW, hFast, hExt, hOuter, hCenters, hD, hLinear, hA, hChi, hSep, ?_⟩
        intro Q'
        obtain ⟨hNorm', hV'⟩ := hInit Q' S.sites
        refine ⟨hNorm', hV', fun E a ha V => ?_⟩
        exact hSource hβ ξ hξ' Q' Q v y L M E a
          (ha.trans_le ((hBr E).le.trans (hrR E))) V
      · exact ⟨M₀, Q, L, M, hM, hChart₀, hHistory₀, hInteraction₀, hParam.symm ▸ hNativeKernel⟩
    obtain ⟨P, hP, hPTaylor, hOrder, hPFrame⟩ := hPhys
    have hBs' : B.s₀ = MP.s₀.val := hBs.trans hOuterScale
    have hExists (w' : LiquidHoneycombWeights) (he : v.val.toLiquidHoneycombWeights = w') :
        ∃ P : HmsosCanonicalPhysicalBulkAt (F.slice β) β hβ ξ hξ' MP w',
        P.response.C = Cr ∧ P.response.s₀ = MP.s₀.val ∧
        (∀ E, (P.response.sourceFunctional E).radius = radius E) ∧
        (∀ E, (P.response.sourceFunctional E).smallerRadius = rB E) ∧
        (letI := P.ord; CoefficientRgSourceShellPhysicalTaylorOn P.cutoff
          P.matched.normalizedShells P.matched.prescribedHistory
          P.matched.initialInteraction P.kernel C' c' r') ∧
        P.ord = order ∧ HmsosCanonicalSampledBulkFrameAt S v P := by
      subst w'
      exact ⟨P, hP ▸ hBC, hP ▸ hBs', fun E => hP ▸ hBr E, fun E => hP ▸ rfl, hPTaylor, hOrder, hPFrame⟩
    exact hExists w hv
  let bulk β hlarge hβ ξ hξ w hw := Classical.choose (hAt β hlarge hβ ξ hξ w hw)
  let B : HmsosCanonicalPhysicalBulkFamily K hK W := {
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
    uniform := fun β hlarge hβ ξ hξ w hw => by
      obtain ⟨hbc, hbs, hbr, hsmall, _⟩ := Classical.choose_spec (hAt β hlarge hβ ξ hξ w hw)
      exact ⟨hbc.le, hbs.ge, fun E => (half_le_self (hRadius E).le).trans (hbr E).ge⟩ }
  refine ⟨B, ⟨C', c', r', hC', hc', hrB', ?_⟩, ⟨cap, extExponent, extBound, S', order, hs, hb, ?_⟩⟩
  · intro β hlarge hβ ξ hξ w hw
    obtain ⟨_, _, _, hsmall, hTaylor, _⟩ := Classical.choose_spec (hAt β hlarge hβ ξ hξ w hw)
    exact ⟨hTaylor, fun E => (hsmall E).ge⟩
  · intro β hlarge hβ ξ hξ w hw
    exact (Classical.choose_spec (hAt β hlarge hβ ξ hξ w hw)).2.2.2.2.2

/-- At the selected first step, the ordinary shell bounds, pinned shell
bounds and initial trim give the analytic bulk response and covariance
on the compact sampled family (Theorem 5.34 [`thm:bulk-source-functional`]; §5.5.2 [`sec:finite-volume-sources`]). -/
private theorem hmsosCanonicalSampledBulkTaylor_of_sampledMembers_and_shellBounds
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
    (C : JetFlowConstants) (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (Cpoint : ℝ) (hCpoint : 0 < Cpoint)
    (hs₁ : MP.s₀.val ≤ 1) (hDegree : 2 * C.ρ * Real.sqrt MP.s₀.val < 1)
    (hShell : HmsosSampledBulkShellBoundsAt K hK S MP hs hb C Cpoint) :
    ∃ B : HmsosCanonicalPhysicalBulkFamily K hK W,
      HmsosCanonicalSampledBulkTaylor B ∧ HmsosCanonicalSampledBulkFrame B := by
  obtain ⟨C₀, c, r, hC₀, hc, hr, hBound⟩ :=
    hmsosSampledBulkPointwiseTaylor_of_pressureMargin_and_initialTrim (FH K hK)
      hexistence hparity S MP hs hb hp hfloor hcost C hcalc Cpoint hCpoint hs₁ hDegree
  apply hmsosCanonicalSampledBulkTaylor_of_sampledMembers_and_physicalTaylor
    hexistence hparity S MP hs hb hWeights hBase hp hfloor hcost hC₀ hc hr
  unfold HmsosSampledPhysicalBulkRunningTaylorAt
  unfold HmsosSampledBulkShellBoundsAt at hShell
  filter_upwards [hBound, hShell] with β hTaylor hShell
  intro hβ ξ hξ w Kf D O hMember hTie L M y Q hSep hNorm hChart hInitial
  have hScale : infraredScale D.shell 0 = MP.s₀.val := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hOuter, _⟩ := hTie
    simp only [infraredScale, pow_zero, div_one, hOuter]
  obtain ⟨hShell, hTrim, hPoint⟩ :=
    hShell hβ ξ hξ w D O hMember hTie L M y Q hSep hNorm hChart hInitial
  exact hTaylor hβ ξ hξ w y L M Q D O hScale hMember hShell hTrim hPoint

/-- The compact canonical bulk family at a sampled tuple selected
with the common support, cutoff and endpoint reserves. The numerical
guards precede the sampled tuple. Both source radii and responses are
then uniform in the matched members (Theorem 5.34 [`thm:bulk-source-functional`]; §5.5.2 [`sec:finite-volume-sources`]). -/
private theorem hmsosCanonicalSampledBulkTaylor_of_sampledMembers_and_endpointReserves
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (support κEndpoint : ℝ) (hSupport : 0 < support) (hEndpoint : 0 < κEndpoint) :
    ∃ sCap ρ : ℝ, 0 < sCap ∧ 0 < ρ ∧
      ∀ {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
        {U : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
        (S : HmsosSampledNormalizationFirstStep U cap extExponent extBound)
        (MP : CoefficientRgMatchedFlowParameters) (hs : MP.s₀ = S.s) (hb : MP.bStar = S.b.val),
      S.constants.scale ≤ support * S.s.val →
      MP.s₀.val ≤ sCap → κEndpoint ≤ MP.κ → Real.sqrt 2 * ρ ≤ MP.ε⁻¹ →
      pressureWeightCoordinates '' W.weights ⊆ U →
      HmsosI103SampledMembersAt K hK S MP hs hb →
      ∀ p : ℝ, 0 < p → (∀ v : U, p ≤ freeDimerPressure v.val.toLiquidHoneycombWeights) →
      firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * 1) *
        Real.sqrt S.constants.scale ≤ p / 32 →
      ∃ B : HmsosCanonicalPhysicalBulkFamily K hK W,
      HmsosCanonicalSampledBulkTaylor B ∧ HmsosCanonicalSampledBulkFrame B := by
  obtain ⟨sCap, C, Cpoint, hsCap, hPoint, hCalc, hPreflight⟩ :=
    hmsosSampledBulkShellBoundsAt_of_support_and_endpointReserves support κEndpoint hSupport hEndpoint
  refine ⟨sCap, C.ρ, hsCap, zero_lt_one.trans_le C.rho_ge_one, ?_⟩
  intro K hK W U cap extExponent extBound S MP hs hb hSupportS hScale hκ hρ
    hWeights hBase p hp hFloor hCost
  obtain ⟨hs₁, hDegree, hShell⟩ := hPreflight K hK S MP hs hb hSupportS hScale hκ hρ
  exact hmsosCanonicalSampledBulkTaylor_of_sampledMembers_and_shellBounds
    hexistence hparity S MP hs hb hWeights hBase hp hFloor hCost C hCalc Cpoint hPoint hs₁ hDegree hShell

set_option backward.isDefEq.respectTransparency false in
/-- The bulk input of the canonical-law reduction on the ordinary sampled
members (Theorem 5.34 [`thm:bulk-source-functional`]; §5.5.2 [`sec:finite-volume-sources`]). The compact
geometry fixes the support and spatial weights before the bulk calculus.
Its scale ceiling and degree reserve then constrain the first-step
choice. The fixed-weight matching and the bulk response use that same
compensated first step. -/
theorem hmsosCanonicalSampledBulkTaylor_of_externalInputs_and_S2
    (hBrouwer : BrouwerFixedPointInput) (hS2 : S2)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (Wbulk : CoefficientRgCompactLiquidWeightSet) :
    ∃ B : HmsosCanonicalPhysicalBulkFamily K hK Wbulk,
      HmsosCanonicalSampledBulkTaylor B ∧ HmsosCanonicalSampledBulkFrame B := by
  let order : LinearOrder FieldOccurrence :=
    inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))
  let extra := pressureWeightCoordinates '' Wbulk.weights
  have hExtra : IsCompact extra := hmsosCanonicalSampledWeights_compact Wbulk
  let sites : ℕ ≃ HexCoord := (Denumerable.eqv (ℤ × ℤ)).symm
  let packing : Dimers.PlaneHoneycombMatching := planeMatchingOfEquiv (Equiv.refl HexCoord)
    (fun p => (honeycomb_adj_black_iff p (whiteVertex p)).mpr ⟨2, by simp [honeycombNeighborCoord]⟩)
  let q : OpenDensitySimplex := ⟨fun _ => 1 / 3, fun _ => by norm_num, by norm_num [Fin.sum_univ_succ]⟩
  let Q : Set OpenDensitySimplex := {q}
  have hQ : IsCompact Q := isCompact_singleton
  let q₀ : Q := ⟨q, Set.mem_singleton q⟩
  obtain ⟨Liq, W, hW, hExtraW, hWliq, _, u₀, _, hu₀, _, chart⟩ :=
    hmsosI103SampledFixedZeroChart_of_compactDensities Q hQ extra hExtra
  let i : W → Liq.weights := fun w => ⟨w.val.toLiquidHoneycombWeights, hWliq w⟩
  obtain ⟨_, _, support, exterior, pressure, _, hSupport, hExterior,
    hP, hPressure, geometry⟩ := hmsosI103SampledCutoffGeometry_with_tuningRows_of_compactWeights Liq i
      (fun _ => rfl) sites
  obtain ⟨row, hRow, installRows⟩ := hmsosSampledNormalization_fastEnvelope_uniform_scaled W hW support hSupport
  obtain ⟨κTree, sTree, ηTree, hκTree, hsTree, hηTree, treeCalc⟩ :=
    hmsosI103SampledTuningCalculus_of_supportBound support hSupport
  obtain ⟨κ, _, hκ, _, spatial⟩ := hmsosI103SampledTuningWeights_of_scaledRows hRow hExterior hP hκTree
  obtain ⟨CT, hCTκ, hCT, ordinaryShells⟩ := treeCalc κ hκ
  obtain ⟨KT, εdeg, sTwo, C, hsTwo, hC, hKTκ, _, _, two⟩ :=
    i103SelectedTuningTwoHistory_of_S2 hS2 support hSupport κ
  obtain ⟨CR, sRef, rRef, Lref, mRef, dRef, hsRef, hrRef, hLref, hmRef, hdRef, hCR, reference⟩ :=
    hmsosI103SampledTuningReference_of_supportBound support hSupport
  obtain ⟨sTune, hsTune, tune⟩ := hmsosI103SampledBrouwerMembers_of_selectedChartEstimates hBrouwer hC hLref True
  obtain ⟨I₀, M₀, _, sPlanar, _, _, _, hI₀, hM₀, _, hsPlanar, _, _, _, planar⟩ :=
    coefficientRgSampledPhysicalShells_of_supportBound support hSupport
  obtain ⟨G₀, sTaylor, hG₀, hsTaylor, hGTaylor, taylor⟩ :=
    coefficientRgSampledTuningAnnulus_quadraticBound_of_coordinateBounds hI₀ hM₀
  obtain ⟨sFast, hsFast, fast⟩ := hmsosI103SampledFastMultiplier_bound_of_compactWeights Liq
  obtain ⟨m, hm, hBare⟩ := hmsosI103BarePlusMargin_of_compactWeights Liq
  let activity : {u : ℝ // 0 < u} := ⟨1, one_pos⟩
  have hcOne : 1 ≤ activity.val := le_rfl
  obtain ⟨sBulk, ρBulk, hsBulk, _, hBulk⟩ :=
    hmsosCanonicalSampledBulkTaylor_of_sampledMembers_and_endpointReserves
      hexistence hparity support κ.val hSupport κ.property
  let bulkDegree := max 2 (Real.sqrt 2 * ρBulk)
  have hBulkDegree : 1 < bulkDegree := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
  obtain ⟨R, εframe, sDegree, hεR, hsDegree, hBulkR, _, hCTR, hεdeg, _, hDegreeCap⟩ :=
    hmsosI103SampledCommonDegree_of_calculi CT CT εdeg hBulkDegree activity.property
  have hInvR : εframe.val⁻¹ = R.val := by rw [hεR, inv_inv]
  obtain ⟨u, hu, chooseGeometry⟩ := geometry activity κ (dFirst := 1) (dOuter := 1)
    one_pos one_pos (cost := 0) le_rfl
  let chartCap := m / (2 * (3 * support + 1))
  have hChartCap : 0 < chartCap := by dsimp [chartCap]; positivity
  let upstream := min (min sTwo sRef) (min sTune (min sTree (min sPlanar sTaylor)))
  let downstream := min (min sBulk sDegree) (min sFast (min u₀ (min chartCap (1 / 4))))
  let s : {u : ℝ // 0 < u} := ⟨min u (min upstream downstream),
    lt_min hu (lt_min (lt_min (lt_min hsTwo hsRef) (lt_min hsTune (lt_min hsTree (lt_min hsPlanar hsTaylor))))
      (lt_min (lt_min hsBulk hsDegree) (lt_min hsFast (lt_min hu₀ (lt_min hChartCap (by norm_num))))))⟩
  have hsUp : s.val ≤ upstream := (min_le_right _ _).trans (min_le_left _ _)
  have hsDown : s.val ≤ downstream := (min_le_right _ _).trans (min_le_right _ _)
  have hsQuarter : s.val ≤ 1 / 4 := hsDown.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hsOne : s.val ≤ 1 := hsQuarter.trans (by norm_num)
  have hs₀ : s.val ≤ u₀ := hsDown.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hFastS : s.val ≤ sFast := hsDown.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨S₀, D, hs, hb, _, _, _, hScale, hExtScale, hCost, hPhys, hScaleW,
    hSeparation, hExteriorRow, _⟩ := chooseGeometry s s (min_le_left _ _) (min_le_left _ _)
  obtain ⟨_, mass, env, _, hMass, hEnv, hSum, hBound, hDom⟩ := installRows S₀ hScale.le
  let S := S₀.withFastEnvelope (mul_pos hRow (Real.sqrt_pos.2 S₀.s.property))
    hMass env hEnv hSum hBound (fun w z => (hDom w z).2.1) (fun w z => (hDom w z).2.2)
  have hS : S.s = s := hs
  have hB : S.b = s := hb
  have hSupportS : S.constants.scale = support * S.s.val := hScale
  obtain ⟨dev, v, hdev, hv, hchart⟩ := chart S (hS.symm ▸ hs₀) (hB.symm ▸ hs₀)
  obtain ⟨A, _, _, hCutoff⟩ := hmsosI103SampledTuningChart_of_selectedCutoffs S D hPhys dev hdev v hv hchart
  have hMargin (w : W) := hBare w.val.toLiquidHoneycombWeights (hWliq w)
  have hSmall : (3 * (S.constants.scale / S.s.val) + 1) * (S.b.val * S.s.val) < m := by
    rw [hSupportS, mul_div_cancel_right₀ _ S.s.property.ne', hS, hB]
    have hsc : s.val ≤ chartCap := hsDown.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    have hsc' := (le_div_iff₀ (by positivity : 0 < 2 * (3 * support + 1))).mp hsc
    have hss := mul_le_of_le_one_left s.property.le hsOne
    have h := mul_le_mul_of_nonneg_left hss (show 0 ≤ 3 * support + 1 by positivity)
    nlinarith only [hsc', h, hm]
  have hπ : S.constants.scale < Real.pi := S.constants.scale_le_half.trans_lt (by linarith only [Real.pi_gt_three])
  obtain ⟨_, _, hFast⟩ := fast S hWliq (hS.symm ▸ hFastS) (hB.symm ▸ hFastS)
  have hRows := A.fastRows_continuous_of_bareMargin_and_multiplierBound hMargin hSmall hπ hFast
  let w₀ := A.weight (q₀, ⟨0, by simpa [physicalChartParameterNorm] using mul_nonneg S.b.property.le S.s.property.le⟩)
  have hEnv' (w : W) : (S.family w).envelope = (S.family w₀).envelope := rfl
  have hSigned := A.signedKernel_continuous_of_commonRows (FH K hK) hexistence hparity hW w₀ hcOne hP
    hPressure hCost hEnv' hSeparation hExteriorRow hRows
  have hRowAt : row * Real.sqrt S.s.val ≤ S.constants.rowExponent := le_rfl
  have hExtAt : exterior * Real.sqrt S.s.val ≤ S.constants.externalExponent := hExtScale.ge
  obtain ⟨a, reserve, hReserve, haEdge, haOne, haPressure, haSpatial⟩ := spatial S.s S.s_le_one
  have hDegreeAt : 4 / εframe.val * Real.sqrt S.s.val ≤ activity.val := by
    rw [hεR, div_inv_eq_mul, hS]
    exact hDegreeCap _ (hsDown.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hEdge : 0 < min row exterior * Real.sqrt S.s.val :=
    mul_pos (lt_min hRow hExterior) (Real.sqrt_pos.2 S.s.property)
  obtain ⟨CdSeed, cdSeed, hCdSeed, hcdSeed, anchor⟩ := hmsosI103SampledAnchoredRate_of_selectedRows (FH K hK)
    hexistence hparity S a activity hP hEdge hReserve hPressure hCost
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans hRowAt)
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)).trans hExtAt)
    haEdge haOne haPressure
  let ABase := HmsosI103SampledPhysicalChartAt.ofFixedWeights S D hPhys
  have hsTwoS := hS.symm ▸ hsUp.trans ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨rTwo, hrTwo, hTwo⟩ := two S A.physical q₀ hsTwoS hSupportS.le
  obtain ⟨rBase, hrBase, hTwoBase⟩ := two S ABase w₀ hsTwoS hSupportS.le
  have hsRefS := hS.symm ▸ hsUp.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hRef := reference S A.physical hsRefS hSupportS.le
  have hRefBase := reference S ABase hsRefS hSupportS.le
  have hsTreeS := hS.symm ▸ hsUp.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hOrd := ordinaryShells S A.physical hsTreeS hSupportS.le
  have hOrdBase := ordinaryShells S ABase hsTreeS hSupportS.le
  let rAct := min (min rTwo rBase) rRef
  have hrAct : 0 < rAct := lt_min (lt_min hrTwo hrBase) hrRef
  have hTwo' : HmsosI103SampledPhysicalTwoHistoryAt A.physical KT εdeg rAct C := by
    intro p U hp δ hδ hδK hEnd U' V ε ρ hε hεr hρ
    exact hTwo p U hp δ hδ hδK hEnd ε ρ hε (hεr.trans ((min_le_left _ _).trans (min_le_left _ _))) hρ
  have hTwoBase' : HmsosI103SampledPhysicalTwoHistoryAt ABase KT εdeg rAct C := by
    intro p U hp δ hδ hδK hEnd U' V ε ρ hε hεr hρ
    exact hTwoBase p U hp δ hδ hδK hEnd ε ρ hε (hεr.trans ((min_le_left _ _).trans (min_le_right _ _))) hρ
  have htaylorS : S.s.val ≤ sTaylor := hS.symm ▸ hsUp.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hTaylorCap : G₀ * S.s.val ≤ 1 / 8 := (mul_le_mul_of_nonneg_left htaylorS hG₀.le).trans hGTaylor
  have hSupportW (w : W) : firstStepFamilyMovingSupportConstant (S.exactZero w).source ≤ support := by
    apply le_of_mul_le_mul_right _ S.s.property
    have h := S.support_le w
    rw [S.s_eq w, hSupportS] at h
    exact h
  have hPlanarS : S.s.val ≤ sPlanar := hS.symm ▸ hsUp.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hTaylorNative (w : W) (y : DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar) := by
    let E := (S.exactZero w).toFast
    have he : E.s₀ = S.s := S.s_eq w
    have hb₁ : E.bStar ≤ 1 := (S.b_eq w).trans_le (hB.symm ▸ hsOne)
    have hP := planar w.val.toLiquidHoneycombWeights E (S.chart_eq w) (hSupportW w)
      (he.symm ▸ hPlanarS) y (D w y) (hPhys w y)
    exact taylor w.val.toLiquidHoneycombWeights E (S.chart_eq w) hb₁ (he.symm ▸ htaylorS)
      y (D w y) (hPhys w y) hP.2.1 hP.1
  have hTaylor (p : Q × DressedSourceParameter S.s.val S.b.val)
      (k : ℕ) (ν : Fin 2) (q : ℝ × ℝ) (hq : q ∈ adaptedInfraredMomentumAnnulus (A.cutoff p) k) :
      ‖localDispersion (A.cutoff p).shell ν q - linearDispersion (A.cutoff p).shell ν q‖ ≤
        G₀ * infraredScale (A.cutoff p).shell k ^ 2 := by
    rw [hCutoff p] at hq ⊢
    exact hTaylorNative (A.weight p) (A.parameter p) k ν q hq
  let commonParameter (w : W) (y : DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar) :
      DressedSourceParameter S.s.val S.b.val :=
    ⟨y.val, by simpa only [S.s_eq w, S.b_eq w] using y.property⟩
  have hNative := hmsosSampledFixedWeightReadouts_of_seedNorm_and_shellBounds S D hPhys hπ CT CR
    hCT hCR hdRef hmRef
    (fun w y => (hRefBase.2.1 (w, commonParameter w y)).1)
    (fun w y => (hRefBase.2.1 (w, commonParameter w y)).2)
    (fun w y => hRefBase.1 (w, commonParameter w y)) hG₀.le hTaylorCap hTaylorNative
  obtain ⟨rReadBase, hrReadBase, hReadBase⟩ :=
    hmsosI103SampledFixedWeightReadouts_reindex S D hPhys CT hNative
  have hSignedBase := hmsosI103SampledSignedContinuous_fixedWeights (FH K hK) hexistence hparity
    S hcOne hP hPressure hCost
  obtain ⟨MP, _, hMPs, hMPb, _, _, _, hMPκ, hMPε, _, _, _, hMembers⟩ :=
    tune K hK hQ q₀ A D hPhys 1 packing a activity hcOne εdeg εframe CT CR KT
      (hS.symm ▸ hsUp.trans ((min_le_right _ _).trans (min_le_left _ _))) hCT hCR hεdeg
      (hCTκ.symm ▸ hKTκ) (by rw [hInvR]; exact hCTR) hDegreeAt hReserve hηTree hrAct hCdSeed hcdSeed
      hCdSeed hcdSeed (hCTκ.symm ▸ haSpatial) hMargin hSmall hπ hG₀.le hTaylorCap hTaylor
      (fun w => (hSeparation w).1) hScaleW (fun w => hCost.trans (div_le_div_of_nonneg_right (hPressure w) (by norm_num))) hTwo'
      hRef.1 (fun v l e he heAct => hRef.2.2 v l e he (heAct.trans (min_le_right _ _))) hOrd
      rReadBase hrReadBase (fun _ => hReadBase) hTwoBase'
      (fun v l e he heAct => hRefBase.2.2 v l e he (heAct.trans (min_le_right _ _))) hOrdBase (by
        filter_upwards [hSigned, hSignedBase, anchor] with β hSigned hSignedBase hAnchor
        intro hb ξ hξ split
        exact ⟨hSigned hb ξ hξ split 1 packing, hSignedBase hb ξ hξ split 1 packing, hAnchor hb ξ hξ split 1 packing⟩)
  have hScaleBulk : MP.s₀.val ≤ sBulk := by
    rw [hMPs, hS]
    exact hsDown.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hWeightBulk : κ.val ≤ MP.κ := (hMPκ.trans hCTκ).ge
  have hDegreeBulk : Real.sqrt 2 * ρBulk ≤ MP.ε⁻¹ := by
    rw [hMPε, hInvR]
    exact (le_max_right _ _).trans hBulkR
  exact hBulk S MP hMPs hMPb hSupportS.le hScaleBulk hWeightBulk hDegreeBulk
    hExtraW (hMembers trivial) pressure hP hPressure hCost

/-- Choose the physical family from the existence theorem that retains its
Taylor certificate. This is the bulk argument for the shared finite comparison. -/
@[expose] noncomputable def hmsosCanonicalBulkInputWithTaylor_of_externalInputs_and_S2
    (hBrouwer : BrouwerFixedPointInput) (hS2 : S2)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput) :
    ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (_ : K.Nonempty)
      (W : CoefficientRgCompactLiquidWeightSet), HmsosCanonicalPhysicalBulkFamily K hK W :=
  fun K hK _ W => Classical.choose
    (hmsosCanonicalSampledBulkTaylor_of_externalInputs_and_S2 hBrouwer hS2 hexistence hparity K hK W)

/-- The selected family supplies the Taylor and merger conjunct at each
of its actual bulk members and on a common support-indexed disc. -/
theorem hmsosCanonicalBulkInputWithTaylor_taylor_of_externalInputs_and_S2
    (hBrouwer : BrouwerFixedPointInput) (hS2 : S2)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (hKne : K.Nonempty)
    (W : CoefficientRgCompactLiquidWeightSet) :
    HmsosCanonicalSampledBulkTaylor
      (hmsosCanonicalBulkInputWithTaylor_of_externalInputs_and_S2
        hBrouwer hS2 hexistence hparity K hK hKne W) :=
  (Classical.choose_spec
    (hmsosCanonicalSampledBulkTaylor_of_externalInputs_and_S2 hBrouwer hS2 hexistence hparity K hK W)).1

/-- The common physical normalization frame for the selected bulk family.
The quantified member is the actual bulk point, so a finite-stop selector
can reuse its cutoff, interaction, history and first-step kernel. -/
theorem hmsosCanonicalBulkInputWithTaylor_frame_of_externalInputs_and_S2
    (hBrouwer : BrouwerFixedPointInput) (hS2 : S2)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (hKne : K.Nonempty)
    (W : CoefficientRgCompactLiquidWeightSet) :
    HmsosCanonicalSampledBulkFrame
      (hmsosCanonicalBulkInputWithTaylor_of_externalInputs_and_S2
        hBrouwer hS2 hexistence hparity K hK hKne W) :=
  (Classical.choose_spec
    (hmsosCanonicalSampledBulkTaylor_of_externalInputs_and_S2 hBrouwer hS2 hexistence hparity K hK W)).2

end TiltedIsing.Impl.Transfer

end
