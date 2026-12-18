-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.BrouwerFixedPoint
public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
public import TiltedIsing.Impl.Transfer.HmsosSampledTuneAt
public import TiltedIsing.Impl.Transfer.HmsosSampledSelectedTwoHistory
import TiltedIsing.Impl.RG.CoefficientRgSampledTuningCertificationRadius
import TiltedIsing.Impl.Transfer.HmsosSampledJointTuningReadouts
import TiltedIsing.Impl.Transfer.HmsosSampledSelectedReadout
public import TiltedIsing.Impl.Transfer.HmsosSampledOrdinaryReadouts
public import TiltedIsing.Impl.Transfer.HmsosSampledPhysicalSelection
import TiltedIsing.Impl.Transfer.HmsosSampledFixedWeightSolve
import TiltedIsing.Impl.Transfer.HmsosSampledFixedWeightSeed
import TiltedIsing.Impl.RG.CoefficientRgSampledSignedSeedContinuity
import TiltedIsing.Impl.Transfer.HmsosSampledTuningAnchor
import TiltedIsing.Impl.Transfer.HmsosSampledTuningShells
import TiltedIsing.Impl.Transfer.HmsosSampledTuningSolve
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm
import TiltedIsing.Impl.RG.CoefficientSplitting
import Mathlib.Tactic

/-! # Same-tuple sampled TuneAt from the selected physical estimates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Filter Set
open scoped ENNReal Topology

set_option backward.isDefEq.respectTransparency false in
/-- Once the physical estimates are on the selected chart, all solver and
member budgets can be paid there. The cutoff ceiling precedes the first
step, while the member tuple precedes temperature and density. Its
amplitude and exponent are compatible with the already selected receiving
rates (Lemma 5.27 [`lem:moving-first-integration`]; Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem hmsosI103SampledBrouwerMembers_of_selectedChartEstimates
    [LinearOrder FieldOccurrence]
    (hBrouwer : BrouwerFixedPointInput) {C Lref : ℝ} (hC : 0 < C) (hLref : 0 < Lref) (ordinary : Prop) :
    ∃ sCap > (0 : ℝ),
    ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
      {Q : Set OpenDensitySimplex} (hQ : IsCompact Q) (q₀ : Q)
      {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
      {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
      (A : HmsosI103SampledTuningChartAt Q S)
      (D : ∀ w : W, DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar →
        AdaptedInfraredCutoffData)
      (hD : ∀ w y, S2PhysicalChart (S.exactZero w).toFast y (D w y))
      (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
      (a c : {x : ℝ // 0 < x}) (hc : 1 ≤ c.val)
      (εdeg εframe : ConditionalRGDegreeParameter) (CT CR KT : JetFlowConstants),
    S.s.val ≤ sCap →
    @JetFlowCalculusBounds lastMode_commonF54SamplingKernel CT →
    @JetFlowCalculusBounds coefficientRgReferenceSampler CR →
    εframe.val ≤ εdeg.val → KT.κ ≤ CT.κ → CT.ρ ≤ εframe.val⁻¹ →
    4 / εframe.val * Real.sqrt S.s.val ≤ c.val →
    ∀ {m G η ηShell rAct CdSeed cdSeed CdReceive cdReceive : ℝ},
    0 < η → 0 < ηShell → 0 < rAct → 0 < CdSeed → 0 < cdSeed → 0 < CdReceive → 0 < cdReceive →
    2 * CT.κ * Real.sqrt S.s.val + η ≤ a.val →
    (∀ w : W, let p := liquidRootPlus w.val.toLiquidHoneycombWeights
      m ≤ p.1 ∧ |p.1| ≤ Real.pi - m ∧ |p.2| ≤ Real.pi - m) →
    (3 * (S.constants.scale / S.s.val) + 1) * (S.b.val * S.s.val) < m →
    S.constants.scale < Real.pi → 0 ≤ G → G * S.s.val ≤ 1 / 8 →
    (∀ v k w q, q ∈ adaptedInfraredMomentumAnnulus (A.cutoff v) k →
      ‖localDispersion (A.cutoff v).shell w q - linearDispersion (A.cutoff v).shell w q‖ ≤
        G * infraredScale (A.cutoff v).shell k ^ 2) →
    (∀ w : W, S.constants.scale ≤ firstIntegrationBoundaryScale w.val.toLiquidHoneycombWeights / 4) →
    (∀ w : W, S.constants.scale = firstStepFamilyMovingSupportConstant (S.exactZero w).source *
      (S.exactZero w).s₀.val) →
    (∀ w : W, firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * c.val) *
      Real.sqrt S.constants.scale ≤ freeDimerPressure w.val.toLiquidHoneycombWeights / 32) →
    HmsosI103SampledPhysicalTwoHistoryAt A.physical KT εdeg rAct C →
    (∀ v (z : ℕ → ℂ) k, ‖z k‖ ≤ 1 / 96 →
      SourceRGShellBounds (A.cutoff v) k CR.κ CR.c₁ CR.cΓ (criticalComplexShells (A.cutoff v) z true k)) →
    (∀ v (l : ℕ → ℝ) e, 0 ≤ e → e ≤ rAct → (∀ j, |l j| ≤ e) →
      ∀ j, |(criticalCausalNormalization (criticalCanonicalNormalizationJet (A.cutoff v) l)).z (j + 1)| ≤
        Lref * e ^ 2) →
    (∀ v (H : SourceCriticalHistory), let D := A.cutoff v
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
      (∀ k, |R.z (k + 1)| ≤ ηShell) →
      ∀ k, SourceRGShellBounds D k CT.κ CT.c₁ CT.cΓ
        (criticalCausalShells (criticalHalfCutoff D)
          (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) R.z R.Z false k)) →
    let ABase := HmsosI103SampledPhysicalChartAt.ofFixedWeights S D hD
    ∀ rReadBase : ℝ, 0 < rReadBase →
    (ordinary → ∀ w : W,
      HmsosI103SampledFibreReadoutsAt (fun y => ABase.cutoff (w, y)) CT S.s.val rReadBase) →
    HmsosI103SampledPhysicalTwoHistoryAt ABase KT εdeg rAct C →
    (∀ v (l : ℕ → ℝ) e, 0 ≤ e → e ≤ rAct → (∀ j, |l j| ≤ e) →
      ∀ j, |(criticalCausalNormalization (criticalCanonicalNormalizationJet (ABase.cutoff v) l)).z (j + 1)| ≤
        Lref * e ^ 2) →
    (∀ v (H : SourceCriticalHistory), let D := ABase.cutoff v
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
      (∀ k, |R.z (k + 1)| ≤ ηShell) →
      ∀ k, SourceRGShellBounds D k CT.κ CT.c₁ CT.cΓ
        (criticalCausalShells (criticalHalfCutoff D)
          (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) R.z R.Z false k)) →
    let F := FH K hK
    let X := Q × DressedSourceParameter S.s.val S.b.val
    let family (v : X) := S.familyAt (A.weight v) S.s S.b.val rfl rfl
    (∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : ℝ × ℝ)
      (hξ : ξ ∈ (F.slice β).parameterRange)
      (split : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ),
      let signed (v : X) := movingFirstStepSignedKernel split (family v) L packing 1 S.sites v.2
      (∀ support, Continuous fun v => signed v support) ∧
      (∀ w : W, ∀ support, Continuous fun y =>
        movingFirstStepSignedKernel split (S.familyAt w S.s S.b.val rfl rfl)
          L packing 1 S.sites y support) ∧
      ∀ (w : W) (y : DressedSourceParameter S.s.val S.b.val),
        let signed := movingFirstStepSignedKernel split (S.familyAt w S.s S.b.val rfl rfl)
          L packing 1 S.sites y
        anchoredKernelNorm signed a c ≠ ⊤ ∧
        ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (S.s.val ^ 2)⁻¹) *
          anchoredKernelNorm signed a c ≤ ENNReal.ofReal (coefficientRgMovingScale CdSeed cdSeed β)) →
    ∃ (MP : CoefficientRgMatchedFlowParameters) (M : ℝ)
      (hs : MP.s₀ = S.s) (hb : MP.bStar = S.b.val),
      0 < M ∧ MP.a = a ∧ MP.c = c ∧
      MP.κ = CT.κ ∧ MP.ε = εframe.val ∧ CdReceive ≤ MP.Cd ∧ MP.cd ≤ cdReceive ∧
      HmsosI103SampledBrouwerMembersAt K hK A MP hs.symm hb.symm M ∧
      (ordinary → HmsosI103SampledMembersAt K hK S MP hs hb) := by
  obtain ⟨M, a₀, B, ηB, Cm, hM, ha₀, hB, hηB, hCm, hPrefixBudget, solve⟩ :=
    HmsosI103SampledTuningChartAt.tunedOutput_of_selectedEstimates hBrouwer hC hLref
  obtain ⟨MBase, aBase, BBase, ηBase, CmBase, hMBase, haBase, hBBase, hηBase, hCmBase, hPrefixBase, solveBase⟩ :=
    hmsosI103SampledFixedWeightMember_of_selectedEstimates hBrouwer hC hLref
  obtain ⟨cCap, hcCap, hCert⟩ := coefficientRgSampledTuningCertificationRadius_of_caps hC.le hLref
  refine ⟨2 * min (min ηB ηBase) cCap, by positivity, ?_⟩
  intro K hK Q hQ q₀ W cap extExponent extBound S A D hD L packing a c hc εdeg εframe CT CR KT hsCap hCT hCR hDeg hκT hWeight
    hDegree m G η ηShell rAct CdSeed cdSeed CdReceive cdReceive hη hηShell hAct hCdSeed hcdSeed
    hCdReceive hcdReceive hSpatial hMargin hSmall hπ hG hGcap hTaylor hBoundary hSupport hCost
    hTwo hRef hScalar hOrd ABase rReadBase hrReadBase hReadBase hTwoBase hScalarBase hOrdBase F X family hSeed
  have hHalfCap : S.s.val / 2 ≤ min (min ηB ηBase) cCap := by linarith only [hsCap]
  obtain ⟨rRead, hrRead, hRead⟩ := A.jointReadouts_of_seedNorm_and_shellBounds hQ q₀
    hMargin hSmall hπ CT CR hCT hCR hRef hG hGcap hTaylor
  obtain ⟨rTree, hrTree, hrTreeCT, hTrees⟩ := A.physical.shellsAndTrees_of_referenceAndTrim CT hCT hScalar hOrd
  obtain ⟨rTreeBase, hrTreeBase, hrTreeBaseCT, hTreesBase⟩ :=
    ABase.shellsAndTrees_of_referenceAndTrim CT hCT hScalarBase hOrdBase
  let allowed := min rAct (min εframe.val (min 1 (min (min rRead rReadBase) (min rTree rTreeBase))))
  have hAllowed : 0 < allowed := lt_min hAct (lt_min εframe.property.1
    (lt_min one_pos (lt_min (lt_min hrRead hrReadBase) (lt_min hrTree hrTreeBase))))
  obtain ⟨e, ρ, he, hρ, hρe, heAllowed, hNormReserve, hContraction⟩ := hCert
    (half_pos S.s.property).le (hHalfCap.trans (min_le_right _ _)) hAllowed hηShell
  have heAct : e ≤ rAct := heAllowed.trans (min_le_left _ _)
  have heSplit : e ≤ min εframe.val (min 1 (min (min rRead rReadBase) (min rTree rTreeBase))) :=
    heAllowed.trans (min_le_right _ _)
  have heDeg : e ≤ εframe.val := heSplit.trans (min_le_left _ _)
  have he₁ : e ≤ 1 := (heSplit.trans (min_le_right _ _)).trans (min_le_left _ _)
  have heRadii : e ≤ min (min rRead rReadBase) (min rTree rTreeBase) :=
    (heSplit.trans (min_le_right _ _)).trans (min_le_right _ _)
  have heRead : e ≤ rRead := heRadii.trans ((min_le_left _ _).trans (min_le_left _ _))
  have heReadBase : e ≤ rReadBase := heRadii.trans ((min_le_left _ _).trans (min_le_right _ _))
  have heTree : e ≤ rTree := heRadii.trans ((min_le_right _ _).trans (min_le_left _ _))
  have heTreeBase : e ≤ rTreeBase := heRadii.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρCT : ρ ≤ CT.ρ := (hρe.trans he₁).trans CT.rho_ge_one
  let κ : {u : ℝ // 0 < u} := ⟨CT.κ, CT.κ_pos⟩
  let lift := 1 + 2 * (CT.CL * CT.ρ⁻¹ ^ 2)
  have hLift : 1 ≤ lift := le_add_of_nonneg_right (by positivity [CT.CL_pos])
  let comp := 2 + 64 * Real.rpow εframe.val (-(2 : ℝ)) * M
  let compBase := 2 + 64 * Real.rpow εframe.val (-(2 : ℝ)) * MBase
  let compensation := max comp compBase
  let Cd := max CdReceive (compensation * (lift * CdSeed))
  let cd := min cdReceive cdSeed
  let geometry := 3 * (S.constants.scale / S.s.val) + 1
  have hGeomNonneg : 0 ≤ geometry := by dsimp [geometry]; positivity [S.constants.scale_pos, S.s.property]
  let Cm' := max (max Cm CmBase) (geometry * max M MBase)
  have hGeomTune : geometry * M ≤ Cm' :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hGeomNonneg).trans (le_max_right _ _)
  have hGeomBase : geometry * MBase ≤ Cm' :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hGeomNonneg).trans (le_max_right _ _)
  let MP : CoefficientRgMatchedFlowParameters :=
    ⟨Cd, cd, Cm', hCdReceive.trans_le (le_max_left _ _), lt_min hcdReceive hcdSeed,
      hCm.trans_le ((le_max_left _ _).trans (le_max_left _ _)), criticalHistoryExponent, by norm_num [criticalHistoryExponent],
      S.s, S.b.val, CT.κ, ρ, εframe.val, a, c, S.s⟩
  let d₀ := coefficientRgMovingScale CdSeed cdSeed
  let d (β : ℝ) := lift * d₀ β
  let dMember := coefficientRgMovingScale Cd cd
  have hd₀ : Tendsto d₀ atTop (𝓝 0) := firstBulkRate_tendsto_zero CdSeed cdSeed hcdSeed
  have hd : Tendsto d atTop (𝓝 0) := by simpa only [mul_zero] using hd₀.const_mul lift
  have hdM : Tendsto dMember atTop (𝓝 0) := firstBulkRate_tendsto_zero Cd cd MP.cd_pos
  have hBlim : Tendsto (fun β => B * d β) atTop (𝓝 0) := by simpa only [mul_zero] using hd.const_mul B
  have hUlim : Tendsto (fun β => a₀ * (B * d β)) atTop (𝓝 0) := by simpa only [mul_zero] using hBlim.const_mul a₀
  have hMatchlim : Tendsto (fun β => M * d β) atTop (𝓝 0) := by simpa only [mul_zero] using hd.const_mul M
  have hSmalllim : Tendsto (fun β => MP.C * dMember β ^ 2) atTop (𝓝 0) := by
    simpa using (hdM.pow 2).const_mul MP.C
  have hBBaseLim : Tendsto (fun β => BBase * d β) atTop (𝓝 0) :=
    by simpa only [mul_zero] using hd.const_mul BBase
  have hUBaseLim : Tendsto (fun β => aBase * (BBase * d β)) atTop (𝓝 0) :=
    by simpa only [mul_zero] using hBBaseLim.const_mul aBase
  have hMatchBaseLim : Tendsto (fun β => MBase * d β) atTop (𝓝 0) :=
    by simpa only [mul_zero] using hd.const_mul MBase
  have hCommon :
      ∀ᶠ β : ℝ in atTop,
        d β ≤ min (min 1 KT.ε₀) (min (e / 2) (e ^ 2)) ∧ d β < rAct ∧
        B * d β ≤ min e ηB ∧ a₀ * (B * d β) ≤ ρ ∧ M * d β < S.b.val * S.s.val ∧
        BBase * d β ≤ min e ηBase ∧ aBase * (BBase * d β) ≤ ρ ∧ MBase * d β < S.b.val * S.s.val ∧
        dMember β ≤ εframe.val ^ 2 ∧ MP.C * dMember β ^ 2 < 1 := by
    filter_upwards [
      hd.eventually_le_const (lt_min (lt_min one_pos KT.epsilon_pos) (lt_min (half_pos he) (pow_pos he 2))),
      hd.eventually_lt_const hAct, hBlim.eventually_le_const (lt_min he hηB), hUlim.eventually_le_const hρ,
      hMatchlim.eventually_lt_const (mul_pos S.b.property S.s.property),
      hBBaseLim.eventually_le_const (lt_min he hηBase), hUBaseLim.eventually_le_const hρ,
      hMatchBaseLim.eventually_lt_const (mul_pos S.b.property S.s.property),
      hdM.eventually_le_const (by positivity [εframe.property.1] : 0 < εframe.val ^ 2),
      hSmalllim.eventually_lt_const zero_lt_one] with β h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩
  have hEvent := hSeed.and hCommon
  have hdRate (β : ℝ) (hβ : β ∈ (F.slice β).betaRange) :
      compensation * d β ≤ dMember β := by
    have hβpow := Real.rpow_nonneg ((F.slice β).beta_positive β hβ).le (2 / 5)
    have hexp : Real.exp (-cdSeed * Real.rpow β (2 / 5)) ≤ Real.exp (-cd * Real.rpow β (2 / 5)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right cdReceive cdSeed)) hβpow)
    have hh := mul_le_mul (le_max_right CdReceive (compensation * (lift * CdSeed))) hexp
      (Real.exp_nonneg _) MP.Cd_pos.le
    simpa only [d, d₀, dMember, coefficientRgMovingScale, mul_assoc] using hh
  have hLiftpos := zero_lt_one.trans_le hLift
  have hRateLift (β : ℝ) : d₀ β ≤ d β := by
    have hd₀pos : 0 < d₀ β := mul_pos hCdSeed (Real.exp_pos _)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hLift hd₀pos.le
  have hReadoutRate (β : ℝ) : (2 * (CT.CL * CT.ρ⁻¹ ^ 2)) * d₀ β ≤ d β := by
    apply mul_le_mul_of_nonneg_right _ (mul_pos hCdSeed (Real.exp_pos _)).le
    dsimp [lift]
    linarith
  refine ⟨MP, M, rfl, rfl, hM, rfl, rfl, rfl, rfl, le_max_left _ _, min_le_left _ _, ?_, ?_⟩
  · change HmsosI103SampledBrouwerMembersAt K hK A MP rfl rfl M
    unfold HmsosI103SampledBrouwerMembersAt
    filter_upwards [hEvent] with β ⟨hSeedβ, hdSmall, hdAct, hBd, hu, hMatch, _, _, _, hMember, hSmallM⟩
    intro hβ ξ hξ q
    let hξβ := coefficientRgMemSliceParameterRange F hξ β
    obtain ⟨split⟩ := propFermionInputCoefficientSplitting (F.slice β) β hβ ξ hξβ
    obtain ⟨hSigned, _, hAnchorAll⟩ := hSeedβ hβ ξ hξβ split
    have hAnchor (v : X) := hAnchorAll (A.weight v) v.2
    have hSep (v : X) := A.physical.separated_at_outerScale v
    let U (v : X) : JetKernel (A.cutoff v).shell.p :=
      (movingFirstStepPhysicalInteraction split L packing (family v) v.2 S.sites a c S.s
        (A.cutoff v).shell.p (hSep v) (by exact (hAnchor v).1)).toJetKernel
    have hd₀pos : 0 < d₀ β := mul_pos hCdSeed (Real.exp_pos _)
    have hdp : 0 < d β := mul_pos hLiftpos hd₀pos
    have hd₀d := hRateLift β
    have hdBe := hd₀d.trans (hPrefixBudget (d β) hdp (hBd.trans (min_le_right _ _))).1
    have hBdη := hBd.trans (min_le_right _ _)
    have hBde := hBd.trans (min_le_left _ _)
    have hdr := (hPrefixBudget (d β) hdp hBdη).2.1
    have hInitial := (hPrefixBudget (d β) hdp hBdη).2.2
    have hReserve := hNormReserve (B * d β) (mul_nonneg hB.le hdp.le) hBde
    have hReserveE := hNormReserve e he.le le_rfl
    have hScale (v : X) : (A.cutoff v).shell.dStar = S.s :=
      (A.physical_chart v).1.trans (S.s_eq (A.weight v))
    have hs (v : X) : infraredScale (A.cutoff v).shell 0 = S.s.val := by
      simp [infraredScale, hScale v]
    obtain ⟨hCoeff, hNorm, hTrim⟩ := A.signedSeedInputs_of_anchoredBound hMargin hSmall split L packing
      a c S.s εframe CT hCT hWeight hDegree hη hSpatial hSep (fun v => (hAnchor v).1) hSigned
      (fun v => (hAnchor v).2)
    have hFinCT (v : X) : (U v).FiniteAt CT.κ CT.ρ (infraredScale (A.cutoff v).shell 0) :=
      (hs v).symm ▸ (hNorm v).trans_lt ENNReal.ofReal_lt_top
    have hFin (v : X) : (U v).FiniteAt CT.κ ρ S.s.val :=
      ((hs v) ▸ hFinCT v).of_smallerWeights S.s.property.le le_rfl hρ.le hρCT
    have hSeedAt (v : X) := hmsosI103SampledTuningSeed_of_anchoredBound split L packing S.sites
      (family v) v.2 (A.cutoff v) a c S.s (hSep v) εframe CT hCT hWeight
      (by rw [hScale v]; exact hDegree) (by rw [hScale v]; exact S.s_le_one) hη
      (by rw [hScale v]; exact hSpatial) (by rw [hScale v]; exact (hAnchor v).2) (hAnchor v).1
    have hEnd (v : X) := (hScale v) ▸ (hSeedAt v).1
    have hFirst (v : X) := coefficientRgSampledTuningReadout_le_of_normAt CT hCT (U v) S.s.property hd₀pos.le (hNorm v)
    have ht (v : X) := (hFirst v).2.trans (hReadoutRate β)
    have htSmall (v : X) : |((U v).localReadout (S.s.val / 2)).quartic.re| ≤ e / 2 :=
      (ht v).trans (hdSmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hdSq : d β ≤ e ^ 2 := hdSmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hCon := fun v => hContraction ((U v).localReadout (S.s.val / 2)).quartic.re (d β) (htSmall v) hdp.le hdSq
    have hTreeE := hTrees U hd₀pos.le (hdBe.trans hBde) heTree heAct hReserveE.1 hReserveE.2
      hρ.le (κ := CT.κ) le_rfl hρCT hFinCT hTrim
    have hTreeB := hTrees U hd₀pos.le hdBe (hBde.trans heTree) (hBde.trans heAct) hReserve.1 hReserve.2
      (mul_nonneg ha₀.le (mul_nonneg hB.le hdp.le)) (κ := CT.κ) le_rfl (hu.trans hρCT) hFinCT hTrim
    obtain ⟨hMass, hSlope, _, hPrefix⟩ := hRead U hd₀pos.le hdBe (hBde.trans (heTree.trans hrTreeCT))
      (hBde.trans heRead) (mul_nonneg ha₀.le (mul_nonneg hB.le hdp.le)) hdr hCoeff hNorm hTrim
      (fun v => (add_le_add (ht v) le_rfl).trans hInitial)
      (fun v H hH => let h := hTreeB v H hH; ⟨h.1, h.2.1⟩)
    have hdRate' := (mul_le_mul_of_nonneg_right (le_max_left comp compBase) hdp.le).trans (hdRate β hβ)
    have hTwoV (v : X) := hTwo.forcing_of_selectedEndpoint hDeg hκT v
      (movingFirstStepPhysicalInteraction split L packing (family v) v.2 S.sites a c S.s
        (A.cutoff v).shell.p (hSep v) (hAnchor v).1) rfl (d β) hdp.le
      (hdSmall.trans ((min_le_left _ _).trans (min_le_right _ _)))
      ((hEnd v).trans (ENNReal.ofReal_le_ofReal hd₀d))
    have hPoint := solve A MP split L packing εframe κ (d β) rAct e hSep (fun v => (hAnchor v).1)
      hc rfl rfl rfl ((le_max_left _ _).trans (le_max_left _ _)) hGeomTune
      (hHalfCap.trans ((min_le_left _ _).trans (min_le_left _ _))) hρ hρe
      hBde heAct heDeg hu hdp (hdSmall.trans ((min_le_left _ _).trans (min_le_left _ _))) hBdη hMatch hdAct
      hdRate' hMember hSmallM (fun v => hBoundary (A.weight v)) (fun v => hSupport (A.weight v))
      (fun v => hCost (A.weight v)) hFin (fun v => (hEnd v).trans (ENNReal.ofReal_le_ofReal hd₀d)) hMass hSlope
      (fun v => (hFirst v).1.trans (hReadoutRate β)) ht (fun v => (hCon v).1) hTwoV
      (hCon (q, ⟨0, by simpa [physicalChartParameterNorm] using mul_nonneg S.b.property.le S.s.property.le⟩)).2.1
      (hCon (q, ⟨0, by simpa [physicalChartParameterNorm] using mul_nonneg S.b.property.le S.s.property.le⟩)).2.2
      hScalar (fun v H hH => (hTreeE v H hH).2.2) hPrefix q
    obtain ⟨y, _, O, hy, hO, _, hComp, hTie, _⟩ := hPoint
    have hdM' : d β ≤ dMember β := by
      have hCompOne : 1 ≤ comp := by
        dsimp [comp]
        nlinarith only [mul_nonneg (Real.rpow_nonneg εframe.property.1.le (-(2 : ℝ))) hM.le]
      exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hCompOne hdp.le : d β ≤ comp * d β).trans hdRate'
    exact ⟨y, hy.trans (mul_le_mul_of_nonneg_left hdM' hM.le),
      U (q, y), O, hO, hComp, hTie⟩

  · intro hOrdinary
    change HmsosI103SampledMembersAt K hK S MP rfl rfl
    unfold HmsosI103SampledMembersAt
    filter_upwards [hEvent] with β ⟨hSeedβ, hdSmall, hdAct, _, _, _, hBd, hu, hMatch, hMember, hSmallM⟩
    intro hβ ξ hξ w
    let hξβ := coefficientRgMemSliceParameterRange F hξ β
    obtain ⟨split⟩ := propFermionInputCoefficientSplitting (F.slice β) β hβ ξ hξβ
    obtain ⟨_, hSigned, hAnchor⟩ := hSeedβ hβ ξ hξβ split
    let Y := DressedSourceParameter S.s.val S.b.val
    let DBase (v : Y) := ABase.cutoff (w, v)
    let KBase := S.familyAt w S.s S.b.val rfl rfl
    have hSep (v : Y) := ABase.separated_at_outerScale (w, v)
    let E (v : Y) := movingFirstStepPhysicalInteraction split L packing KBase v S.sites a c S.s
      (DBase v).shell.p (hSep v) (hAnchor w v).1
    let U (v : Y) : JetKernel (DBase v).shell.p := (E v).toJetKernel
    let UAll (v : W × Y) : JetKernel (ABase.cutoff v).shell.p :=
      (movingFirstStepPhysicalInteraction split L packing (S.familyAt v.1 S.s S.b.val rfl rfl)
        v.2 S.sites a c S.s (ABase.cutoff v).shell.p (ABase.separated_at_outerScale v)
        (hAnchor v.1 v.2).1).toJetKernel
    have hScale (v : W × Y) := ABase.scale_eq v
    have hs (v : W × Y) : infraredScale (ABase.cutoff v).shell 0 = S.s.val := by
      simp [infraredScale, hScale v]
    have hSeedAt (v : W × Y) := hmsosI103SampledTuningSeed_of_anchoredBound split L packing S.sites
      (S.familyAt v.1 S.s S.b.val rfl rfl) v.2 (ABase.cutoff v) a c S.s
      (ABase.separated_at_outerScale v) εframe CT hCT hWeight
      (by rw [hScale v]; exact hDegree) (by rw [hScale v]; exact S.s_le_one) hη
      (by rw [hScale v]; exact hSpatial) (by rw [hScale v]; exact (hAnchor v.1 v.2).2) (hAnchor v.1 v.2).1
    have hNorm (v : W × Y) : (UAll v).normAt CT.κ CT.ρ S.s.val ≤ ENNReal.ofReal (d₀ β) :=
      (congrArg Subtype.val (hScale v)) ▸ (hSeedAt v).2.1
    have hTrim (v : W × Y) := (hSeedAt v).2.2
    have hFinCT (v : W × Y) : (UAll v).FiniteAt CT.κ CT.ρ (infraredScale (ABase.cutoff v).shell 0) :=
      (hs v).symm ▸ (hNorm v).trans_lt ENNReal.ofReal_lt_top
    have hFin (v : Y) : (U v).FiniteAt CT.κ ρ S.s.val :=
      ((hs (w, v)) ▸ hFinCT (w, v)).of_smallerWeights S.s.property.le le_rfl hρ.le hρCT
    have hEnd (v : Y) := (hScale (w, v)) ▸ (hSeedAt (w, v)).1
    have hCoeff (n l p) : Continuous fun v => (U v).value n l p :=
      coefficientRgMovingFirstStep_jetKernel_continuous_of_signedCoefficients split L packing S.sites
        (fun _ => KBase) id a c S.s (fun v => (DBase v).shell.p)
        (hmsosI103SampledPoints_continuous_fixedWeight S D hD w) hSep
        (fun v => (hAnchor w v).1) (hSigned w) n l p
    have hd₀pos : 0 < d₀ β := mul_pos hCdSeed (Real.exp_pos _)
    have hdp : 0 < d β := mul_pos hLiftpos hd₀pos
    have hd₀d := hRateLift β
    have hBdη := hBd.trans (min_le_right _ _)
    have hBde := hBd.trans (min_le_left _ _)
    obtain ⟨hdB, hdr, hInitial⟩ := hPrefixBase (d β) hdp hBdη
    have hdBe := hd₀d.trans hdB
    have hPrefixReserve := hNormReserve (BBase * d β) (mul_nonneg hBBase.le hdp.le) hBde
    have hCertReserve := hNormReserve e he.le le_rfl
    have hFirst (v : W × Y) :=
      coefficientRgSampledTuningReadout_le_of_normAt CT hCT (UAll v) S.s.property hd₀pos.le (hNorm v)
    have ht (v : W × Y) := (hFirst v).2.trans (hReadoutRate β)
    have htSmall (v : W × Y) : |((UAll v).localReadout (S.s.val / 2)).quartic.re| ≤ e / 2 :=
      (ht v).trans (hdSmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hdSq : d β ≤ e ^ 2 := hdSmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hCon (v : W × Y) :=
      hContraction ((UAll v).localReadout (S.s.val / 2)).quartic.re (d β) (htSmall v) hdp.le hdSq
    have hTreeE := hTreesBase UAll hd₀pos.le (hdBe.trans hBde) heTreeBase heAct
      hCertReserve.1 hCertReserve.2 hρ.le (κ := CT.κ) le_rfl hρCT hFinCT hTrim
    have hu₀ := mul_nonneg haBase.le (mul_nonneg hBBase.le hdp.le)
    have hTreeB := hTreesBase UAll hd₀pos.le hdBe (hBde.trans heTreeBase) (hBde.trans heAct)
      hPrefixReserve.1 hPrefixReserve.2 hu₀ (κ := CT.κ) le_rfl (hu.trans hρCT) hFinCT hTrim
    obtain ⟨hMass, hSlope, _, hPrefix⟩ := hReadBase hOrdinary w U hd₀pos.le hdBe
      (hBde.trans (heTreeBase.trans hrTreeBaseCT)) (hBde.trans heReadBase) hu₀ hdr hCoeff
      (fun v => hNorm (w, v)) (fun v => hTrim (w, v))
      (fun v => (add_le_add (ht (w, v)) le_rfl).trans hInitial)
      (fun v H hH => let h := hTreeB (w, v) H hH; ⟨h.1, h.2.1⟩)
    have hdRate' := (mul_le_mul_of_nonneg_right (le_max_right comp compBase) hdp.le).trans (hdRate β hβ)
    have hTwoV (v : Y) := hTwoBase.forcing_of_selectedEndpoint hDeg hκT (w, v)
      (E v) rfl (d β) hdp.le (hdSmall.trans ((min_le_left _ _).trans (min_le_right _ _)))
      ((hEnd v).trans (ENNReal.ofReal_le_ofReal hd₀d))
    let y₀ : Y := ⟨0, by simpa [physicalChartParameterNorm] using mul_nonneg S.b.property.le S.s.property.le⟩
    have hPoint := solveBase D hD w MP split L packing εframe κ (d β) rAct e hSep (fun v => (hAnchor w v).1)
      hc rfl rfl rfl ((le_max_right _ _).trans (le_max_left _ _)) hGeomBase
      (hHalfCap.trans ((min_le_left _ _).trans (min_le_right _ _))) hρ hρe
      hBde heAct heDeg hu hdp (hdSmall.trans ((min_le_left _ _).trans (min_le_left _ _))) hBdη hMatch hdAct
      hdRate' hMember hSmallM (hBoundary w) (hSupport w) (hCost w)
      hFin (fun v => (hEnd v).trans (ENNReal.ofReal_le_ofReal hd₀d)) hMass hSlope
      (fun v => (hFirst (w, v)).1.trans (hReadoutRate β)) (fun v => ht (w, v))
      (fun v => (hCon (w, v)).1) hTwoV (hCon (w, y₀)).2.1 (hCon (w, y₀)).2.2
      (fun v => hScalarBase (w, v)) (fun v H hH => (hTreeE (w, v) H hH).2.2) hPrefix
    obtain ⟨y, O, hO, hInit, hTie⟩ := hPoint
    exact ⟨DBase y, U y, y, O, hO, hInit, hTie⟩

end TiltedIsing.Impl.Transfer
