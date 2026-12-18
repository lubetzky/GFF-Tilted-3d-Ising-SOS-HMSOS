-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledBulkFamily
public import TiltedIsing.Impl.Transfer.HmsosSampledBulkPointwiseTaylor
import Mathlib.Tactic

/-! # Feeding the sampled shell estimates into the canonical bulk response -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Filter
open scoped ENNReal

/-- The shell and initial trim estimates used by the running Taylor proof.
All estimates concern the same compensated, chart-tied member. The
degree weight is the weight of the estimates. The pinned row keeps
the two jet orders (Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
@[expose] def HmsosSampledBulkShellBoundsAt
    [LinearOrder FieldOccurrence] (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {U : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep U cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters) (hs : MP.s₀ = S.s) (hb : MP.bStar = S.b.val)
    (C : JetFlowConstants) (Cpoint : ℝ) : Prop :=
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
        let O' := O.toProduction
        let g := O'.normalizedShells
        let V := O'.initialInteraction
        (∀ j, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (g j)) ∧
        (@JetKernel.trim lastMode_commonF54SamplingKernel _ V D.shell 0).normAt
          C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * O'.dBeta) ∧
        ∀ j (l m : JetLeg × (ℤ × ℤ)),
          ‖(sourceRGPairing D g j).value l m‖ *
            jetKernelOneStepLineWeight C.κ (infraredScale D.shell j) (l.2 - m.2) ≤
            Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + m.1.2.order))

/-- At the selected first step, the ordinary shell bounds, pinned shell
bounds and initial trim give the analytic bulk response and covariance
on the compact sampled family (Theorem 5.34 [`thm:bulk-source-functional`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem hmsosCanonicalPhysicalBulkFamily_of_sampledMembers_and_shellBounds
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
    Nonempty (HmsosCanonicalPhysicalBulkFamily K hK W) := by
  obtain ⟨C₀, c, r, hC₀, hc, hr, hBound⟩ :=
    hmsosSampledBulkPointwiseTaylor_of_pressureMargin_and_initialTrim (FH K hK)
      hexistence hparity S MP hs hb hp hfloor hcost C hcalc Cpoint hCpoint hs₁ hDegree
  apply hmsosCanonicalPhysicalBulkFamily_of_sampledMembers_and_physicalTaylor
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

end TiltedIsing.Impl.Transfer

end
