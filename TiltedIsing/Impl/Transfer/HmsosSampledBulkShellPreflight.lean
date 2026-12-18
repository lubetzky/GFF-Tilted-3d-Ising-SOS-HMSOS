-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledBulkShellAssembly
import TiltedIsing.Impl.Transfer.HmsosSampledBulkCalculus
import TiltedIsing.Impl.Transfer.HmsosTunedLastModeEndpointTrim
import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget
import TiltedIsing.Impl.RG.CoefficientRgSourceMergerPhysicalShell
import Mathlib.Tactic

/-! # Choosing bulk shell and trim constants before the matched member -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Filter
open scoped ENNReal Topology

set_option backward.isDefEq.respectTransparency false in
/-- A common support constant determines the shell calculus and an
outer-scale ceiling before the first-step selection. On each tied
member satisfying the endpoint reserves, the causal normalization gives
the shell estimates and the compensated endpoint budget gives its first
trim. The cutoff and degree reserves are part of the tuple selection
(Lemma 5.26 [`lem:dressed-dispersion-family`]; Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem hmsosSampledBulkShellBoundsAt_of_support_and_endpointReserves
    [LinearOrder FieldOccurrence] (support κEndpoint : ℝ)
    (hSupport : 0 < support) (hEndpoint : 0 < κEndpoint) :
    ∃ (sCap : ℝ) (C : JetFlowConstants) (Cpoint : ℝ),
      0 < sCap ∧ 0 < Cpoint ∧ @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C ∧
      ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
        {U : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
        (S : HmsosSampledNormalizationFirstStep U cap extExponent extBound)
        (MP : CoefficientRgMatchedFlowParameters) (hs : MP.s₀ = S.s) (hb : MP.bStar = S.b.val),
      S.constants.scale ≤ support * S.s.val →
      MP.s₀.val ≤ sCap → κEndpoint ≤ MP.κ →
      Real.sqrt 2 * C.ρ ≤ MP.ε⁻¹ →
      MP.s₀.val ≤ 1 ∧ 2 * C.ρ * Real.sqrt MP.s₀.val < 1 ∧
        HmsosSampledBulkShellBoundsAt K hK S MP hs hb C Cpoint := by
  obtain ⟨η, outer, κ₀, c₁, cΓ, Cpoint, hη, hOuter, hκ₀, hc₁, hcΓ, hPoint, shells⟩ :=
    matchedBulkFlow_physicalMergerBounds_of_supportBound support hSupport
  obtain ⟨cInit, κInit, hInit, hκInit, trim⟩ := lastMode_sampledMatchedInitialTrims_of_endpointReserves
  letI : JetSamplingKernel := lastMode_commonF54SamplingKernel
  obtain ⟨κCalc, hκCalc, chooseCalc⟩ := sampledBulk_choose_calculus_constants_of_trimCost cInit
  have hRoot : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let geometric := min κ₀ (κEndpoint / Real.sqrt 2)
  let κ : {x : ℝ // 0 < x} :=
    ⟨min geometric (min κInit κCalc),
      lt_min (lt_min hκ₀ (div_pos hEndpoint hRoot)) (lt_min hκInit hκCalc)⟩
  have hκle₀ : κ.val ≤ κ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hκleInit : κ.val ≤ κInit := (min_le_right _ _).trans (min_le_left _ _)
  have hκleCalc : κ.val ≤ κCalc := (min_le_right _ _).trans (min_le_right _ _)
  have hκEndpoint : Real.sqrt 2 * κ.val ≤ κEndpoint :=
    (mul_comm _ _).le.trans ((le_div_iff₀ hRoot).mp ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨C, hCκ, hC₁, hCΓ, hCInit, hCalc⟩ := chooseCalc κ hκleCalc c₁ cΓ hc₁ hcΓ
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  let sCap := min outer (min 1 (1 / (16 * C.ρ ^ 2)))
  have hCap : 0 < sCap := lt_min hOuter (lt_min one_pos (by positivity))
  refine ⟨sCap, C, Cpoint, hCap, hPoint, hCalc, ?_⟩
  intro K hK U cap extExponent extBound S MP hs hb hSupportS hS hκReserve hρReserve
  have hS' := hS.trans (min_le_right _ _)
  refine ⟨hS'.trans (min_le_left _ _), ?_, ?_⟩
  · have he : Real.sqrt MP.s₀.val ≤ 1 / (4 * C.ρ) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, (hS'.trans (min_le_right _ _)).trans_eq ?_⟩
      ring
    have h := mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hρ.le)
    have hEq : 2 * C.ρ * (1 / (4 * C.ρ)) = 1 / 2 := by field_simp [hρ.ne'] <;> norm_num
    rw [hEq] at h
    exact h.trans_lt (by norm_num)
  unfold HmsosSampledBulkShellBoundsAt
  let rate (β : ℝ) := coefficientRgMovingScale MP.Cd MP.cd β
  have hRate := firstBulkRate_tendsto_zero MP.Cd MP.cd MP.cd_pos
  have hRate₂ : Tendsto (fun β => MP.C * (rate β) ^ 2) atTop (nhds 0) := by
    simpa [rate, coefficientRgMovingScale, neg_mul] using (hRate.pow 2).const_mul MP.C
  filter_upwards [eventually_ge_atTop (0 : ℝ), hRate₂.eventually_le_const hη] with β hβpos hβsmall
  intro hβ ξ hξ w Kf D O hMember hTie L M y Q hSep hNorm hChart hInitial O' g V
  obtain ⟨hbStar, Wt, hsFast, hbFast, Lt, Mt, yt, _, hScale, _, _, hFast, _, hDscale,
    hCenters, hD, hLinear, hA, hChi, _⟩ := hTie
  let fast := kasteleynMovingFastFamilyOf w.val.toLiquidHoneycombWeights Wt
    MP.s₀ MP.bStar hbStar hsFast hbFast
  have hS2 : S2PhysicalChart fast yt D :=
    ⟨Subtype.ext hDscale, hCenters.symm, hD, hLinear, hA, hChi⟩
  have hSupp : firstStepFamilyMovingSupportConstant fast.source ≤ support := by
    apply le_of_mul_le_mul_right _ MP.s₀.property
    change firstStepFamilyMovingSupportConstant
      (kasteleynDressedDispersionSourceWith w.val.toLiquidHoneycombWeights Wt) * MP.s₀.val ≤ _
    rw [← hScale, hs]
    exact hSupportS
  have hMP := (O.isMatchedFlowMember_toProduction_iff MP ((FH K hK).slice β) β hβ ξ hξ
    w.val.toLiquidHoneycombWeights).mpr hMember
  obtain ⟨hBeta, _, hCd, hcd, _, _, _, hUniform, _, hCausal, _⟩ := hMP
  have hβrate : O'.dBeta = rate β := by
    rw [O'.dBeta_eq, hBeta, hCd, hcd]
    simp only [rate, coefficientRgMovingScale, neg_mul]
  have hsh := shells w.val.toLiquidHoneycombWeights fast rfl hSupp
    (hS.trans (min_le_left _ _)) yt D hS2 O' hCausal
    (CoefficientRgMatchedBulkFlowOutput.hasCausalNormalization_of_flowIsCausal hCausal hUniform)
    (by rwa [hβrate])
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [hCκ, hC₁, hCΓ]
    exact lastMode_sourceShellBounds_weakenWeight κ.property.le hκle₀ (hsh j).1
  · have htrim := (trim MP O' S.sites MP.Cd MP.cd C.κ C.ρ C.ρ
      hMember hβpos C.κ_pos (hCκ.symm ▸ hκleInit) hρ le_rfl
      ((hCκ.symm ▸ hκEndpoint).trans hκReserve) hρReserve).2.1
    have hrate : coefficientRgMovingScale (max MP.Cd MP.Cd) (min MP.cd MP.cd) β = O'.dBeta := by
      rw [max_self, min_self, hβrate]
    rw [hrate] at htrim
    exact htrim.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCInit (by norm_num)) O'.dBeta_pos.le))
  · intro j l m
    rw [hCκ]
    exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκle₀ (Real.sqrt_nonneg _)))
      (norm_nonneg _)).trans ((hsh j).2 l m)

/-- The compact canonical bulk family at a sampled tuple selected
with the common support, cutoff and endpoint reserves. The numerical
guards precede the sampled tuple. Both source radii and responses are
then uniform in the matched members (Theorem 5.34 [`thm:bulk-source-functional`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem hmsosCanonicalPhysicalBulkFamily_of_sampledMembers_and_endpointReserves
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
      Nonempty (HmsosCanonicalPhysicalBulkFamily K hK W) := by
  obtain ⟨sCap, C, Cpoint, hsCap, hPoint, hCalc, hPreflight⟩ :=
    hmsosSampledBulkShellBoundsAt_of_support_and_endpointReserves support κEndpoint hSupport hEndpoint
  refine ⟨sCap, C.ρ, hsCap, zero_lt_one.trans_le C.rho_ge_one, ?_⟩
  intro K hK W U cap extExponent extBound S MP hs hb hSupportS hScale hκ hρ
    hWeights hBase p hp hFloor hCost
  obtain ⟨hs₁, hDegree, hShell⟩ := hPreflight K hK S MP hs hb hSupportS hScale hκ hρ
  exact hmsosCanonicalPhysicalBulkFamily_of_sampledMembers_and_shellBounds
    hexistence hparity S MP hs hb hWeights hBase hp hFloor hCost C hCalc Cpoint hPoint hs₁ hDegree hShell

end TiltedIsing.Impl.Transfer

end
