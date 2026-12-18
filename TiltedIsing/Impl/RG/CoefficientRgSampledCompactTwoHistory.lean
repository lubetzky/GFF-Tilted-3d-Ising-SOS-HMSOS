-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledCompactResidualSize
public import TiltedIsing.Impl.RG.CoefficientRgSampledCompactReferenceBounds
public import TiltedIsing.Impl.RG.CoefficientRgSampledTwoHistoryBudget
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2SampledEstimates
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2SampledRestriction
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2SampledUniformReference
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2FlatDerivatives
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2NonreferenceCauchy
import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrescribedAnalytic
import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceCommonSlope
import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2Symmetry
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedChartTransport
import TiltedIsing.Impl.RG.CoefficientRgCriticalHistoryDirections
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightPhysicalBetaEndpoint
import Mathlib.Tactic

/-! # Compact-uniform two-history forcing on the sampled flow -/

public section

open Set Metric
open scoped ENNReal

namespace TiltedIsing.Impl.RG

open Dimers

/-- The residual fixes a common constant and outer cutoff ceiling before the
selected chart family. The flat contribution is absorbed by shrinking the
activity radius uniformly over that family. In the tuning application the
index is the selected compact weight and matching-parameter pair. -/
theorem i103SampledCompactTwoHistory_of_S2
    (hS2 : S2) (support : ℝ) (hSupport : 0 < support)
    (κmax : {u : ℝ // 0 < u}) :
    ∃ (K : JetFlowConstants) (εdeg : ConditionalRGDegreeParameter) (S C : ℝ),
      0 < S ∧ 0 < C ∧ K.κ ≤ κmax.val ∧ K.ρ ≤ εdeg.val⁻¹ ∧
      @JetFlowCalculusBounds coefficientRgReferenceSampler K ∧
      ∀ {I : Type} (i₀ : I) (w : I → LiquidHoneycombWeights)
        (F : I → DressedDispersionSourceFastFamily)
        (y : ∀ i, DressedSourceParameter (F i).s₀.val (F i).bStar)
        (charts : I → AdaptedInfraredCutoffData),
        (∀ i, (F i).source.chart = kasteleynFamilyChart (w i)) →
        (∀ i, firstStepFamilyMovingSupportConstant (F i).source ≤ support) →
        (∀ i, (F i).s₀.val ≤ S) →
        (∀ i, S2PhysicalChart (F i) (y i) (charts i)) →
        (∀ i, (charts i).shell.dStar = (charts i₀).shell.dStar) →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧
          ∀ (i : I) (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = (charts i).shell.p)
            (δ : ℝ), 0 ≤ δ → δ ≤ K.ε₀ →
            conditionalRGInfraredEndpointNorm εdeg (F i).s₀
              ⟨K.κ, K.κ_pos⟩ W.kernel ≤ ENNReal.ofReal δ →
            let U : JetKernel (charts i).shell.p := hp ▸ W.toJetKernel
            let V := coefficientRgCompensatedInitialInteraction U (F i).s₀.val (y i).val
            ∀ ε ρ : ℝ, 0 < ε → ε ≤ ε₀ → 0 ≤ ρ →
              let s := infraredScale (criticalHalfCutoff (charts i)).shell 0
              let B := fun H j => jetFlowLocalEncode (sourceSampledCausalCriticalBeta (charts i) V H j)
              CoefficientRgSampledTwoHistoryBounds
                (fun H j => B H j - coefficientRgSampledTerminalFlat (charts i) H j) s ε ρ δ C ∧
              CoefficientRgSampledTwoHistoryBounds B s ε ρ δ C := by
  obtain ⟨K, S, r, A, a, B, E, hS, hr, hA, ha, hB, hEpos, hκmax, hK, hfamily⟩ :=
    coefficientRgSampledCompactNonreferenceBeta_size_of_supportBound support hSupport κmax
  obtain ⟨KR, SR, m, d, dmax, hSR, hm, hd, _, hKR, hRef⟩ :=
    coefficientRgSampledCompactReferenceShells_of_supportBound support hSupport
  have hρ : 1 ≤ K.ρ := K.rho_ge_one
  let εdeg : ConditionalRGDegreeParameter :=
    ⟨(K.ρ + 1)⁻¹, inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hρε : K.ρ ≤ εdeg.val⁻¹ := by
    change K.ρ ≤ ((K.ρ + 1)⁻¹)⁻¹
    rw [inv_inv]
    linarith
  obtain ⟨rV, M, hrV, hM, hvariation⟩ :=
    normalizedPureReferenceBeta_terminalVariation_of_shellBounds KR hKR hm
  let M₀ := 4 * A * (1 + criticalFlowHistoryDecayConstant) + M
  let C := M₀ + M₀
  have hc : 0 ≤ criticalFlowHistoryDecayConstant :=
    inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  have hM₀ : 0 < M₀ := by dsimp only [M₀]; positivity
  have hC : 0 < C := add_pos hM₀ hM₀
  refine ⟨K, εdeg, min S SR, C, lt_min hS hSR, hC, hκmax, hρε, hK, ?_⟩
  intro I i₀ w F y charts hw hSupportF hcut hcharts hScale
  have href (i : I) := hRef (w i) (F i) (hw i) (hSupportF i)
    ((hcut i).trans (min_le_right _ _)) (y i) (charts i) (hcharts i)
  obtain ⟨t, ht, hSlopeR⟩ := coefficientRgComplexReferenceReadout_uniform_of_shellBounds KR hKR hm
  obtain ⟨r₂, M₂, hr₂, hM₂, hderiv⟩ :=
    normalizedPureReferenceBeta_flat_secondDerivative_of_shellBounds KR hKR hm
  have hsrc : (F i₀).source.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData (w i₀) :=
    dressedDispersionSourceData_eq_of_chart_eq (hw i₀)
  obtain ⟨rS₀, Cs, hrS₀, hCs, hflat⟩ :=
    coefficientRgPhysicalReferenceBeta_uniform_of_S2_and_shellBounds hS2 charts i₀
      (w i₀) (F i₀) (y i₀) hsrc (hcharts i₀) hScale
      (fun i => (href i).1.trans (href i₀).1.symm) hd KR.κ_pos KR.c₁_pos KR.cΓ_pos
      (fun i => (href i).2.2.1) (fun i => (href i).2.2.2.1)
      (fun i => (href i).2.2.2.2)
  let rS := min (rS₀ / 2) r₂
  let Cd := 5 * Cs + M₂
  have hrS : 0 < rS := lt_min (half_pos hrS₀) hr₂
  have hCd : 0 < Cd := by dsimp only [Cd]; positivity
  let b := min a K.ε₀
  have hb₀ : 0 < b := lt_min ha K.epsilon_pos
  have hbK : b ≤ K.ε₀ := min_le_right _ _
  have hb96 : b ≤ 1 / 96 := hbK.trans (K.epsilon_le.trans (min_le_left _ _))
  obtain ⟨rP, hrP, hp⟩ :=
    coefficientRgPrescribedReferencePrefixes_analytic_of_shellControl K hK
      hm hb₀ hb96
  let u := min (min r rP) (Real.sqrt ((b / 2) / B))
  have hu : 0 < u := lt_min (lt_min hr hrP) (Real.sqrt_pos.mpr (by positivity))
  let r₀ := min (min (u / 6) (K.ε₀ / 3)) (min (min r t / 2) (min rS rV))
  have hr₀ : 0 < r₀ := lt_min (lt_min (by positivity) (by positivity [K.epsilon_pos]))
    (lt_min (half_pos (lt_min hr ht)) (lt_min hrS hrV))
  let sbase := infraredScale (criticalHalfCutoff (charts i₀)).shell 0
  have hsbase : 0 < sbase :=
    div_pos (criticalHalfCutoff (charts i₀)).shell.dStar.property (by positivity)
  let reserve := Cs + Cd * criticalFlowHistoryDecayConstant + 1
  have hReserve : 0 < reserve := by dsimp only [reserve]; positivity
  let eFlat := M₀ * sbase / reserve
  have heFlat : 0 < eFlat := div_pos (mul_pos hM₀ hsbase) hReserve
  refine ⟨min r₀ eFlat, lt_min hr₀ heFlat, ?_⟩
  intro i W hW δ hδ hδK hE U V
  let D := charts i
  have hchart : S2PhysicalChart (F i) (y i) D := hcharts i
  have hmD := (href i).2.1
  have hrefD := (href i).2.2.2.2
  have hSlope (H : SourceCriticalComplexHistory) (e : ℝ)
      (he : 0 ≤ e) (het : e ≤ t) (hl : ∀ k, ‖H.lambda k‖ ≤ e) :
      CoefficientRgComplexReferenceSlopeAt D H :=
    (hSlopeR D H e he het hmD hl hrefD).reference_slope
  have hs : infraredScale D.shell 0 = (F i).s₀.val := by
    simp [infraredScale, hchart.1]
  have hs' :
      (⟨infraredScale D.shell 0, div_pos D.shell.dStar.property (by positivity)⟩ :
        {u : ℝ // 0 < u}) = (F i).s₀ := Subtype.ext hs
  have hV := coefficientRgCompensatedInitial_trim_le_of_calculusBounds
    D K hK W hW (y i).val εdeg hρε (hs'.symm ▸ hE)
  simp only [hs] at hV
  have hV₀ : (@JetKernel.trim coefficientRgReferenceSampler _ V D.shell 0).normAt
      K.κ K.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * K.cS * δ) := by
    simpa only [hs] using hV
  obtain ⟨hEsmall, hTaylor, hscalar, hshell, hsize⟩ := hfamily (w i) (F i) (hw i) (hSupportF i)
    ((hcut i).trans (min_le_left _ _)) (y i) D hchart
  have hScalarBound (l : ℕ → ℂ) (hl : ∀ k, ‖l k‖ ≤ u) (k : ℕ) :
      ‖criticalComplexScalarHistory D l k‖ < b := by
    have hs := hscalar l u hu.le ((min_le_left _ _).trans (min_le_left _ _)) hl k
    have hsq := pow_le_pow_left₀ hu.le (min_le_right _ _ : u ≤ _) 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hbound := (mul_le_mul_of_nonneg_left hsq hB.le).trans_eq
      (show B * ((b / 2) / B) = b / 2 by field_simp)
    exact (hs.trans hbound).trans_lt (by linarith)
  have hp' j := (hp D u hu ((min_le_left _ _).trans (min_le_right _ _)) hmD
    (fun z hz k => (hshell (fun _ => z) (fun _ => hz.trans (min_le_left _ _)) k true).1.2) j).1
  have hVF : (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
      K.κ K.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * K.cS * K.ε₀) := by
    rw [← coefficientRgReferenceSampler_trim D V 0]
    exact hV₀.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hδK (by positivity [K.cS_pos])))
  intro ε ρ hε he₀ hρ s beta
  have he := he₀.trans (min_le_left _ _)
  have hFlat := (le_div_iff₀ hReserve).mp (he₀.trans (min_le_right _ _))
  have hsc : s = sbase := by simp [s, sbase, infraredScale, criticalHalfCutoff_scale, hScale i]
  have hSizeFlat : Cs * ε ≤ M₀ * s := by
    rw [hsc]
    exact (mul_le_mul_of_nonneg_right (show Cs ≤ reserve by dsimp only [reserve]; linarith [mul_nonneg hCd.le hc]) hε.le).trans
      (by simpa only [mul_comm] using hFlat)
  have hChangeFlat : (Cd * criticalFlowHistoryDecayConstant) * ε ≤ M₀ * s := by
    rw [hsc]
    exact (mul_le_mul_of_nonneg_right
      (show Cd * criticalFlowHistoryDecayConstant ≤ reserve by dsimp only [reserve]; linarith)
      hε.le).trans (by simpa only [mul_comm] using hFlat)
  have hleft := he.trans (min_le_left _ _)
  have hright := he.trans (min_le_right _ _)
  have heU : 3 * ε < u := by linarith [hleft.trans (min_le_left _ _)]
  have heK : 3 * ε ≤ K.ε₀ := by linarith [hleft.trans (min_le_right _ _)]
  have heRT : 2 * ε ≤ min r t := by linarith [hright.trans (min_le_left _ _)]
  have heS : ε ≤ rS := (hright.trans (min_le_right _ _)).trans (min_le_left _ _)
  have heV : ε ≤ rV := (hright.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hεS₀ : 2 * ε ≤ rS₀ := by linarith [heS.trans (min_le_left _ _ : rS ≤ _)]
  have hε₂ : ε ≤ r₂ := heS.trans (min_le_right _ _ : rS ≤ _)
  have hflatSize q (hq : |q| ≤ ε) j :=
    hflat i q (hq.trans (by linarith)) j
  have hflatDiff := coefficientRgSampledFlatDifference_of_commonDerivatives
    (fun i j q => normalizedPureReferenceBeta (charts i) (fun _ => q) j) hCs.le hM₂ hε
    (fun i j q hq => hflat i q (hq.trans hεS₀) j)
    (fun i j q hq => hderiv (charts i) (href i).2.1 (href i).2.2.2.2 j q (by linarith)) i
  have hsize' (X : SourceCriticalComplexHistory) (hX : X.InDomain (2 * ε)) :
      ∀ j, ‖sourceCriticalComplexNonreferenceBeta D V X j‖ ≤
        A * (δ + (2 * ε) ^ 2 + 2 * ε * D.shell.dStar.val) * criticalHistoryDecay ^ j :=
    hsize V X (2 * ε) δ (by positivity) (heRT.trans (min_le_left _ _)) hδ hδK hX hV₀
      (hSlope X _ (by positivity) (heRT.trans (min_le_right _ _)) hX.2)
  have hres' : CriticalSampledTwoHistoryBounds (fun H j => beta H j - criticalSampledTerminalFlat D H j)
      s ε ρ δ M₀ := by
    refine criticalSampledResidual_twoHistory_of_complexBound D V beta hε hρ hδ hA.le hM.le
      (hvariation D hmD hrefD ε ρ hε heV hρ) ?_ hsize' ?_
    · intro H _ hH j
      let L : ℕ → ℂ := fun k => H.lambda k
      have hL (k : ℕ) : ‖L k‖ ≤ ε := by
        simpa only [L, Complex.norm_real, Real.norm_eq_abs] using hH.1 k
      have heT : ε ≤ t := (by linarith : ε ≤ 2 * ε).trans (heRT.trans (min_le_right _ _))
      apply sourceSampledCausalCriticalBeta_eq_complex_add_reference_of_commonSlope D V H
        (hSlope (criticalComplexPureHistory L) _ hε.le heT hL) _ j
      intro k hk
      have h := hScalarBound L (fun i => (hL i).trans (by linarith)) (k + 1)
      change 1 + criticalComplexScalarHistory D L (k + 1) = 0 at hk
      rw [show criticalComplexScalarHistory D L (k + 1) = -1 by linear_combination hk,
        norm_neg, norm_one] at h
      linarith
    · intro H H' _ _ hH hH' h₀ v hv j
      let Q := coefficientRgComplexHistoryOfReal
      have hv₀ : 0 ≤ v := ENNReal.toReal_nonneg
      obtain ⟨_, hq, hl⟩ := coefficientRgComplexHistoryOfReal_direction_of_small hρ hH hH' h₀
      exact sourceCriticalComplexNonreferenceBeta_diffContOnCl_of_shellControl D K hK V hVF
        (Q H) (Q H') j hε hv₀ (mul_nonneg hc hv₀)
        (add_pos_of_pos_of_nonneg hv (mul_nonneg hc hv₀)) heU heK hb₀ hbK hEpos.le hEsmall
        (fun k _ => hTaylor k)
        (coefficientRgComplexHistoryOfReal_inDomain_of_small hρ hH)
        (coefficientRgComplexHistoryOfReal_inDomain_of_small hρ hH')
        hq hl (fun l hl' => hScalarBound l (fun k => (hl' k).trans heU.le)) hp'
        (fun X hX k _ ref => (hshell (criticalComplexScalarHistory D X.lambda)
          (fun i => (hScalarBound X.lambda (fun k => (hX.2 k).trans heU.le) i).le.trans
            (min_le_left _ _)) k ref).1.2)
  refine ⟨?_, coefficientRgSampledTwoHistory_of_residual_and_absorbedFlat D beta hε hρ hδ hM₀.le
    hCs.le hCd.le hflatSize hflatDiff hSizeFlat hChangeFlat hres'⟩
  · exact CoefficientRgSampledTwoHistoryBounds.mono_constant hres'
      (le_add_of_nonneg_right hM₀.le)
      ((div_pos (criticalHalfCutoff D).shell.dStar.property (by positivity)).le) hε hρ hδ

end TiltedIsing.Impl.RG
