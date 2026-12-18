-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosLastModeFramedSourceConvergence
public import TiltedIsing.Impl.Transfer.LastModeF54SampledSourceUVReadout
import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationSourceUVDisc

/-! # Uniform ultraviolet scalar comparison for the framed sourced partition -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann Filter
open scoped Classical Topology FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The ultraviolet scalar of the physical partition prefix has the
stretched-exponential error, using the same member and spatial logarithm
as the framed normalization. The bulk input is its signed first-step
scalar readout. The common radius, rate and support prefactors precede
temperature, and the size threshold precedes the member and twist
(eq. (5.40) [`eq:finite-source-shell-difference`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosLastModeFramedUVDisc_atFirstStep_of_bulkReadout
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
    (B : LastModeSampledFrameCalculus ((FH K hK).slice 0).shapeConstant)
    (MP : CoefficientRgMatchedFlowParameters)
    (S : HmsosSampledNormalizationFirstStep W
      (hmsosSampledNormalizationFrameCutoffCap hexistence hparity K hK W hW
        MP.c extExponent extBound hExtBound B).val extExponent extBound) :
    ∃ (r c : ℝ) (C : Finset CoefficientRgEdge → ℝ),
      0 < r ∧ 0 < c ∧ (∀ E, 0 < C E) ∧
      ∀ᶠ β in atTop, ∀ (hβ : β ∈ ((FH K hK).slice β).betaRange) (E : Finset CoefficientRgEdge),
        ∃ N : ℕ, ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
          (Q : RGCoefficientSplitCertificate ((FH K hK).slice β) β hβ ξ
            (coefficientRgMemSliceParameterRange (FH K hK) hξ β))
          (v : W) (m : LastModeSampledNormalizationMember (S.exactZero v))
          (T : RGTorusShape) (hT : T ∈ ((FH K hK).slice β).tori), N ≤ T.scale →
        ∀ y, IsUnitTwist y → ∀ (stop : LastModeMovingCoordinates T y),
          (⟨stop.family, stop.member⟩ : Σ G : DressedDispersionSourceFastFamily,
            DressedSourceParameter G.s₀.val G.bStar) = ⟨(S.exactZero v).toFast, m.param⟩ →
        ∀ {n : ℕ} (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
          (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
          (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
          (A : CoefficientRgFiniteSource E), ‖A‖ ≤ r / (E.card + 1) →
          let part := coefficientRgFirstStepUltravioletSource kernel E A
          HasSum (hmsosMovingFirstStepSourceSummand Q (S.family v) L packing S.sites m.param E A ∅) part →
          let marks := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
          let V a := lastModeSampledSourceSpatialInput ((FH K hK).slice β) β ξ hT (S.cut v) y MP.c.val out marks a
          let cov := witnessMovingPhysicalSiteCovariance T stop.family stop.member y
          let log a := ∑' j, firstSourceOrdinaryLogCoefficient
            (firstSourceExternalMomentSeries (externalCovarianceFunctional cov) (V a)) j
          ‖grassmannScalarPart n (log (torusFirstStepProjectSources T E A) - log 0) - part‖ ≤
            C E * Real.exp (-c * Real.sqrt (T.scale : ℝ)) := by
  let F := (FH K hK).slice 0
  obtain ⟨c, rUV, C, hc, hrUV, hC, huv⟩ :=
    hmsosSampledUVDisc_atFirstStep_of_externalInputs F hexistence hparity hW S
  obtain ⟨rLog, _, hrLog, _, hlog⟩ := hmsosSampledSourceConvergence_atFirstStep
    hexistence hparity K hK W hW extExponent extBound hExtBound B MP S
  let r := min rUV rLog
  have hr : 0 < r := lt_min hrUV hrLog
  refine ⟨r, c, C, hr, hc, hC, ?_⟩
  filter_upwards [huv, hlog] with β huv hlog
  intro hβ E
  obtain ⟨Nuv, huv⟩ := huv hβ E
  obtain ⟨Nlog, hlog⟩ := hlog hβ
  refine ⟨max Nuv Nlog, ?_⟩
  intro ξ hξ Q v m T hT hN y hy stop hsame n out L packing kernel A hA part hbulk
  have hAuv : ‖A‖ ≤ rUV / ((E.card : ℝ) + 1) :=
    hA.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
  have hAlog : ‖A‖ ≤ rLog / ((E.card : ℝ) + 1) :=
    hA.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))
  have hcutLog := (le_max_right Nuv Nlog).trans hN
  have hfamily := congrArg Sigma.fst hsame
  have hA' := (hlog ξ hξ v T hT hcutLog y hy stop hfamily out E A hAlog).1
  have hzero := (hlog ξ hξ v T hT hcutLog y hy stop hfamily out E (0 : CoefficientRgFiniteSource E)
    (by simpa only [norm_zero] using div_nonneg hrLog.le (by positivity : 0 ≤ (E.card : ℝ) + 1))).1
  have hprojZero : torusFirstStepProjectSources T E (0 : CoefficientRgFiniteSource E) = 0 := by
    funext e
    simp [torusFirstStepProjectSources]
  rw [hprojZero] at hzero
  obtain ⟨htorus, _, hbound⟩ := huv ξ hξ Q v T hT y hy m.param L packing
    ((le_max_left Nuv Nlog).trans hN) A hAuv
  exact hmsosSampledFramedUVScalar_le_of_tupleDisc S v Q hT stop m.param hsame MP.c.val
    MP.c.property.ne' out L packing kernel E A (C E) c hA' hzero htorus hbulk hbound

end TiltedIsing.Impl.Transfer
