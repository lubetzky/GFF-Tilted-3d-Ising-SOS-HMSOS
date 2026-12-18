-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledFiniteExceptionalUV
public import TiltedIsing.Impl.Transfer.HmsosLastModeFramedSourceUVDisc
public import TiltedIsing.Impl.Transfer.LastModeF54SampledSourceUVReadout
import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationSourceUVDisc
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSourcedUVConvergence

/-! # Absolute series on the framed scalar comparison disc -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann Filter
open scoped Classical Topology FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Retain the absolute physical UV order sums on the same disc used
for the framed scalar estimate. The radius and size cutoff use the
same minima and maxima as the scalar construction (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosLastModeFramedUVDisc_and_summable_atFirstStep_of_bulkReadout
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
          (∀ U, Summable (fun j => ‖(monomialBasis n).coord U
            (firstSourceOrdinaryLogCoefficient
              (firstSourceExternalMomentSeries (externalCovarianceFunctional cov)
                (V (torusFirstStepProjectSources T E A))) j)‖)) ∧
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
  refine ⟨hA', ?_⟩
  exact hmsosSampledFramedUVScalar_le_of_tupleDisc S v Q hT stop m.param hsame MP.c.val
    MP.c.property.ne' out L packing kernel E A (C E) c hA' hzero htorus hbulk hbound

/-- Absolute ultraviolet orders at the selected first step, uniformly
beyond a support-dependent size cutoff (Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] def HmsosSampledFiniteUVOrdersAt
    {D : RGAdmissible (ℝ × ℝ)} {β : ℝ} {ξ : ℝ × ℝ}
    {U : Set NormalizedLiquidWeight} {d e m : ℝ}
    (F : HmsosSampledNormalizationFirstStep U d e m) (v : U)
    (M : LastModeSampledNormalizationMember (F.exactZero v))
    (c : ℝ) (r : Finset CoefficientRgEdge → ℝ)
    (size : Finset CoefficientRgEdge → ℕ) : Prop :=
  ∀ (E : Finset CoefficientRgEdge) (T : RGTorusShape) (hT : T ∈ D.tori),
    size E ≤ T.scale →
    ∀ y, IsUnitTwist y → ∀ (S : LastModeMovingCoordinates T y),
    (⟨S.family, S.member⟩ : Σ f : DressedDispersionSourceFastFamily,
      DressedSourceParameter f.s₀.val f.bStar) = ⟨(F.exactZero v).toFast, M.param⟩ →
    ∀ {n : ℕ} (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
      (A : CoefficientRgFiniteSource E), ‖A‖ ≤ r E →
    let marks := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let V := lastModeSampledSourceSpatialInput D β ξ hT (F.cut v) y c out marks
      (torusFirstStepProjectSources T E A)
    let cov := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let log := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (externalCovarianceFunctional cov) V)
    ∀ I, Summable (fun j => ‖(monomialBasis n).coord I (log j)‖)

/-- A compact scalar certificate extended by its absolute UV orders
pays the same radius and size cutoff for both estimates. -/
theorem HmsosSampledFiniteExceptionalUVAt.orders
    {D : RGAdmissible (ℝ × ℝ)} {β : ℝ} {ξ : ℝ × ℝ}
    {U : Set NormalizedLiquidWeight} {d e m : ℝ}
    {F : HmsosSampledNormalizationFirstStep U d e m} {v : U}
    {M : LastModeSampledNormalizationMember (F.exactZero v)}
    {c : ℝ} {r : Finset CoefficientRgEdge → {x : ℝ // 0 < x}}
    {data : HmsosSampledFiniteExceptionalUVData}
    (h : HmsosSampledFiniteExceptionalUVAt (D := D) (β := β) (ξ := ξ) F v M c r data) :
    HmsosSampledFiniteUVOrdersAt (D := D) (β := β) (ξ := ξ) F v M c
      (fun E => (r E).val) (data.size β) := by
  intro E T hT hN y hy S hSame n out A hA
  exact (h E T hT hN y hy S hSame out A hA).1

set_option backward.isDefEq.respectTransparency false in
/-- The support-indexed convergence cap pays the absolute UV orders
at the existing first step and member. The cap is fixed before
temperature, slope, weight, torus and twist (Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledFiniteUVOrders_of_sourceLogCap
    (D : RGAdmissible (ℝ × ℝ)) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput)
    {W : Set NormalizedLiquidWeight} (hW : IsCompact W) {cap e m : ℝ}
    (F : HmsosSampledNormalizationFirstStep W cap e m)
    (p c : ℝ) (hp : 0 < p) (hc : 0 < c)
    (hPressure : ∀ v ∈ W, p ≤ freeDimerPressure v.toLiquidHoneycombWeights) :
    ∃ rLog > 0, ∀ r : Finset CoefficientRgEdge → ℝ,
      (∀ E, r E ≤ rLog / ((E.card : ℝ) + 1)) →
      ∀ᶠ β : ℝ in atTop, ∀ _hβ : β ∈ D.betaRange,
      ∃ N : ℕ, ∀ ξ ∈ D.parameterRange, ∀ (v : W)
        (M : LastModeSampledNormalizationMember (F.exactZero v)),
        HmsosSampledFiniteUVOrdersAt (D := D) (β := β) (ξ := ξ) F v M c r (fun _ => N) := by
  obtain ⟨rLog, hrLog, hLog⟩ :=
    hmsosSampledSourcedUVConvergence_of_compactFirstStep D hexistence hparity hW F p c hp hc hPressure
  refine ⟨rLog, hrLog, fun r hr => ?_⟩
  filter_upwards [hLog] with β hLog
  intro hβ
  obtain ⟨N, hLog⟩ := hLog hβ
  refine ⟨N, fun ξ hξ v M E T hT hN y hy S hSame n out A hA => ?_⟩
  have hFamily : S.family = (F.exactZero v).toFast := congrArg Sigma.fst hSame
  have hMu : (sourceFastSetup S.family S.member).mu = kasteleynSymbol (F.cut v).cutoff.weights := by
    rw [(F.cut_eq v).1]
    have hChart : S.family.source.chart = kasteleynFamilyChart v.val.toLiquidHoneycombWeights :=
      (congrArg (fun f : DressedDispersionSourceFastFamily => f.source.chart) hFamily).trans (F.chart_eq v)
    funext q
    change S.family.source.chart.D.μ (physicalPlaneToComplex q) = _
    simpa only [hChart, kasteleynFamilyChart] using
      kasteleynBareDispersion_plane v.val.toLiquidHoneycombWeights q
  exact hLog ξ hξ v T hT hN y hy S hFamily hMu out E A (hA.trans (hr E))

end TiltedIsing.Impl.Transfer
