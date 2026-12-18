-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceFastCovariance
public import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedFixedSpatial

import Mathlib.Tactic

/-!
# Source-derived fast fixed-spatial continuity

This module derives the fast multiplier regularity and compact momentum envelope needed by the
fixed-spatial DCT step in `lem:dressed-dispersion-family` (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open Filter
open scoped Topology

/-- Physical setup generated from the bare source family at a point of the common parameter ball. -/
noncomputable def sourceFastSetup
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) : PhysicalDispersionSetup :=
  dressedDispersionSourceFamilySetup F.toSmall.toSourceFamily
    (F.toSmall.sourceParameter y)

private noncomputable def sourceFastBareSymbol
    (F : DressedDispersionSourceFastFamily) (k : ℝ × ℝ) : ℂ :=
  F.source.chart.D.μ (physicalPlaneToComplex k)

private theorem sourceFastSetup_mu_eq
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (k : ℝ × ℝ) :
    (sourceFastSetup F y).mu k = sourceFastBareSymbol F k := by
  rfl

private theorem sourceFastBareSymbol_continuous
    (F : DressedDispersionSourceFastFamily) :
    Continuous (sourceFastBareSymbol F) := by
  change Continuous fun k : ℝ × ℝ =>
    F.source.chart.D.μ (physicalPlaneToComplex k)
  exact F.source.chart.D.smooth.continuous.comp (by
    unfold physicalPlaneToComplex
    fun_prop)

private theorem sourceFastCutoff_jointContinuous
    (F : DressedDispersionSourceFastFamily) :
    Continuous fun z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar × (ℝ × ℝ) =>
      physicalDispersionCutoff (sourceFastSetup F z.1) z.2 := by
  simpa [sourceFastSetup] using F.toSmall.physicalCutoff_jointContinuous

private theorem sourceFastFixedChartRadius_pos
    (F : DressedDispersionSourceFastFamily) :
    0 < (dressedSourceChartControl F.source).fixedChartRadius := by
  let S := F.toSmall
  let C := dressedSourceChartControl F.source
  let y : DressedSourceParameter S.s₀.1 S.bStar := ⟨(0, (0, 0)), by
    have hnonneg : 0 ≤ S.bStar * S.s₀.1 :=
      mul_nonneg S.bStar_pos.le S.s₀.property.le
    simpa [physicalChartParameterNorm] using hnonneg⟩
  have hbound : momentumNorm (0, 0) ≤ min 1
      (S.s₀.1 / (4 * C.matrixBound)) := by
    have hnonneg : 0 ≤ S.s₀.1 / (4 * C.matrixBound) :=
      div_nonneg S.s₀.property.le
        (le_of_lt (mul_pos (by norm_num) C.matrixBound_pos))
    rw [show momentumNorm (0, 0) = 0 by simp [momentumNorm]]
    exact le_min (by norm_num) hnonneg
  have hmatrixZero : dressedChartMatrixApply
      (dressedDispersionFamilyCoordinateMatrix F.source.chart S.s₀ y.1) (0, 0) = (0, 0) := by
    ext <;> simp [dressedChartMatrixApply, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
  have hcut : dressedDispersionFamilyAdaptedCutoff F.source.chart S.s₀ y.1 (0, 0) = 1 := by
    have hnorm : momentumNorm (0, 0) ≤ 1 := by simp [momentumNorm]
    simpa [dressedDispersionFamilyAdaptedCutoff, hmatrixZero] using
      F.source.chart.chi_one (0, 0) hnorm
  have hsmall := dressedDispersionSourceSmallScale_spec F.source
  have hε := dressedSourceContinuityEpsilon_spec F.source
  have hsChart : S.s₀.1 ≤ C.scaleBound := by
    calc
      S.s₀.1 ≤ dressedDispersionSourceSmallScale F.source := S.s₀_small
      _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
      _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
      _ = C.scaleBound := rfl
  have hbChart : S.bStar ≤ C.scaleBound := by
    calc
      S.bStar ≤ dressedDispersionSourceSmallScale F.source := S.bStar_small
      _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
      _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
      _ = C.scaleBound := rfl
  have hsupport := C.plusSupportInFixedChart S.s₀.1 S.s₀.property hsChart
    S.bStar S.bStar_pos hbChart y.1 y.2 (0, 0) (by rw [hcut]; norm_num)
  obtain ⟨m, n, hm⟩ := hsupport
  exact lt_of_le_of_lt (momentumNorm_nonneg _) hm

/-- The extended moving fast multiplier is jointly continuous in the source parameter and
momentum. At a bare zero the common cutoff plateau makes the source extension locally zero;
away from the zeros it is the continuous source quotient (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceFastFamily.movingFastCovariance_jointContinuous
    (F : DressedDispersionSourceFastFamily) :
    Continuous fun z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar × (ℝ × ℝ) =>
      movingFastCovarianceSymbol (sourceFastSetup F z.1) z.2 := by
  let μ := sourceFastBareSymbol F
  let χ : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar × (ℝ × ℝ) → ℝ :=
    fun z => physicalDispersionCutoff (sourceFastSetup F z.1) z.2
  let f : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar × (ℝ × ℝ) → ℂ :=
    fun z => movingFastCovarianceSymbol (sourceFastSetup F z.1) z.2
  have hμ : Continuous μ := sourceFastBareSymbol_continuous F
  have hχ : Continuous χ := sourceFastCutoff_jointContinuous F
  change Continuous f
  apply continuous_iff_continuousAt.mpr
  intro z₀
  by_cases hzero : μ z₀.2 = 0
  · obtain hplus | hminus := (F.source.bareMomentumZeros z₀.2).mp hzero
    · obtain ⟨m, n, hposition⟩ := hplus
      let η := min
        (F.s₀.1 / (16 * (dressedSourceChartControl F.source).matrixBound))
        ((dressedSourceChartControl F.source).fixedChartRadius / 2)
      have hη : 0 < η := by
        dsimp [η]
        exact lt_min (div_pos F.s₀.property
          (mul_pos (by norm_num) (dressedSourceChartControl F.source).matrixBound_pos))
          (div_pos (sourceFastFixedChartRadius_pos F) (by norm_num))
      have hnear : ∀ᶠ z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar × (ℝ × ℝ)
          in 𝓝 z₀, momentumNorm (z.2 - z₀.2) < η := by
        have hcont : Continuous fun z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar × (ℝ × ℝ) =>
            momentumNorm (z.2 - z₀.2) := by
          unfold momentumNorm
          fun_prop
        have hIio : Set.Iio η ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hη
        have hcontAt : ContinuousAt
            (fun z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar × (ℝ × ℝ) =>
              momentumNorm (z.2 - z₀.2)) z₀ := hcont.continuousAt
        have hIio' : Set.Iio η ∈
            𝓝 (momentumNorm (z₀.2 - z₀.2)) := by simpa [momentumNorm] using hIio
        have hevent := hcontAt.eventually hIio'
        simpa using hevent
      have hzeroNear : f =ᶠ[𝓝 z₀] fun _ => (0 : ℂ) := by
        filter_upwards [hnear] with z hz
        let v := z.2 - z₀.2
        have hrec : z.2 = Complex.equivRealProd (F.source.chart.p 0) + v +
            (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := by
          dsimp [v]
          rw [hposition]
          ext <;> simp <;> ring
        have hcut : χ z = 1 := by
          change physicalDispersionCutoff (sourceFastSetup F z.1) z.2 = 1
          rw [hrec, physicalDispersionCutoff_periodic]
          have hv : momentumNorm v < min
              (F.s₀.1 / (16 * (dressedSourceChartControl F.source).matrixBound))
              ((dressedSourceChartControl F.source).fixedChartRadius / 2) := by
            simpa only [η, v] using hz
          exact F.physicalCutoff_eq_one_near_barePlus z.1 v hv
        by_cases hμz : (sourceFastSetup F z.1).mu z.2 = 0
        · simp [f, movingFastCovarianceSymbol, hμz]
        · have hsource := movingFastCovariance_sourceFormula
            (sourceFastSetup F z.1) z.2 hμz
          simp [f, hsource, χ, hcut]
      exact continuousAt_const.congr_of_eventuallyEq hzeroNear
    · obtain ⟨m, n, hposition⟩ := hminus
      let η := min
        (F.s₀.1 / (16 * (dressedSourceChartControl F.source).matrixBound))
        ((dressedSourceChartControl F.source).fixedChartRadius / 2)
      have hη : 0 < η := by
        dsimp [η]
        exact lt_min (div_pos F.s₀.property
          (mul_pos (by norm_num) (dressedSourceChartControl F.source).matrixBound_pos))
          (div_pos (sourceFastFixedChartRadius_pos F) (by norm_num))
      have hnear : ∀ᶠ z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar × (ℝ × ℝ)
          in 𝓝 z₀, momentumNorm (z.2 - z₀.2) < η := by
        have hcont : Continuous fun z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar × (ℝ × ℝ) =>
            momentumNorm (z.2 - z₀.2) := by
          unfold momentumNorm
          fun_prop
        have hIio : Set.Iio η ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hη
        have hcontAt : ContinuousAt
            (fun z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar × (ℝ × ℝ) =>
              momentumNorm (z.2 - z₀.2)) z₀ := hcont.continuousAt
        have hIio' : Set.Iio η ∈
            𝓝 (momentumNorm (z₀.2 - z₀.2)) := by simpa [momentumNorm] using hIio
        have hevent := hcontAt.eventually hIio'
        simpa using hevent
      have hzeroNear : f =ᶠ[𝓝 z₀] fun _ => (0 : ℂ) := by
        filter_upwards [hnear] with z hz
        let v := z.2 - z₀.2
        have hrec : z.2 = Complex.equivRealProd (F.source.chart.p 1) + v +
            (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := by
          dsimp [v]
          rw [hposition]
          ext <;> simp <;> ring
        have hcut : χ z = 1 := by
          change physicalDispersionCutoff (sourceFastSetup F z.1) z.2 = 1
          rw [hrec, physicalDispersionCutoff_periodic]
          have hv : momentumNorm v < min
              (F.s₀.1 / (16 * (dressedSourceChartControl F.source).matrixBound))
              ((dressedSourceChartControl F.source).fixedChartRadius / 2) := by
            simpa only [η, v] using hz
          exact F.physicalCutoff_eq_one_near_bareMinus z.1 v hv
        by_cases hμz : (sourceFastSetup F z.1).mu z.2 = 0
        · simp [f, movingFastCovarianceSymbol, hμz]
        · have hsource := movingFastCovariance_sourceFormula
            (sourceFastSetup F z.1) z.2 hμz
          simp [f, hsource, χ, hcut]
      exact continuousAt_const.congr_of_eventuallyEq hzeroNear
  · have hμz : μ z₀.2 ≠ 0 := hzero
    let g : DressedDispersionSourceFastFamily := F
    have hμcomp : Continuous fun z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar × (ℝ × ℝ) =>
        μ z.2 := hμ.comp continuous_snd
    have hnonzero : {z | μ z.2 ≠ 0} ∈ 𝓝 z₀ := by
      exact (isOpen_ne.preimage hμcomp).mem_nhds hμz
    have hnum : ContinuousAt (fun z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar × (ℝ × ℝ) =>
        (1 - (χ z : ℂ))) z₀ := by
      have hχAt : ContinuousAt
          (fun z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar × (ℝ × ℝ) =>
            (χ z : ℂ)) z₀ :=
        (Complex.ofRealCLM.continuous.comp hχ).continuousAt
      exact (continuousAt_const.sub
        hχAt)
    have hden : ContinuousAt (fun z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar × (ℝ × ℝ) =>
        μ z.2) z₀ := hμcomp.continuousAt
    have hquot : ContinuousAt (fun z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar × (ℝ × ℝ) =>
        (1 - (χ z : ℂ)) / μ z.2) z₀ := hnum.div hden hμz
    have heq : f =ᶠ[𝓝 z₀] fun z => (1 - (χ z : ℂ)) / μ z.2 := by
      filter_upwards [hnonzero] with z hz
      have hdenz : (sourceFastSetup F z.1).mu z.2 ≠ 0 := by
        change μ z.2 ≠ 0 at hz
        rw [sourceFastSetup_mu_eq]
        exact hz
      have hsource := movingFastCovariance_sourceFormula
        (sourceFastSetup F z.1) z.2 hdenz
      simpa [f, χ, μ, sourceFastSetup_mu_eq, sourceFastBareSymbol] using hsource
    exact hquot.congr_of_eventuallyEq heq

private theorem physicalChartParameterNorm_firstCoord_bound (y : PhysicalChartParameter) :
    ‖y.1‖ ≤ physicalChartParameterNorm y := by
  unfold physicalChartParameterNorm
  have hs : ‖y.1‖ ^ 2 ≤ ‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2 := by
    nlinarith [sq_nonneg ‖y.2.1‖, sq_nonneg ‖y.2.2‖]
  calc
    ‖y.1‖ = Real.sqrt (‖y.1‖ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ ≤ Real.sqrt (‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2) := Real.sqrt_le_sqrt hs

private theorem physicalChartParameterNorm_secondFirstCoord_bound
    (y : PhysicalChartParameter) : ‖y.2.1‖ ≤ physicalChartParameterNorm y := by
  unfold physicalChartParameterNorm
  have hs : ‖y.2.1‖ ^ 2 ≤ ‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2 := by
    nlinarith [sq_nonneg ‖y.1‖, sq_nonneg ‖y.2.2‖]
  calc
    ‖y.2.1‖ = Real.sqrt (‖y.2.1‖ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ ≤ Real.sqrt (‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2) := Real.sqrt_le_sqrt hs

private theorem physicalChartParameterNorm_secondSecondCoord_bound
    (y : PhysicalChartParameter) : ‖y.2.2‖ ≤ physicalChartParameterNorm y := by
  unfold physicalChartParameterNorm
  have hs : ‖y.2.2‖ ^ 2 ≤ ‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2 := by
    nlinarith [sq_nonneg ‖y.1‖, sq_nonneg ‖y.2.1‖]
  calc
    ‖y.2.2‖ = Real.sqrt (‖y.2.2‖ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ ≤ Real.sqrt (‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2) := Real.sqrt_le_sqrt hs

private theorem DressedDispersionSourceFastFamily.parameterSpace_compact
    (F : DressedDispersionSourceFastFamily) :
    IsCompact (Set.univ : Set (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)) := by
  let R := F.toSmall.bStar * F.toSmall.s₀.1
  let S : Set PhysicalChartParameter := {y | physicalChartParameterNorm y ≤ R}
  let K : Set PhysicalChartParameter :=
    Metric.closedBall (0 : ℂ) R ×ˢ
      (Metric.closedBall (0 : ℂ) R ×ˢ Metric.closedBall (0 : ℂ) R)
  have hnormCont : Continuous physicalChartParameterNorm := by
    unfold physicalChartParameterNorm
    fun_prop
  have hclosed : IsClosed S := by
    dsimp [S]
    exact isClosed_le hnormCont continuous_const
  have hK : IsCompact K := by
    exact (isCompact_closedBall (0 : ℂ) R).prod
      ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : ℂ) R))
  have hsubset : S ⊆ K := by
    intro y hy
    have h1 : ‖y.1‖ ≤ R :=
      (physicalChartParameterNorm_firstCoord_bound y).trans hy
    have h2 : ‖y.2.1‖ ≤ R :=
      (physicalChartParameterNorm_secondFirstCoord_bound y).trans hy
    have h3 : ‖y.2.2‖ ≤ R :=
      (physicalChartParameterNorm_secondSecondCoord_bound y).trans hy
    change y.1 ∈ Metric.closedBall (0 : ℂ) R ∧
      (y.2.1 ∈ Metric.closedBall (0 : ℂ) R ∧ y.2.2 ∈ Metric.closedBall (0 : ℂ) R)
    exact ⟨by simpa [Metric.mem_closedBall] using h1,
      ⟨by simpa [Metric.mem_closedBall] using h2,
       by simpa [Metric.mem_closedBall] using h3⟩⟩
  have hS : IsCompact S := hK.of_isClosed_subset hclosed hsubset
  letI : CompactSpace (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) := by
    change CompactSpace {y : PhysicalChartParameter // y ∈ S}
    exact isCompact_iff_compactSpace.mp hS
  exact isCompact_univ

/-- The source fast multiplier has one finite bound on the full parameter ball and the momentum
fundamental square. This compactness bound is uniform in the moving parameter. -/
theorem DressedDispersionSourceFastFamily.movingFastCovariance_uniformBound
    (F : DressedDispersionSourceFastFamily) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar,
      ∀ k ∈ physicalMomentumFundamentalSquare,
        ‖movingFastCovarianceSymbol (sourceFastSetup F y) k‖ ≤ C := by
  let Y := DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar
  let K : Set (Y × (ℝ × ℝ)) := Set.univ ×ˢ physicalMomentumFundamentalSquare
  have hQ : IsCompact physicalMomentumFundamentalSquare := by
    exact isCompact_Icc.prod isCompact_Icc
  have hK : IsCompact K := F.parameterSpace_compact.prod hQ
  let G : Y × (ℝ × ℝ) → ℝ := fun z =>
    ‖movingFastCovarianceSymbol (sourceFastSetup F z.1) z.2‖
  have hG : Continuous G := by
    exact continuous_norm.comp F.movingFastCovariance_jointContinuous
  have hbounded : BddAbove (G '' K) := hK.bddAbove_image hG.continuousOn
  obtain ⟨M, hM⟩ := hbounded
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro y k hk
  have hmem : (y, k) ∈ K := ⟨Set.mem_univ _, hk⟩
  have himage : G (y, k) ∈ G '' K := ⟨(y, k), hmem, rfl⟩
  exact (hM himage).trans (le_max_left _ _)

/-- The Fourier integrand for a fixed-spatial coefficient of the source fast covariance. -/
noncomputable def dressedSourceFastCoefficientIntegrand
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (x : ℤ × ℤ) (k : ℝ × ℝ) : ℂ :=
  physicalMomentumFundamentalSquare.indicator
    (fun q => physicalMomentumCharacter x q *
      movingFastCovarianceSymbol (sourceFastSetup F y) q) k

/-- The normalized fixed-spatial Fourier coefficient of the moving fast covariance. -/
noncomputable def dressedSourceFastSpatialMatrixElement
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (x : ℤ × ℤ) : ℂ :=
  (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
    ∫ k : ℝ × ℝ, dressedSourceFastCoefficientIntegrand F y x k

private theorem physicalMomentumFundamentalSquare_measurable_source :
    MeasurableSet physicalMomentumFundamentalSquare :=
  measurableSet_Icc.prod measurableSet_Icc

private theorem physicalMomentumFundamentalSquare_finiteMeasure_source :
    volume physicalMomentumFundamentalSquare < ⊤ :=
  (isCompact_Icc.prod isCompact_Icc).measure_lt_top

private theorem sourceFastPhysicalMomentumCharacter_continuous (x : ℤ × ℤ) :
    Continuous (physicalMomentumCharacter x) := by
  unfold physicalMomentumCharacter
  fun_prop

private theorem sourceFastPhysicalMomentumCharacter_norm
    (x : ℤ × ℤ) (k : ℝ × ℝ) : ‖physicalMomentumCharacter x k‖ = 1 := by
  unfold physicalMomentumCharacter
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

private theorem sourceFastParameterSection_continuous
    (F : DressedDispersionSourceFastFamily)
    (k : ℝ × ℝ) :
    Continuous fun y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar =>
      movingFastCovarianceSymbol (sourceFastSetup F y) k := by
  have heval : Continuous fun y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar =>
      (y, k) := continuous_id.prodMk continuous_const
  exact F.movingFastCovariance_jointContinuous.comp heval

private theorem sourceFastMomentumSection_continuous
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) :
    Continuous fun k : ℝ × ℝ =>
      movingFastCovarianceSymbol (sourceFastSetup F y) k := by
  have heval : Continuous fun k : ℝ × ℝ => (y, k) :=
    continuous_const.prodMk continuous_id
  exact F.movingFastCovariance_jointContinuous.comp heval

private theorem dressedSourceFastCoefficientIntegrand_measurable
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (x : ℤ × ℤ) :
    Measurable (dressedSourceFastCoefficientIntegrand F y x) := by
  have hprod : Measurable fun k : ℝ × ℝ =>
      physicalMomentumCharacter x k *
        movingFastCovarianceSymbol (sourceFastSetup F y) k :=
    (sourceFastPhysicalMomentumCharacter_continuous x).measurable.mul
      (sourceFastMomentumSection_continuous F y).measurable
  unfold dressedSourceFastCoefficientIntegrand
  exact hprod.indicator physicalMomentumFundamentalSquare_measurable_source

private theorem dressedSourceFastCoefficient_bound_integrable
    (F : DressedDispersionSourceFastFamily) (C : ℝ) :
    Integrable (physicalMomentumFundamentalSquare.indicator
      fun _ : ℝ × ℝ => C) := by
  have hOn : IntegrableOn (fun _ : ℝ × ℝ => C)
      physicalMomentumFundamentalSquare volume :=
    integrableOn_const physicalMomentumFundamentalSquare_finiteMeasure_source.ne
  exact hOn.integrable_indicator physicalMomentumFundamentalSquare_measurable_source

/-- DCT continuity of every fixed-spatial fast covariance coefficient on the full source
parameter ball. The common majorant is obtained from joint continuity on the compact parameter
ball times the momentum fundamental square (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceFastFamily.fastFixedSpatialContinuity
    (F : DressedDispersionSourceFastFamily) (x : ℤ × ℤ) :
    Continuous fun y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar =>
      dressedSourceFastSpatialMatrixElement F y x := by
  obtain ⟨C, _hC, hbound⟩ := F.movingFastCovariance_uniformBound
  apply continuous_iff_continuousAt.mpr
  intro y₀
  have hDCT : Filter.Tendsto
      (fun y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar =>
        ∫ k : ℝ × ℝ, dressedSourceFastCoefficientIntegrand F y x k)
      (𝓝 y₀)
      (𝓝 (∫ k : ℝ × ℝ, dressedSourceFastCoefficientIntegrand F y₀ x k)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (bound := physicalMomentumFundamentalSquare.indicator fun _ => C)
    · filter_upwards with y
      exact (dressedSourceFastCoefficientIntegrand_measurable F y x).aestronglyMeasurable
    · filter_upwards with y
      filter_upwards with k
      by_cases hk : k ∈ physicalMomentumFundamentalSquare
      · calc
          ‖dressedSourceFastCoefficientIntegrand F y x k‖ =
              ‖physicalMomentumCharacter x k *
                movingFastCovarianceSymbol (sourceFastSetup F y) k‖ := by
                  simp [dressedSourceFastCoefficientIntegrand, hk]
          _ = ‖movingFastCovarianceSymbol (sourceFastSetup F y) k‖ := by
                rw [norm_mul, sourceFastPhysicalMomentumCharacter_norm, one_mul]
          _ ≤ C := hbound y k hk
          _ ≤ physicalMomentumFundamentalSquare.indicator (fun _ => C) k := by simp [hk]
      · simp [dressedSourceFastCoefficientIntegrand, hk]
    · exact dressedSourceFastCoefficient_bound_integrable F C
    · filter_upwards with k
      have hcont : Continuous fun y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar =>
          dressedSourceFastCoefficientIntegrand F y x k := by
        by_cases hk : k ∈ physicalMomentumFundamentalSquare
        · simp [dressedSourceFastCoefficientIntegrand, hk]
          exact (continuous_const.mul (sourceFastParameterSection_continuous F k))
        · simp [dressedSourceFastCoefficientIntegrand, hk]
          exact continuous_const
      exact hcont.continuousAt.tendsto
  have hscale : Continuous fun z : ℂ => (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) * z :=
    continuous_const.mul continuous_id
  change Filter.Tendsto
    (fun y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar =>
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
        ∫ k : ℝ × ℝ, dressedSourceFastCoefficientIntegrand F y x k)
    (𝓝 y₀)
    (𝓝 ((((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
      ∫ k : ℝ × ℝ, dressedSourceFastCoefficientIntegrand F y₀ x k))
  exact (hscale.tendsto _).comp hDCT

/-- Source-only fixed-spatial continuity for the moving fast covariance and every fixed infrared
shell. The source family contains only bare dispersion/cutoff data and the small chart scales;
the multiplier envelope and all continuity conclusions are derived here
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem dressedDispersionFamily_fixedSpatialContinuity
    (F : DressedDispersionSourceFastFamily) (x : ℤ × ℤ) :
    Continuous (fun y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar =>
      dressedSourceFastSpatialMatrixElement F y x) ∧
      ∀ j flavor, Continuous (fun y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar =>
        dressedSourceAdaptedShellSpatialCoefficient F.toSmall y j flavor x) := by
  refine ⟨F.fastFixedSpatialContinuity x, ?_⟩
  intro j flavor
  exact F.toSmall.dressedSourceAdaptedShellSpatialCoefficient_continuous j flavor x

end TiltedIsing.Impl.RG

/-!
## `lem:dressed-dispersion-family#fixed-spatial-continuity`

Verbatim Lean statement:

```lean
theorem dressedDispersionFamily_fixedSpatialContinuity
    (F : DressedDispersionSourceFastFamily) (x : ℤ × ℤ) :
    Continuous (fun y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar =>
      dressedSourceFastSpatialMatrixElement F y x) ∧
      ∀ j flavor, Continuous (fun y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar =>
        dressedSourceAdaptedShellSpatialCoefficient F.toSmall y j flavor x)
```

* Bare dispersion, Gevrey bounds, paired zeros, and zero separation:
  `F.source`, the transcribed bare source hypotheses at §5.4.1 [`sec:infrared-scales`].
* Off-zero lower bound: the genuine neighborhood-wise lower bound on the bare momentum symbol,
  `F.source.bareMomentumOffZeroLowerBound`, as stated in the proof of Lemma 5.26 [`lem:dressed-dispersion-family`].
* Radial cutoff regularity and symmetry: the cutoff fields of `F.source` at §5.4.1 [`sec:infrared-scales`].
* Sufficiently small fixed scales and the full moving parameter ball:
  `F.s₀`, `F.bStar`, and `y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar`, matching
  Lemma 5.26 [`lem:dressed-dispersion-family`].
* Every fixed spatial coefficient: `x : ℤ × ℤ`.
* Fast covariance coefficient and its continuity conclusion: the first conjunct.
* Every fixed infrared scale and flavor: `∀ j flavor`; the fixed-shell coefficient and its
  continuity conclusion are the second conjunct.
* Common fast envelope: derived as `movingFastCovariance_uniformBound` by compactness of the
  parameter ball times the fundamental momentum square, then used in the DCT proof.
* Common adapted shell envelope, multiplier continuity, and fixed-spatial coefficient continuity:
  derived from `χ(A_y q/s_j)` and `dressedSourceAdaptedShellSpatialCoefficient_continuous`, as at
  §5.4.1 [`sec:infrared-scales`]; Lemma 5.26 [`lem:dressed-dispersion-family`], and the proof of Lemma 5.26 [`lem:dressed-dispersion-family`].
* Source proof's conclusion that all these coefficients depend continuously on `y`:
  the two continuous functions in the conclusion, as in the proof of Lemma 5.26 [`lem:dressed-dispersion-family`].
-/

