-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceFixedSpatialContinuity

/-!
# Bare-zero plateau for the moving fast covariance

The bare Fermi points lie in the interior of the moving cutoff plateau, as asserted in
Lemma 5.26 [`lem:dressed-dispersion-family`].  This is a helper for the full dressed-dispersion-family
node; it is not that node.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

private theorem sourceFastFixedChartRadius_pos_local
    (F : DressedDispersionSourceFastFamily) :
    0 < (dressedSourceChartControl F.source).fixedChartRadius := by
  let S := F.toSmall
  let C := dressedSourceChartControl F.source
  let y : DressedSourceParameter S.s₀.1 S.bStar := ⟨(0, (0, 0)), by
    have hnonneg : 0 ≤ S.bStar * S.s₀.1 :=
      mul_nonneg S.bStar_pos.le S.s₀.property.le
    simpa [physicalChartParameterNorm] using hnonneg⟩
  have hcut : dressedDispersionFamilyAdaptedCutoff F.source.chart S.s₀ y.1 (0, 0) = 1 := by
    have hmatrixZero : dressedChartMatrixApply
        (dressedDispersionFamilyCoordinateMatrix F.source.chart S.s₀ y.1) (0, 0) =
          (0, 0) := by
      ext <;> simp [dressedChartMatrixApply, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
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

/-- Common open neighborhoods of the bare Fermi points lie in `{k | X_y(k)=1}`. The
neighborhood radius is the smaller of the adapted unit-plateau radius and the fixed chart margin
(Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceFastFamily.bareZeros_in_cutoffPlateau_neighborhood
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : ℝ × ℝ, momentumNorm v < r →
      physicalDispersionCutoff (sourceFastSetup F y)
          (Complex.equivRealProd (F.source.chart.p 0) + v) = 1 ∧
        physicalDispersionCutoff (sourceFastSetup F y)
          (Complex.equivRealProd (F.source.chart.p 1) + v) = 1 := by
  let r := min
      (F.s₀.1 / (16 * (dressedSourceChartControl F.source).matrixBound))
      ((dressedSourceChartControl F.source).fixedChartRadius / 2)
  have hr : 0 < r := by
    dsimp [r]
    apply lt_min
    · exact div_pos F.s₀.property
        (mul_pos (by norm_num) (dressedSourceChartControl F.source).matrixBound_pos)
    · exact div_pos (sourceFastFixedChartRadius_pos_local F) (by norm_num)
  refine ⟨r, hr, ?_⟩
  intro v hv
  have hplus := F.physicalCutoff_eq_one_near_barePlus y v (by simpa [r] using hv)
  have hminus := F.physicalCutoff_eq_one_near_bareMinus y v (by simpa [r] using hv)
  constructor
  · simpa [sourceFastSetup, DressedDispersionSourceFastFamily.toSmall,
      DressedDispersionSourceFamilySmall.sourceParameter] using hplus
  · simpa [sourceFastSetup, DressedDispersionSourceFastFamily.toSmall,
      DressedDispersionSourceFamilySmall.sourceParameter] using hminus

/-- In particular, both bare Fermi points lie in `{k | X_y(k)=1}`
(Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceFastFamily.bareZeros_in_cutoffPlateau
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) :
    physicalDispersionCutoff (sourceFastSetup F y)
        (Complex.equivRealProd (F.source.chart.p 0)) = 1 ∧
      physicalDispersionCutoff (sourceFastSetup F y)
        (Complex.equivRealProd (F.source.chart.p 1)) = 1 := by
  obtain ⟨r, hr, hplateau⟩ := F.bareZeros_in_cutoffPlateau_neighborhood y
  have hzero : momentumNorm (0, 0) < r := by
    simpa [momentumNorm] using hr
  obtain ⟨hplus, hminus⟩ := hplateau (0, 0) hzero
  simpa using And.intro hplus hminus

/-- The extended fast multiplier vanishes on common open neighborhoods of both bare zeros:
there the moving cutoff is one, so either the source extension applies at a bare zero or the
quotient numerator vanishes (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceFastFamily.movingFastCovariance_zero_near_bareZeros
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : ℝ × ℝ, momentumNorm v < r →
      movingFastCovarianceSymbol (sourceFastSetup F y)
          (Complex.equivRealProd (F.source.chart.p 0) + v) = 0 ∧
        movingFastCovarianceSymbol (sourceFastSetup F y)
          (Complex.equivRealProd (F.source.chart.p 1) + v) = 0 := by
  obtain ⟨r, hr, hplateau⟩ := F.bareZeros_in_cutoffPlateau_neighborhood y
  refine ⟨r, hr, ?_⟩
  intro v hv
  obtain ⟨hplus, hminus⟩ := hplateau v hv
  let P := sourceFastSetup F y
  let kPlus := Complex.equivRealProd (F.source.chart.p 0) + v
  let kMinus := Complex.equivRealProd (F.source.chart.p 1) + v
  have hplusCut : physicalDispersionCutoff P kPlus = 1 := by
    simpa [P, kPlus] using hplus
  have hminusCut : physicalDispersionCutoff P kMinus = 1 := by
    simpa [P, kMinus] using hminus
  constructor
  · change movingFastCovarianceSymbol P kPlus = 0
    by_cases hμ : P.mu kPlus = 0 <;> simp [movingFastCovarianceSymbol, hμ, hplusCut]
  · change movingFastCovarianceSymbol P kMinus = 0
    by_cases hμ : P.mu kMinus = 0 <;> simp [movingFastCovarianceSymbol, hμ, hminusCut]

end TiltedIsing.Impl.RG

