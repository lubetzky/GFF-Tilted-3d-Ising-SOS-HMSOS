-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosFiniteScalarResidual
public import TiltedIsing.Impl.Transfer.HmsosScalarCellResidualField
public import TiltedIsing.Impl.Transfer.HmsosMixingSimpleFunctionCovariance
public import TiltedIsing.Impl.Transfer.PeriodicPositiveDensityLaw

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Stationary scalar residual field

The actual diagonal-cell residual is a bounded measurable scalar field. This module records its
translation covariance and the exact covariance identity for the finite scalar second-moment
expansion (the proof of Theorem 5.58 [`thm:dimer-height-gff`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open Filter Topology
open TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The centered scalar cell residual at `x` is the origin residual evaluated on the translated
matching. -/
theorem hmsosScalarActualCellResidualCentered_eq_shift
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) (x : HexCoord) :
    hmsosScalarActualCellResidualCentered L M x =
      hmsosScalarActualCellResidualCentered L (liftShift x M) (0, 0) := by
  simp only [hmsosScalarActualCellResidualCentered]
  rw [hmsosActualDiagonalCellResidual_eq_shift]

/-- Covariance of the centered scalar residual field at displacement `z`. -/
noncomputable def hmsosScalarActualCellResidualCovariance
    (L : StationaryErgodicLozengeLaw) (z : HexCoord) : ℝ :=
  ∫ M, hmsosScalarActualCellResidualCentered L M (0, 0) *
    hmsosScalarActualCellResidualCentered L M z ∂L.measure

private theorem hmsosScalarActualCellResidual_product_integrable
    (L : StationaryErgodicLozengeLaw) (x y : HexCoord) :
    Integrable (fun M : PlaneHoneycombMatching =>
      hmsosScalarActualCellResidualCentered L M x *
        hmsosScalarActualCellResidualCentered L M y) L.measure := by
  letI : IsProbabilityMeasure L.measure := L.probability
  have hmeas := (hmsosScalarActualCellResidualCentered_measurable L x).mul
    (hmsosScalarActualCellResidualCentered_measurable L y)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (64 ^ 2) ?_
  filter_upwards [] with M
  rw [Real.norm_eq_abs, abs_mul]
  have hx := hmsosScalarActualCellResidualCentered_abs_le L M x
  have hy := hmsosScalarActualCellResidualCentered_abs_le L M y
  nlinarith [mul_le_mul hx hy (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 64)]

/-- Stationarity identifies every two-cell scalar covariance with the displacement covariance.
This is the scalar covariance identity required by the finite double sum. -/
theorem hmsosScalarActualCellResidual_covariance_identity
    (L : StationaryErgodicLozengeLaw) (x y : HexCoord) :
    (∫ M, hmsosScalarActualCellResidualCentered L M x *
      hmsosScalarActualCellResidualCentered L M y ∂L.measure) =
      hmsosScalarActualCellResidualCovariance L (y - x) := by
  let g : PlaneHoneycombMatching → ℝ := fun M =>
    hmsosScalarActualCellResidualCentered L M (0, 0) *
      hmsosScalarActualCellResidualCentered L M (y - x)
  have hg := hmsosScalarActualCellResidual_product_integrable L (0, 0) (y - x)
  have hstationary := L.stationary_integral x g hg
  have hpoint (M : PlaneHoneycombMatching) :
      g (liftShift x M) =
        hmsosScalarActualCellResidualCentered L M x *
          hmsosScalarActualCellResidualCentered L M y := by
    dsimp [g]
    have hfirst := (hmsosScalarActualCellResidualCentered_eq_shift L M x).symm
    have hsecond := hmsosScalarActualCellResidualCentered_eq_shift
      L (liftShift x M) (y - x)
    rw [hfirst, hsecond, coordinateChangeLiftShift_add_pointwise]
    have hxy : (y - x) + x = y := by
      ext <;> simp
    rw [hxy, ← hmsosScalarActualCellResidualCentered_eq_shift L M y]
  calc
    _ = ∫ M, g (liftShift x M) ∂L.measure := by
      apply integral_congr_ae
      filter_upwards [] with M
      exact (hpoint M).symm
    _ = ∫ M, g M ∂L.measure := hstationary
    _ = hmsosScalarActualCellResidualCovariance L (y - x) := rfl

/-- The scalar residual covariance is bounded by the square of the deterministic cell bound. -/
theorem hmsosScalarActualCellResidualCovariance_abs_le
    (L : StationaryErgodicLozengeLaw) (z : HexCoord) :
    |hmsosScalarActualCellResidualCovariance L z| ≤ 64 ^ 2 := by
  letI : IsProbabilityMeasure L.measure := L.probability
  have hint := hmsosScalarActualCellResidual_product_integrable L (0, 0) z
  calc
    |∫ M, hmsosScalarActualCellResidualCentered L M (0, 0) *
        hmsosScalarActualCellResidualCentered L M z ∂L.measure| ≤
      ∫ M, |hmsosScalarActualCellResidualCentered L M (0, 0) *
        hmsosScalarActualCellResidualCentered L M z| ∂L.measure := abs_integral_le_integral_abs
    _ ≤ ∫ _ : PlaneHoneycombMatching, (64 ^ 2 : ℝ) ∂L.measure := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ (fun _ => abs_nonneg _)
      · exact integrable_const _
      · filter_upwards [] with M
        rw [abs_mul]
        have h₀ := hmsosScalarActualCellResidualCentered_abs_le L M (0, 0)
        have hz := hmsosScalarActualCellResidualCentered_abs_le L M z
        nlinarith [mul_le_mul h₀ hz (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 64)]
    _ = 64 ^ 2 := by simp

/-- Event mixing makes the actual bounded measurable scalar residual covariance decay. -/
theorem hmsosScalarActualCellResidualCovariance_tendsto_zero
    (L : StationaryErgodicLozengeLaw) (hMix : HmsosMixingLozengeLaw L) :
    Filter.Tendsto (hmsosScalarActualCellResidualCovariance L) cofinite (𝓝 0) := by
  let f : PlaneHoneycombMatching → ℝ := fun M =>
    hmsosScalarActualCellResidualCentered L M (0, 0)
  have hf : Measurable f := hmsosScalarActualCellResidualCentered_measurable L (0, 0)
  have hbound : ∀ M, |f M| ≤ (64 : ℝ) := by
    intro M
    exact hmsosScalarActualCellResidualCentered_abs_le L M (0, 0)
  have hfint : Integrable f L.measure := by
    letI : IsProbabilityMeasure L.measure := L.probability
    exact Integrable.of_bound hf.aestronglyMeasurable 64 (by
      filter_upwards [] with M
      simpa [Real.norm_eq_abs] using hbound M)
  have hcenter : (∫ M, f M ∂L.measure) = 0 := by
    letI : IsProbabilityMeasure L.measure := L.probability
    have hraw : Integrable
        (fun M => hmsosActualDiagonalCellResidual L M (0, 0)) L.measure := by
      exact Integrable.of_bound
        (hmsosActualDiagonalCellResidual_measurable L (0, 0)).aestronglyMeasurable 32
        (by
          filter_upwards [] with M
          simpa [Real.norm_eq_abs] using
            hmsosActualDiagonalCellResidual_abs_le L M (0, 0))
    have hsub := integral_sub hraw (integrable_const (hmsosScalarActualCellResidualMean L))
    change (∫ M, hmsosActualDiagonalCellResidual L M (0, 0) -
      hmsosScalarActualCellResidualMean L ∂L.measure) = 0
    rw [hsub]
    simp [hmsosScalarActualCellResidualMean]
  have hdecay := hmsos_boundedScalarCovariance_tendsto_zero L hMix f 64
    (by norm_num) hf hbound hcenter
  have hcov : hmsosScalarActualCellResidualCovariance L = fun z =>
      ∫ M, f M * f (Dimers.translatePlaneMatching (-z) M) ∂L.measure := by
    funext z
    unfold hmsosScalarActualCellResidualCovariance
    apply integral_congr_ae
    filter_upwards [] with M
    have hpoint := hmsosScalarActualCellResidualCentered_eq_shift L M z
    rw [hpoint]
    simp [f, liftShift]
  have hnegInjective : Function.Injective (fun z : HexCoord => -z) := by
    intro x y h
    exact neg_inj.mp h
  have hneg : Filter.Tendsto (fun z : HexCoord => -z) cofinite cofinite :=
    hnegInjective.tendsto_cofinite
  rw [hcov]
  exact hdecay.comp hneg

/-- Under the support counts, Chebyshev applied to the direct scalar second moment proves the
actual interpolation residual average vanishes in probability. -/
theorem hmsosScalarActualCellResidualAverage_tendstoInMeasure
    (L : StationaryErgodicLozengeLaw) (hMix : HmsosMixingLozengeLaw L)
    (S : ℕ → Finset HexCoord) (w : ℕ → HexCoord → ℝ)
    (W C : ℝ) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hweight : ∀ n x, x ∈ S n → |w n x| ≤ W)
    (hcard : ∀ n, ((S n).card : ℝ) ≤ C * (n + 1 : ℝ) ^ 2)
    (hnear : ∀ D : Finset HexCoord, ∃ CD : ℝ, 0 ≤ CD ∧
      ∀ n, (((S n).product (S n)).filter
        (fun p => p.2 - p.1 ∈ D)).card ≤ CD * (n + 1 : ℝ) ^ 2) :
    TendstoInMeasure L.measure
      (hmsosFiniteScalarResidualAverage S w
        (fun x M => hmsosScalarActualCellResidualCentered L M x))
      Filter.atTop (fun _ => 0) := by
  letI : IsProbabilityMeasure L.measure := L.probability
  have hη : ∀ x, Measurable (fun M =>
      hmsosScalarActualCellResidualCentered L M x) :=
    fun x => hmsosScalarActualCellResidualCentered_measurable L x
  have hbound : ∀ x M,
      |hmsosScalarActualCellResidualCentered L M x| ≤ (64 : ℝ) :=
    fun x M => hmsosScalarActualCellResidualCentered_abs_le L M x
  have hcov := fun x y => hmsosScalarActualCellResidual_covariance_identity L x y
  exact hmsosFiniteScalarResidualAverage_tendstoInMeasure_of_covarianceDecay
    L.measure S w (fun x M => hmsosScalarActualCellResidualCentered L M x)
    64 (by norm_num) hη hbound
    (hmsosScalarActualCellResidualCovariance L) hcov (64 ^ 2) W C
    (by norm_num) hW hC
    (hmsosScalarActualCellResidualCovariance_abs_le L)
    (hmsosScalarActualCellResidualCovariance_tendsto_zero L hMix)
    hweight hcard hnear

/-! ### Helper statement

`hmsosScalarActualCellResidual_covariance_identity` is the stationary scalar identity used in
`hmsosFiniteScalarResidualSum_secondMoment`; `hmsosScalarActualCellResidualCovariance_abs_le`
provides its uniform bound. Both are ordinary scalar-integral statements.
-/

end
end TiltedIsing.Impl.Transfer

end
