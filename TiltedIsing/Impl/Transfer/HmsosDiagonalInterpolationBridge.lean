-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosInterpolationCellResidual

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Lattice values of the diagonal surface field

At a diagonal lattice vertex, the actual surface height plus its density plane is the centered
integer matching height. This is the pointwise identification needed to compare the continuum
surface pairing with the frozen cell pairing (Corollary 5.57 [`cor:height-covariance-limit`]; the proof of Theorem 5.58 [`thm:dimer-height-gff`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open scoped ENNReal NNReal

theorem coordinateChangeMeanDiagonalLift_lattice
    (L : StationaryErgodicLozengeLaw) (x : HexCoord) :
    ∫ M, (matchingHeight M x : ℝ) ∂L.measure =
      -(lozengeOrientationDensity L 0 * (x.1 : ℝ) +
        lozengeOrientationDensity L 1 * (x.2 : ℝ)) := by
  let hmean := positive_density_proper_lift_mean_slope L
  have hzero : meanDiagonalLift L (0, 0) = 0 := by
    unfold meanDiagonalLift
    have hpoint : (fun M : PlaneHoneycombMatching => diagonalLiftHeight M (0, 0)) =
        fun _ => (0 : ℝ) := by
      funext M
      have h := diagonalLiftHeight_integer M (0, 0)
      have h' : diagonalLiftHeight M (0, 0) = (matchingHeight M (0, 0) : ℝ) := by
        simpa [diagonalPointOfHexCoord] using h
      have h00 : matchingHeight M (0, 0) = 0 := by
        change matchingHeight M 0 = 0
        exact matchingHeight_zero M
      rw [h', h00]
      norm_num
    rw [hpoint]
    simp
  have hadd := hmean.2.2.2.1 (0, 0) x
  have hslope := hmean.2.2.2.2.2
  have hsum : meanDiagonalLift L (diagonalPointOfHexCoord x) =
      -(lozengeOrientationDensity L 0 * (x.1 : ℝ) +
        lozengeOrientationDensity L 1 * (x.2 : ℝ)) := by
    rw [hzero, hslope] at hadd
    norm_num [diagonalPointOfHexCoord] at hadd ⊢
    nlinarith [hadd]
  have hcast : (fun M : PlaneHoneycombMatching => (matchingHeight M x : ℝ)) =
      fun M => diagonalLiftHeight M (diagonalPointOfHexCoord x) := by
    funext M
    exact (diagonalLiftHeight_integer M x).symm
  rw [hcast]
  exact hsum

/-- The actual canonical surface field at every lattice point is the frozen centered height
observable. The proof uses the mean-slope identity, not a variance asymptotic.
-/
theorem coordinateChangeG_L2_lattice_centered
    (L : StationaryErgodicLozengeLaw) (x : HexCoord) :
    coordinateChangeG_L2 L (diagonalPointOfHexCoord x) =ᵐ[L.measure]
      fun M => (matchingHeight M x : ℝ) -
        ∫ N, (matchingHeight N x : ℝ) ∂L.measure := by
  have hcoe := coeFn_coordinateChangeG_L2 L (diagonalPointOfHexCoord x)
  have hmean := coordinateChangeMeanDiagonalLift_lattice L x
  filter_upwards [hcoe] with M hM
  rw [hM]
  change quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) = _
  unfold quantitativeCoordinateChangeG
  rw [diagonalLiftHeight_integer M x, hmean]
  simp only [diagonalPointOfHexCoord]
  ring_nf

/-- At a lattice corner the actual centered surface height equals the frozen centered
matching-height coefficient. -/
theorem quantitativeCoordinateChangeG_lattice_centered
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) (x : HexCoord) :
    quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) =
      (matchingHeight M x : ℝ) -
        ∫ N, (matchingHeight N x : ℝ) ∂L.measure := by
  have hmean := coordinateChangeMeanDiagonalLift_lattice L x
  have hheight := diagonalLiftHeight_integer M x
  unfold quantitativeCoordinateChangeG
  rw [show diagonalLiftHeight M (diagonalPointOfHexCoord x) =
      (matchingHeight M x : ℝ) by exact hheight]
  simp only [diagonalPointOfHexCoord]
  rw [hmean]
  ring

private theorem hmsosDiagonalCell_continuous_integrableOn
    (f : DiagonalPoint → ℝ) (hf : Continuous f) :
    IntegrableOn f hmsosDiagonalOriginCell (volume : Measure DiagonalPoint) := by
  have hbox : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hbig : IntegrableOn f (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      (volume : Measure DiagonalPoint) := hf.continuousOn.integrableOn_compact hbox
  apply hbig.mono_set
  intro u hu
  rcases Set.mem_prod.mp hu with ⟨hu₁, hu₂⟩
  exact Set.mem_prod.mpr ⟨Set.Ico_subset_Icc_self hu₁, Set.Ico_subset_Icc_self hu₂⟩

/-- On each actual diagonal surface cell, the continuum contribution minus the frozen
`testPairing` coefficient is the integral of the centered surface increment against the test.
The lattice-corner value is identified pointwise with the frozen centered matching height by
`quantitativeCoordinateChangeG_lattice_centered` (Corollary 5.57 [`cor:height-covariance-limit`]; the proof of Theorem 5.58 [`thm:dimer-height-gff`]). -/
theorem hmsosActualDiagonalCellPairing_difference_eq_residual
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) (x : HexCoord)
    (k : ℝ) (F : DiagonalPoint → ℝ) (hF : Continuous F) :
    (k⁻¹ ^ 2) * (∫ u in hmsosDiagonalOriginCell,
        quantitativeCoordinateChangeG L M
          (u + diagonalPointOfHexCoord x) *
          F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x))) -
      (k⁻¹ ^ 2) *
        (quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) *
          (∫ u in hmsosDiagonalOriginCell,
            F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x)))) =
    (k⁻¹ ^ 2) * (∫ u in hmsosDiagonalOriginCell,
        (quantitativeCoordinateChangeG L M
            (u + diagonalPointOfHexCoord x) -
          quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x)) *
          F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x))) := by
  let t := diagonalPointOfHexCoord x
  let g : DiagonalPoint → ℝ := fun u =>
    quantitativeCoordinateChangeG L M (u + t)
  let f : DiagonalPoint → ℝ := fun u => F (coordinateChangeRescale k (u + t))
  have hadd : Continuous (fun u : DiagonalPoint => u + t) := by fun_prop
  have hscale : Continuous (coordinateChangeRescale k) := by
    change Continuous (fun u : DiagonalPoint => (u.1 / k, u.2 / k))
    fun_prop
  have hg : Continuous g := by
    dsimp [g]
    have hh := diagonalLiftHeight_continuous_forVolume M
    have hcoord₁ : Continuous (fun u : DiagonalPoint => (u + t).1) :=
      continuous_fst.comp hadd
    have hcoord₂ : Continuous (fun u : DiagonalPoint => (u + t).2) :=
      continuous_snd.comp hadd
    unfold quantitativeCoordinateChangeG
    exact ((hh.comp hadd).add (continuous_const.mul hcoord₁)).add
      (continuous_const.mul hcoord₂)
  have hf' : Continuous f := by
    dsimp [f]
    exact hF.comp (hscale.comp hadd)
  have hgf : IntegrableOn (fun u => g u * f u) hmsosDiagonalOriginCell
      (volume : Measure DiagonalPoint) :=
    hmsosDiagonalCell_continuous_integrableOn _ (hg.mul hf')
  have hfint : IntegrableOn f hmsosDiagonalOriginCell
      (volume : Measure DiagonalPoint) :=
    hmsosDiagonalCell_continuous_integrableOn _ hf'
  have hresf : IntegrableOn (fun u => (g u - g 0) * f u)
      hmsosDiagonalOriginCell (volume : Measure DiagonalPoint) :=
    hmsosDiagonalCell_continuous_integrableOn _ ((hg.sub continuous_const).mul hf')
  have hcell :
      (∫ u in hmsosDiagonalOriginCell, g u * f u) -
        g 0 * ∫ u in hmsosDiagonalOriginCell, f u =
      ∫ u in hmsosDiagonalOriginCell, (g u - g 0) * f u := by
    rw [← integral_const_mul, ← integral_sub hgf (hfint.const_mul (g 0))]
    apply setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico)
    intro u hu
    ring
  have hcell' :
      (∫ u in hmsosDiagonalOriginCell,
        quantitativeCoordinateChangeG L M (u + diagonalPointOfHexCoord x) *
          F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x))) -
        quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) *
          (∫ u in hmsosDiagonalOriginCell,
            F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x))) =
      (∫ u in hmsosDiagonalOriginCell,
        (quantitativeCoordinateChangeG L M
            (u + diagonalPointOfHexCoord x) -
          quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x)) *
          F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x))) := by
    simpa [g, f, t] using hcell
  have hscaled := congrArg (fun z : ℝ => (k⁻¹ ^ 2) * z) hcell'
  simpa only [mul_sub] using hscaled

/-- The unweighted surface increment averaged over the cell at `x`. -/
noncomputable def hmsosActualDiagonalCellResidual
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) (x : HexCoord) : ℝ :=
  ∫ u in hmsosDiagonalOriginCell,
    quantitativeCoordinateChangeG L M (u + diagonalPointOfHexCoord x) -
      quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x)

/-- The mean of the raw cell residual, represented by the expectation of its `L²` cell field. -/
noncomputable def hmsosActualDiagonalCellResidualMean
    (L : StationaryErgodicLozengeLaw) (x : HexCoord) : ℝ := by
  letI : IsProbabilityMeasure L.measure := L.probability
  exact ergodicCorrectionFieldMean (hmsosDiagonalCellResidualL2 L x)

/-- The centered residual `η_x`: the actual surface increment average in the cell, minus its
stationary mean. -/
noncomputable def hmsosActualDiagonalCellResidualCentered
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) (x : HexCoord) : ℝ :=
  hmsosActualDiagonalCellResidual L M x - hmsosActualDiagonalCellResidualMean L x

/-- Stationarity makes the cell residual mean independent of its lattice base point. -/
theorem hmsosActualDiagonalCellResidualMean_eq_origin
    (L : StationaryErgodicLozengeLaw) [IsProbabilityMeasure L.measure]
    (x : HexCoord) :
    hmsosActualDiagonalCellResidualMean L x =
      hmsosActualDiagonalCellResidualMean L (0, 0) := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let S : Lp ℝ 2 L.measure →ₗᵢ[ℝ] Lp ℝ 2 L.measure :=
    Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (p := (2 : ℝ≥0∞)) (liftShift x)
      (coordinateChangeLiftShift_measurePreserving L x)
  have hone : S (Lp.const (p := (2 : ℝ≥0∞)) L.measure (1 : ℝ)) =
      Lp.const (p := (2 : ℝ≥0∞)) L.measure (1 : ℝ) := by
    change Lp.compMeasurePreserving (liftShift x)
        (coordinateChangeLiftShift_measurePreserving L x)
        (Lp.const (p := (2 : ℝ≥0∞)) L.measure (1 : ℝ)) =
      Lp.const (p := (2 : ℝ≥0∞)) L.measure (1 : ℝ)
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
      (Lp.const (p := (2 : ℝ≥0∞)) L.measure (1 : ℝ))
      (coordinateChangeLiftShift_measurePreserving L x),
      Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := L.measure) (c := (1 : ℝ))]
      with M hcomp hconst
    rw [hcomp, hconst]
    simp
  have hmean : ergodicCorrectionFieldMean
      (Lp.compMeasurePreserving (liftShift x)
        (coordinateChangeLiftShift_measurePreserving L x)
        (hmsosDiagonalCellResidualL2 L (0, 0))) =
      ergodicCorrectionFieldMean (hmsosDiagonalCellResidualL2 L (0, 0)) := by
    unfold ergodicCorrectionFieldMean
    have hinner := S.inner_map_map
      (Lp.const (p := (2 : ℝ≥0∞)) L.measure (1 : ℝ))
      (hmsosDiagonalCellResidualL2 L (0, 0))
    change inner ℝ (Lp.const (p := (2 : ℝ≥0∞)) L.measure (1 : ℝ))
        (S (hmsosDiagonalCellResidualL2 L (0, 0))) = _
    rw [← hone]
    exact hinner
  rw [hmsosActualDiagonalCellResidualMean, hmsosActualDiagonalCellResidualMean,
    hmsosDiagonalCellResidualL2_shift, hmean]

/-- The within-cell test variation for the actual surface at scale `k`. -/
noncomputable def hmsosActualDiagonalCellTestVariation
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) (x : HexCoord)
    (k : ℝ) (F : DiagonalPoint → ℝ) : ℝ :=
  ∫ u in hmsosDiagonalOriginCell,
    (quantitativeCoordinateChangeG L M (u + diagonalPointOfHexCoord x) -
        quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x)) *
      (F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x)) -
        F (coordinateChangeRescale k (diagonalPointOfHexCoord x)))

/-- The exact decomposition requested by affine interpolation: cell average times the corner
value, plus the within-cell test variation. -/
theorem hmsosActualDiagonalCellPairing_difference_eq_average_and_variation
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) (x : HexCoord)
    (k : ℝ) (F : DiagonalPoint → ℝ) (hF : Continuous F) :
    (k⁻¹ ^ 2) * (∫ u in hmsosDiagonalOriginCell,
        quantitativeCoordinateChangeG L M (u + diagonalPointOfHexCoord x) *
          F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x))) -
      (k⁻¹ ^ 2) *
        (quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) *
          (∫ u in hmsosDiagonalOriginCell,
            F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x)))) =
    (k⁻¹ ^ 2) *
      (hmsosActualDiagonalCellResidual L M x *
          F (coordinateChangeRescale k (diagonalPointOfHexCoord x)) +
        hmsosActualDiagonalCellTestVariation L M x k F) := by
  have hbase := hmsosActualDiagonalCellPairing_difference_eq_residual L M x k F hF
  let t := diagonalPointOfHexCoord x
  let g : DiagonalPoint → ℝ := fun u =>
    quantitativeCoordinateChangeG L M (u + t) - quantitativeCoordinateChangeG L M t
  let f : DiagonalPoint → ℝ := fun u => F (coordinateChangeRescale k (u + t))
  have hadd : Continuous (fun u : DiagonalPoint => u + t) := by fun_prop
  have hscale : Continuous (coordinateChangeRescale k) := by
    change Continuous (fun u : DiagonalPoint => (u.1 / k, u.2 / k))
    fun_prop
  have hg : Continuous g := by
    dsimp [g]
    have hh := diagonalLiftHeight_continuous_forVolume M
    have hcoord₁ : Continuous (fun u : DiagonalPoint => (u + t).1) :=
      continuous_fst.comp hadd
    have hcoord₂ : Continuous (fun u : DiagonalPoint => (u + t).2) :=
      continuous_snd.comp hadd
    unfold quantitativeCoordinateChangeG
    have hG : Continuous (fun u : DiagonalPoint =>
        diagonalLiftHeight M (u + t) +
          lozengeOrientationDensity L 0 * (u + t).1 +
          lozengeOrientationDensity L 1 * (u + t).2) := by
      exact ((hh.comp hadd).add (continuous_const.mul hcoord₁)).add
        (continuous_const.mul hcoord₂)
    exact hG.sub continuous_const
  have hf : Continuous f := by
    dsimp [f]
    exact hF.comp (hscale.comp hadd)
  have hgint := hmsosDiagonalCell_continuous_integrableOn g hg
  have hgfint := hmsosDiagonalCell_continuous_integrableOn (fun u => g u * f u) (hg.mul hf)
  have hvariationInt := hmsosDiagonalCell_continuous_integrableOn
    (fun u => g u * (f u - f 0)) (hg.mul (hf.sub continuous_const))
  have hcornerInt := hgint.mul_const (f 0)
  have hsplit :
      (∫ u in hmsosDiagonalOriginCell, g u * f u) =
        (∫ u in hmsosDiagonalOriginCell, g u) * f 0 +
          ∫ u in hmsosDiagonalOriginCell, g u * (f u - f 0) := by
    calc
      _ = ∫ u in hmsosDiagonalOriginCell,
          (g u * f 0 + g u * (f u - f 0)) := by
            apply setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico)
            intro u hu
            ring
      _ = _ := by
        rw [integral_add hcornerInt hvariationInt, integral_mul_const]
  have hbase' :
      (k⁻¹ ^ 2) * (∫ u in hmsosDiagonalOriginCell,
          quantitativeCoordinateChangeG L M (u + t) * F (coordinateChangeRescale k (u + t))) -
        (k⁻¹ ^ 2) *
          (quantitativeCoordinateChangeG L M t *
            (∫ u in hmsosDiagonalOriginCell, F (coordinateChangeRescale k (u + t)))) =
      (k⁻¹ ^ 2) * (∫ u in hmsosDiagonalOriginCell, g u * f u) := by
    simpa [t, g, f] using hbase
  have hresult :
      (∫ u in hmsosDiagonalOriginCell, g u * f u) =
        (hmsosActualDiagonalCellResidual L M x *
            F (coordinateChangeRescale k t)) +
          hmsosActualDiagonalCellTestVariation L M x k F := by
    simpa [hmsosActualDiagonalCellResidual, hmsosActualDiagonalCellTestVariation,
      g, f, t] using hsplit
  rw [hbase']
  have hscaled := congrArg (fun z : ℝ => (k⁻¹ ^ 2) * z) hresult
  simpa only [mul_add] using hscaled

/-- The cell difference with its residual explicitly split into the centered local field `η_x`
and its mean, matching the interpolation formula in the proof of Theorem 5.58 [`thm:dimer-height-gff`]. -/
theorem hmsosActualDiagonalCellPairing_difference_eq_centered_average_and_variation
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) (x : HexCoord)
    (k : ℝ) (F : DiagonalPoint → ℝ) (hF : Continuous F) :
    (k⁻¹ ^ 2) * (∫ u in hmsosDiagonalOriginCell,
        quantitativeCoordinateChangeG L M (u + diagonalPointOfHexCoord x) *
          F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x))) -
      (k⁻¹ ^ 2) *
        (quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) *
          (∫ u in hmsosDiagonalOriginCell,
            F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x)))) =
    (k⁻¹ ^ 2) *
      ((hmsosActualDiagonalCellResidualCentered L M x +
          hmsosActualDiagonalCellResidualMean L x) *
          F (coordinateChangeRescale k (diagonalPointOfHexCoord x)) +
        hmsosActualDiagonalCellTestVariation L M x k F) := by
  have h := hmsosActualDiagonalCellPairing_difference_eq_average_and_variation L M x k F hF
  calc
    _ = (k⁻¹ ^ 2) *
        ((hmsosActualDiagonalCellResidual L M x) *
            F (coordinateChangeRescale k (diagonalPointOfHexCoord x)) +
          hmsosActualDiagonalCellTestVariation L M x k F) := h
    _ = _ := by
      simp only [hmsosActualDiagonalCellResidualCentered]
      ring

/-- Summing the exact cell identity over a finite support cover gives the centered residual
average and the within-cell test variation as separate terms. The residual is later centered by
its stationary mean; for integral-zero tests that mean profile is handled by the periodic-cell
remainder. -/
theorem hmsosActualDiagonalCellPairing_difference_sum_eq_residual_and_variation
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (k : ℝ) (F : DiagonalPoint → ℝ) (hF : Continuous F) (S : Finset HexCoord) :
    (k⁻¹ ^ 2) * ∑ x ∈ S,
        ((∫ u in hmsosDiagonalOriginCell,
            quantitativeCoordinateChangeG L M (u + diagonalPointOfHexCoord x) *
              F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x))) -
          quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) *
            (∫ u in hmsosDiagonalOriginCell,
              F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x)))) =
      (k⁻¹ ^ 2) *
        ((∑ x ∈ S, hmsosActualDiagonalCellResidual L M x *
            F (coordinateChangeRescale k (diagonalPointOfHexCoord x))) +
          ∑ x ∈ S, hmsosActualDiagonalCellTestVariation L M x k F) := by
  have hcell (x : HexCoord) :=
    hmsosActualDiagonalCellPairing_difference_eq_average_and_variation
      L M x k F hF
  calc
    _ = ∑ x ∈ S, (k⁻¹ ^ 2) *
        ((∫ u in hmsosDiagonalOriginCell,
            quantitativeCoordinateChangeG L M (u + diagonalPointOfHexCoord x) *
              F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x))) -
          quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) *
            (∫ u in hmsosDiagonalOriginCell,
              F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x)))) := by
          rw [Finset.mul_sum]
    _ = ∑ x ∈ S, (k⁻¹ ^ 2) *
        (hmsosActualDiagonalCellResidual L M x *
            F (coordinateChangeRescale k (diagonalPointOfHexCoord x)) +
          hmsosActualDiagonalCellTestVariation L M x k F) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hx' : (k⁻¹ ^ 2) *
              ((∫ u in hmsosDiagonalOriginCell,
                  quantitativeCoordinateChangeG L M
                    (u + diagonalPointOfHexCoord x) *
                    F (coordinateChangeRescale k
                      (u + diagonalPointOfHexCoord x))) -
                quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) *
                  (∫ u in hmsosDiagonalOriginCell,
                    F (coordinateChangeRescale k
                      (u + diagonalPointOfHexCoord x)))) =
              (k⁻¹ ^ 2) *
                (hmsosActualDiagonalCellResidual L M x *
                    F (coordinateChangeRescale k (diagonalPointOfHexCoord x)) +
                  hmsosActualDiagonalCellTestVariation L M x k F) := by
            calc
              _ =
                  (k⁻¹ ^ 2) *
                    (∫ u in hmsosDiagonalOriginCell,
                      quantitativeCoordinateChangeG L M
                        (u + diagonalPointOfHexCoord x) *
                        F (coordinateChangeRescale k
                          (u + diagonalPointOfHexCoord x))) -
                    (k⁻¹ ^ 2) *
                      (quantitativeCoordinateChangeG L M
                        (diagonalPointOfHexCoord x) *
                        (∫ u in hmsosDiagonalOriginCell,
                          F (coordinateChangeRescale k
                            (u + diagonalPointOfHexCoord x)))) := by ring
              _ = _ := hcell x
          exact hx'
    _ = (k⁻¹ ^ 2) *
        (∑ x ∈ S,
            (hmsosActualDiagonalCellResidual L M x *
              F (coordinateChangeRescale k (diagonalPointOfHexCoord x)) +
            hmsosActualDiagonalCellTestVariation L M x k F)) := by
          rw [← Finset.mul_sum]
    _ = _ := by rw [Finset.sum_add_distrib]

/-- The summed interpolation identity with the centered local residual and its constant mean
written separately. This is the form used by the ergodic Cesàro limit and the integral-zero
Riemann-sum estimate (the proof of Theorem 5.58 [`thm:dimer-height-gff`]). -/
theorem hmsosActualDiagonalCellPairing_difference_sum_eq_centered_and_mean
    (L : StationaryErgodicLozengeLaw) [IsProbabilityMeasure L.measure]
    (M : PlaneHoneycombMatching) (k : ℝ) (F : DiagonalPoint → ℝ)
    (hF : Continuous F) (S : Finset HexCoord) :
    (k⁻¹ ^ 2) * ∑ x ∈ S,
        ((∫ u in hmsosDiagonalOriginCell,
            quantitativeCoordinateChangeG L M (u + diagonalPointOfHexCoord x) *
              F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x))) -
          quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) *
            (∫ u in hmsosDiagonalOriginCell,
              F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x)))) =
      (k⁻¹ ^ 2) *
        ((∑ x ∈ S, hmsosActualDiagonalCellResidualCentered L M x *
            F (coordinateChangeRescale k (diagonalPointOfHexCoord x))) +
          hmsosActualDiagonalCellResidualMean L (0, 0) *
            (∑ x ∈ S, F (coordinateChangeRescale k (diagonalPointOfHexCoord x))) +
          ∑ x ∈ S, hmsosActualDiagonalCellTestVariation L M x k F) := by
  rw [hmsosActualDiagonalCellPairing_difference_sum_eq_residual_and_variation
    L M k F hF S]
  congr 1
  have hres :
      (∑ x ∈ S, hmsosActualDiagonalCellResidual L M x *
          F (coordinateChangeRescale k (diagonalPointOfHexCoord x))) =
        (∑ x ∈ S, hmsosActualDiagonalCellResidualCentered L M x *
          F (coordinateChangeRescale k (diagonalPointOfHexCoord x))) +
          hmsosActualDiagonalCellResidualMean L (0, 0) *
            (∑ x ∈ S, F (coordinateChangeRescale k (diagonalPointOfHexCoord x))) := by
    calc
      _ = ∑ x ∈ S,
          (hmsosActualDiagonalCellResidualCentered L M x *
              F (coordinateChangeRescale k (diagonalPointOfHexCoord x)) +
            hmsosActualDiagonalCellResidualMean L (0, 0) *
              F (coordinateChangeRescale k (diagonalPointOfHexCoord x))) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [← hmsosActualDiagonalCellResidualMean_eq_origin L x]
        simp only [hmsosActualDiagonalCellResidualCentered]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hres]

theorem quantitativeCoordinateChangeG_cell_increment_bound
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) (x : HexCoord)
    (u : DiagonalPoint) (hu : u ∈ hmsosDiagonalOriginCell) :
    |quantitativeCoordinateChangeG L M (u + diagonalPointOfHexCoord x) -
        quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x)| ≤ 32 := by
  letI : IsProbabilityMeasure L.measure := L.probability
  have hu' : 0 ≤ u.1 ∧ u.1 ≤ 1 ∧ 0 ≤ u.2 ∧ u.2 ≤ 1 := by
    rcases Set.mem_prod.mp hu with ⟨h1, h2⟩
    exact ⟨h1.1, h1.2.le, h2.1, h2.2.le⟩
  have hdist : periodDistance true (u + diagonalPointOfHexCoord x)
      (diagonalPointOfHexCoord x) ≤ 2 := by
    have h := (periodDistance_comparison true
      (u + diagonalPointOfHexCoord x) (diagonalPointOfHexCoord x)).2
    have hcoord : coordinateLength
        (u + diagonalPointOfHexCoord x - diagonalPointOfHexCoord x) =
          coordinateLength u := by
      congr 1
      ext <;> simp
    rw [hcoord] at h
    change periodDistance true (u + diagonalPointOfHexCoord x)
      (diagonalPointOfHexCoord x) ≤ |u.1| + |u.2| at h
    rw [abs_of_nonneg hu'.1, abs_of_nonneg hu'.2.2.1] at h
    linarith
  have hheight := coordinateChange_diagonalHeight_lipschitz M
    (u + diagonalPointOfHexCoord x) (diagonalPointOfHexCoord x)
  have hheight' : |diagonalLiftHeight M (u + diagonalPointOfHexCoord x) -
      diagonalLiftHeight M (diagonalPointOfHexCoord x)| ≤ 30 := by
    calc
      _ ≤ 15 * periodDistance true
          (u + diagonalPointOfHexCoord x) (diagonalPointOfHexCoord x) := hheight
      _ ≤ 15 * 2 := mul_le_mul_of_nonneg_left hdist (by norm_num)
      _ = 30 := by norm_num
  have hρ₀ : 0 ≤ lozengeOrientationDensity L 0 := measureReal_nonneg
  have hρ₁ : 0 ≤ lozengeOrientationDensity L 1 := measureReal_nonneg
  have hρ₀le : lozengeOrientationDensity L 0 ≤ 1 := by
    simpa [lozengeOrientationDensity] using
      (measureReal_le_one (μ := L.measure)
        (s := {N : PlaneHoneycombMatching |
          N.val (TiltedIsing.Impl.Lozenge.blackVertex 0) = 0}))
  have hρ₁le : lozengeOrientationDensity L 1 ≤ 1 := by
    simpa [lozengeOrientationDensity] using
      (measureReal_le_one (μ := L.measure)
        (s := {N : PlaneHoneycombMatching |
          N.val (TiltedIsing.Impl.Lozenge.blackVertex 0) = 1}))
  have hlinear : |lozengeOrientationDensity L 0 * u.1 +
      lozengeOrientationDensity L 1 * u.2| ≤ 2 := by
    have huabs₁ : |u.1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have huabs₂ : |u.2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h₁ : |lozengeOrientationDensity L 0 * u.1| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hρ₀]
      calc
        lozengeOrientationDensity L 0 * |u.1| ≤ lozengeOrientationDensity L 0 * 1 :=
          mul_le_mul_of_nonneg_left huabs₁ hρ₀
        _ ≤ 1 := by simpa using hρ₀le
    have h₂ : |lozengeOrientationDensity L 1 * u.2| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hρ₁]
      calc
        lozengeOrientationDensity L 1 * |u.2| ≤ lozengeOrientationDensity L 1 * 1 :=
          mul_le_mul_of_nonneg_left huabs₂ hρ₁
        _ ≤ 1 := by simpa using hρ₁le
    calc
      _ ≤ |lozengeOrientationDensity L 0 * u.1| +
          |lozengeOrientationDensity L 1 * u.2| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add h₁ h₂
      _ = 2 := by norm_num
  change |(diagonalLiftHeight M (u + diagonalPointOfHexCoord x) +
      lozengeOrientationDensity L 0 * (u + diagonalPointOfHexCoord x).1 +
      lozengeOrientationDensity L 1 * (u + diagonalPointOfHexCoord x).2) -
    (diagonalLiftHeight M (diagonalPointOfHexCoord x) +
      lozengeOrientationDensity L 0 * (diagonalPointOfHexCoord x).1 +
      lozengeOrientationDensity L 1 * (diagonalPointOfHexCoord x).2)| ≤ 32
  have hdiff :
      diagonalLiftHeight M (u + diagonalPointOfHexCoord x) +
          lozengeOrientationDensity L 0 * (u + diagonalPointOfHexCoord x).1 +
          lozengeOrientationDensity L 1 * (u + diagonalPointOfHexCoord x).2 -
        (diagonalLiftHeight M (diagonalPointOfHexCoord x) +
          lozengeOrientationDensity L 0 * (diagonalPointOfHexCoord x).1 +
          lozengeOrientationDensity L 1 * (diagonalPointOfHexCoord x).2) =
      (diagonalLiftHeight M (u + diagonalPointOfHexCoord x) -
          diagonalLiftHeight M (diagonalPointOfHexCoord x)) +
        (lozengeOrientationDensity L 0 * u.1 + lozengeOrientationDensity L 1 * u.2) := by
    rcases x with ⟨a, b⟩
    simp only [diagonalPointOfHexCoord, Prod.fst_add, Prod.snd_add]
    ring_nf
  rw [hdiff]
  calc
    _ ≤ |diagonalLiftHeight M (u + diagonalPointOfHexCoord x) -
        diagonalLiftHeight M (diagonalPointOfHexCoord x)| +
          |lozengeOrientationDensity L 0 * u.1 + lozengeOrientationDensity L 1 * u.2| :=
            abs_add_le _ _
    _ ≤ 30 + 2 := add_le_add hheight' hlinear
    _ = 32 := by norm_num

/-- The within-cell test variation is bounded by `32 ‖∇F‖∞/k` deterministically. -/
theorem hmsosActualDiagonalCellTestVariation_abs_le
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) (x : HexCoord)
    (k : ℝ) (hk : 0 < k) (F : DiagonalPoint → ℝ) (D : ℝ≥0)
    (hF : LipschitzWith D F) :
    |hmsosActualDiagonalCellTestVariation L M x k F| ≤ 32 * (D : ℝ) / k := by
  have hpoint (u : DiagonalPoint) (hu : u ∈ hmsosDiagonalOriginCell) :
      |(quantitativeCoordinateChangeG L M (u + diagonalPointOfHexCoord x) -
          quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x)) *
        (F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x)) -
          F (coordinateChangeRescale k (diagonalPointOfHexCoord x)))| ≤
        32 * (D : ℝ) / k := by
    have hu' : 0 ≤ u.1 ∧ u.1 ≤ 1 ∧ 0 ≤ u.2 ∧ u.2 ≤ 1 := by
      rcases Set.mem_prod.mp hu with ⟨h1, h2⟩
      exact ⟨h1.1, h1.2.le, h2.1, h2.2.le⟩
    have htrans : coordinateChangeRescale k
        (u + diagonalPointOfHexCoord x) -
          coordinateChangeRescale k (diagonalPointOfHexCoord x) =
        coordinateChangeRescale k u := by
      ext <;> simp [coordinateChangeRescale] <;> ring
    have hdist : dist (coordinateChangeRescale k
        (u + diagonalPointOfHexCoord x))
          (coordinateChangeRescale k (diagonalPointOfHexCoord x)) ≤ 1 / k := by
      rw [dist_eq_norm, htrans]
      simp only [coordinateChangeRescale, Prod.norm_def, Real.norm_eq_abs]
      have h₁ : |u.1 / k| ≤ 1 / k := by
        rw [abs_div, abs_of_pos hk]
        exact div_le_div_of_nonneg_right
          (abs_le.mpr ⟨by linarith [hu'.1], by linarith [hu'.2.1]⟩) hk.le
      have h₂ : |u.2 / k| ≤ 1 / k := by
        rw [abs_div, abs_of_pos hk]
        exact div_le_div_of_nonneg_right
          (abs_le.mpr ⟨by linarith [hu'.2.1], by linarith [hu'.2.2]⟩) hk.le
      exact max_le h₁ h₂
    have htest := hF.dist_le_mul
      (coordinateChangeRescale k (u + diagonalPointOfHexCoord x))
      (coordinateChangeRescale k (diagonalPointOfHexCoord x))
    rw [Real.dist_eq] at htest
    have htest' : |F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x)) -
        F (coordinateChangeRescale k (diagonalPointOfHexCoord x))| ≤ (D : ℝ) / k := by
      calc
        _ ≤ (D : ℝ) * dist (coordinateChangeRescale k
            (u + diagonalPointOfHexCoord x))
              (coordinateChangeRescale k (diagonalPointOfHexCoord x)) := htest
        _ ≤ (D : ℝ) * (1 / k) := mul_le_mul_of_nonneg_left hdist D.2
        _ = (D : ℝ) / k := by ring
    calc
      _ = |quantitativeCoordinateChangeG L M (u + diagonalPointOfHexCoord x) -
          quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x)| *
          |F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x)) -
            F (coordinateChangeRescale k (diagonalPointOfHexCoord x))| := by rw [abs_mul]
      _ ≤ 32 * ((D : ℝ) / k) := mul_le_mul
          (quantitativeCoordinateChangeG_cell_increment_bound L M x u hu)
          htest' (abs_nonneg _) (by norm_num)
      _ = 32 * (D : ℝ) / k := by ring
  have hcont : Continuous (fun u : DiagonalPoint =>
      (quantitativeCoordinateChangeG L M (u + diagonalPointOfHexCoord x) -
          quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x)) *
        (F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x)) -
          F (coordinateChangeRescale k (diagonalPointOfHexCoord x)))) := by
    have hadd : Continuous (fun u : DiagonalPoint => u + diagonalPointOfHexCoord x) := by fun_prop
    have hheight := diagonalLiftHeight_continuous_forVolume M
    have hc₁ : Continuous (fun u : DiagonalPoint => (u + diagonalPointOfHexCoord x).1) :=
      continuous_fst.comp hadd
    have hc₂ : Continuous (fun u : DiagonalPoint => (u + diagonalPointOfHexCoord x).2) :=
      continuous_snd.comp hadd
    have hg : Continuous (fun u : DiagonalPoint =>
        quantitativeCoordinateChangeG L M (u + diagonalPointOfHexCoord x)) := by
      unfold quantitativeCoordinateChangeG
      exact ((hheight.comp hadd).add (continuous_const.mul hc₁)).add
        (continuous_const.mul hc₂)
    have hscale : Continuous (coordinateChangeRescale k) := by
      change Continuous (fun u : DiagonalPoint => (u.1 / k, u.2 / k))
      fun_prop
    exact (hg.sub continuous_const).mul
      ((hF.continuous.comp (hscale.comp hadd)).sub continuous_const)
  have hfinite : (volume : Measure DiagonalPoint) hmsosDiagonalOriginCell < ⊤ := by
    change (volume : Measure ℝ).prod (volume : Measure ℝ)
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) < ⊤
    rw [Measure.prod_prod]
    simp [hmsosDiagonalOriginCell, Real.volume_Ico]
  have hbound := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure DiagonalPoint)) (s := hmsosDiagonalOriginCell)
    (f := fun u : DiagonalPoint =>
      (quantitativeCoordinateChangeG L M (u + diagonalPointOfHexCoord x) -
          quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x)) *
        (F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x)) -
          F (coordinateChangeRescale k (diagonalPointOfHexCoord x))))
    (C := 32 * (D : ℝ) / k) hfinite (by
      intro u hu
      rw [Real.norm_eq_abs]
      exact hpoint u hu)
  have hvol : (volume : Measure DiagonalPoint).real hmsosDiagonalOriginCell = 1 := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)).toReal = 1
    simp [hmsosDiagonalOriginCell, Measure.prod_prod, Real.volume_Ico]
  simpa [hmsosActualDiagonalCellTestVariation, Real.norm_eq_abs, hvol] using hbound

/-- A family with `O(k²)` cells has total within-cell error `O(k⁻¹)` after the `k⁻²`
Jacobian. The cardinality hypothesis is supplied by the fixed compact support cell cover. -/
theorem hmsosActualDiagonalCellTestVariation_sum_abs_le
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (k : ℝ) (hk : 0 < k) (F : DiagonalPoint → ℝ) (D : ℝ≥0)
    (hF : LipschitzWith D F) (S : Finset HexCoord) (Ccount : ℝ)
    (hCcount : 0 ≤ Ccount) (hcard : (S.card : ℝ) ≤ Ccount * k ^ 2) :
    |(k⁻¹ ^ 2) * ∑ x ∈ S, hmsosActualDiagonalCellTestVariation L M x k F| ≤
      32 * Ccount * (D : ℝ) / k := by
  have hsum : |∑ x ∈ S, hmsosActualDiagonalCellTestVariation L M x k F| ≤
      (S.card : ℝ) * (32 * (D : ℝ) / k) := by
    calc
      _ ≤ ∑ x ∈ S, |hmsosActualDiagonalCellTestVariation L M x k F| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ S, 32 * (D : ℝ) / k := by
        apply Finset.sum_le_sum
        intro x hx
        exact hmsosActualDiagonalCellTestVariation_abs_le L M x k hk F D hF
      _ = _ := by simp
  have hscale : 0 ≤ k⁻¹ ^ 2 := sq_nonneg _
  rw [abs_mul, abs_of_nonneg hscale]
  calc
    k⁻¹ ^ 2 * |∑ x ∈ S, hmsosActualDiagonalCellTestVariation L M x k F| ≤
        k⁻¹ ^ 2 * ((S.card : ℝ) * (32 * (D : ℝ) / k)) :=
      mul_le_mul_of_nonneg_left hsum hscale
    _ ≤ k⁻¹ ^ 2 * (Ccount * k ^ 2 * (32 * (D : ℝ) / k)) := by
      gcongr
    _ = 32 * Ccount * (D : ℝ) / k := by
      field_simp [ne_of_gt hk]

/-- For an integral-zero Lipschitz test, the constant mean in the cell decomposition contributes
only an `O(k⁻¹)` corner Riemann-sum error. The finite set `S` contains every cell on which the
scaled test is nonzero, and its `O(k²)` cardinality is the support-cell estimate used in
the proof of Theorem 5.58 [`thm:dimer-height-gff`]. -/
theorem hmsosDiagonalCornerRiemannSum_zeroMean_bound
    (k : ℝ) (hk : 0 < k) (F : DiagonalPoint → ℝ)
    (hF : Continuous F) (hcompact : HasCompactSupport F) (hzero : ∫ t, F t = 0)
    (D : ℝ≥0) (hLip : LipschitzWith D F) (S : Finset HexCoord) (Ccount : ℝ)
    (hCcount : 0 ≤ Ccount) (hcard : (S.card : ℝ) ≤ Ccount * k ^ 2)
    (hcellzero : ∀ x, x ∉ S → ∀ u ∈ coordinateChangePhysicalUnitCell x,
      F (coordinateChangeRescale k u) = 0) :
    |(k⁻¹ ^ 2) * ∑ x ∈ S,
      F (coordinateChangeRescale k (diagonalPointOfHexCoord x))| ≤
        Ccount * (D : ℝ) / k := by
  let Fscaled : DiagonalPoint → ℝ := fun u => F (coordinateChangeRescale k u)
  have hscale : Continuous (coordinateChangeRescale k) := by
    change Continuous (fun u : DiagonalPoint => (u.1 / k, u.2 / k))
    fun_prop
  have hFscaled : Continuous Fscaled := by
    dsimp [Fscaled]
    exact hF.comp hscale
  have hcompactscaled : HasCompactSupport Fscaled := by
    change HasCompactSupport (fun u : DiagonalPoint => F (coordinateChangeRescale k u))
    let e : DiagonalPoint ≃ₜ DiagonalPoint :=
      Homeomorph.smulOfNeZero (α := DiagonalPoint) k⁻¹
        (inv_ne_zero (ne_of_gt hk))
    have h := hcompact.comp_homeomorph e
    have heq : (fun u : DiagonalPoint => F (coordinateChangeRescale k u)) = F ∘ e := by
      funext u
      congr 1
      ext <;> simp [e, coordinateChangeRescale, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [heq]
    exact h
  have hchange : ∫ u, Fscaled u = k ^ 2 * ∫ u, F u := by
    change ∫ u, F (coordinateChangeRescale k u) = k ^ 2 * ∫ u, F u
    have h := Measure.integral_comp_smul_of_nonneg
      (μ := (volume : Measure DiagonalPoint)) F k⁻¹ (hR := by positivity)
    have heq : (fun u : DiagonalPoint => F (coordinateChangeRescale k u)) =
        fun u => F (k⁻¹ • u) := by
      funext u
      apply congrArg F
      ext <;> simp [coordinateChangeRescale, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [heq]
    simpa [Module.finrank_prod, abs_of_pos hk, mul_comm, mul_left_comm, mul_assoc] using h
  have hscaledzero : ∫ u, Fscaled u = 0 := by
    rw [hchange, hzero]
    ring
  have hcellzero' (x : HexCoord) (hx : x ∉ S) :
      ∫ u in coordinateChangePhysicalUnitCell x, Fscaled u = 0 := by
    calc
      ∫ u in coordinateChangePhysicalUnitCell x, Fscaled u =
          ∫ u in coordinateChangePhysicalUnitCell x, (0 : ℝ) := by
        apply setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico)
        intro u hu
        exact hcellzero x hx u hu
      _ = 0 := by simp
  have hsumCells :
      ∑ x ∈ S, ∫ u in coordinateChangePhysicalUnitCell x, Fscaled u = 0 := by
    have hdecomp := coordinateChange_integral_eq_tsum_unitCells Fscaled
      hFscaled hcompactscaled
    rw [tsum_eq_sum (fun x hx => hcellzero' x hx)] at hdecomp
    rw [← hdecomp, hscaledzero]
  have hcellBound (x : HexCoord) :
      |F (coordinateChangeRescale k (diagonalPointOfHexCoord x)) -
        ∫ u in coordinateChangePhysicalUnitCell x, Fscaled u| ≤ (D : ℝ) / k := by
    let c := coordinateChangeRescale k (diagonalPointOfHexCoord x)
    let v : DiagonalPoint → ℝ := fun u => Fscaled u - F c
    have hpoint (u : DiagonalPoint) (hu : u ∈ coordinateChangePhysicalUnitCell x) :
        |v u| ≤ (D : ℝ) / k := by
      rcases Set.mem_prod.mp hu with ⟨hu₁, hu₂⟩
      have htrans : coordinateChangeRescale k u - c = coordinateChangeRescale k
          (u - diagonalPointOfHexCoord x) := by
        ext <;> simp [c, coordinateChangeRescale, diagonalPointOfHexCoord,
          div_eq_mul_inv, sub_mul] <;> ring
      have hdist : dist (coordinateChangeRescale k u) c ≤ 1 / k := by
        rw [dist_eq_norm, htrans]
        simp only [Prod.norm_def, Real.norm_eq_abs, coordinateChangeRescale,
          diagonalPointOfHexCoord]
        have h₁ : |(u.1 - (x.1 : ℝ)) / k| ≤ 1 / k := by
          rw [abs_div, abs_of_pos hk]
          exact div_le_div_of_nonneg_right
            (abs_le.mpr ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩) hk.le
        have h₂ : |(u.2 - (x.2 : ℝ)) / k| ≤ 1 / k := by
          rw [abs_div, abs_of_pos hk]
          exact div_le_div_of_nonneg_right
            (abs_le.mpr ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩) hk.le
        exact max_le h₁ h₂
      have hLip' := hLip.dist_le_mul (coordinateChangeRescale k u) c
      rw [Real.dist_eq] at hLip'
      dsimp [v, Fscaled, c]
      calc
        _ ≤ (D : ℝ) * dist (coordinateChangeRescale k u) c := hLip'
        _ ≤ (D : ℝ) * (1 / k) := mul_le_mul_of_nonneg_left hdist D.2
        _ = (D : ℝ) / k := by ring
    have hcont : Continuous v := by
      dsimp [v, Fscaled]
      exact hFscaled.sub continuous_const
    let box : Set DiagonalPoint :=
      Set.Icc (x.1 : ℝ) ((x.1 : ℝ) + 1) ×ˢ
        Set.Icc (x.2 : ℝ) ((x.2 : ℝ) + 1)
    have hbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
    have hsub : coordinateChangePhysicalUnitCell x ⊆ box := by
      intro u hu
      rcases Set.mem_prod.mp hu with ⟨hu₁, hu₂⟩
      exact Set.mem_prod.mpr ⟨Set.Ico_subset_Icc_self hu₁,
        Set.Ico_subset_Icc_self hu₂⟩
    have hfinite :
        (volume : Measure DiagonalPoint) (coordinateChangePhysicalUnitCell x) < ⊤ := by
      change (volume : Measure ℝ).prod (volume : Measure ℝ)
        (Set.Ico (x.1 : ℝ) ((x.1 : ℝ) + 1) ×ˢ
          Set.Ico (x.2 : ℝ) ((x.2 : ℝ) + 1)) < ⊤
      rw [Measure.prod_prod]
      simp [coordinateChangePhysicalUnitCell, Real.volume_Ico]
    have hnorm := norm_setIntegral_le_of_norm_le_const
      (μ := (volume : Measure DiagonalPoint))
      (s := coordinateChangePhysicalUnitCell x) (f := v)
      (C := (D : ℝ) / k) hfinite (by
        intro u hu
        rw [Real.norm_eq_abs]
        exact hpoint u hu)
    have hvol : (volume : Measure DiagonalPoint).real
        (coordinateChangePhysicalUnitCell x) = 1 := by
      change ((volume : Measure ℝ).prod (volume : Measure ℝ)
        (Set.Ico (x.1 : ℝ) ((x.1 : ℝ) + 1) ×ˢ
          Set.Ico (x.2 : ℝ) ((x.2 : ℝ) + 1))).toReal = 1
      simp [coordinateChangePhysicalUnitCell, Measure.prod_prod, Real.volume_Ico]
    have hsplit :
        ∫ u in coordinateChangePhysicalUnitCell x, v u =
          ∫ u in coordinateChangePhysicalUnitCell x, Fscaled u - F c := by
      rfl
    have hconst : ∫ u in coordinateChangePhysicalUnitCell x, F c = F c := by
      simp [hvol]
    have hvint : IntegrableOn v (coordinateChangePhysicalUnitCell x) volume :=
      (hcont.continuousOn.integrableOn_compact hbox).mono_set hsub
    have hFint : IntegrableOn Fscaled (coordinateChangePhysicalUnitCell x) volume :=
      (hFscaled.continuousOn.integrableOn_compact hbox).mono_set hsub
    have hconstInt : IntegrableOn (fun _ : DiagonalPoint => F c)
        (coordinateChangePhysicalUnitCell x) volume := integrableOn_const
    have hrewrite :
        ∫ u in coordinateChangePhysicalUnitCell x, v u =
          (∫ u in coordinateChangePhysicalUnitCell x, Fscaled u) - F c := by
      dsimp [v]
      rw [integral_sub hFint hconstInt, hconst]
    rw [← abs_neg]
    rw [show F c - ∫ u in coordinateChangePhysicalUnitCell x, Fscaled u =
        -((∫ u in coordinateChangePhysicalUnitCell x, Fscaled u) - F c) by ring]
    rw [← hrewrite]
    simpa [v, hvol] using hnorm
  have hsumErr :
      |∑ x ∈ S,
        (F (coordinateChangeRescale k (diagonalPointOfHexCoord x)) -
          ∫ u in coordinateChangePhysicalUnitCell x, Fscaled u)| ≤
        (S.card : ℝ) * ((D : ℝ) / k) := by
    calc
      _ ≤ ∑ x ∈ S,
          |F (coordinateChangeRescale k (diagonalPointOfHexCoord x)) -
            ∫ u in coordinateChangePhysicalUnitCell x, Fscaled u| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ S, (D : ℝ) / k := by
        apply Finset.sum_le_sum
        intro x hx
        exact hcellBound x
      _ = _ := by simp
  have hcorner :
      ∑ x ∈ S, F (coordinateChangeRescale k (diagonalPointOfHexCoord x)) =
        ∑ x ∈ S,
          (F (coordinateChangeRescale k (diagonalPointOfHexCoord x)) -
            ∫ u in coordinateChangePhysicalUnitCell x, Fscaled u) := by
    rw [Finset.sum_sub_distrib, hsumCells, sub_zero]
  have hcoeff : 0 ≤ k⁻¹ ^ 2 := sq_nonneg _
  rw [abs_mul, abs_of_nonneg hcoeff, hcorner]
  calc
    k⁻¹ ^ 2 * |∑ x ∈ S,
        (F (coordinateChangeRescale k (diagonalPointOfHexCoord x)) -
          ∫ u in coordinateChangePhysicalUnitCell x, Fscaled u)| ≤
      k⁻¹ ^ 2 * ((S.card : ℝ) * ((D : ℝ) / k)) :=
        mul_le_mul_of_nonneg_left hsumErr hcoeff
    _ ≤ k⁻¹ ^ 2 * (Ccount * k ^ 2 * ((D : ℝ) / k)) := by
      gcongr
    _ = Ccount * (D : ℝ) / k := by
      field_simp [ne_of_gt hk]

end TiltedIsing.Impl.Transfer

end
