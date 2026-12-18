-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosDiagonalFrozenPairingPalm
public import TiltedIsing.Impl.Transfer.HmsosInterpolationSupportCounts
public import TiltedIsing.Impl.Transfer.HmsosMixingSimpleFunctionCovariance
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeMomentInterpolation

import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic

/-! # Scalar cocycle identity for frozen pairings

The frozen pairing is a finite scalar cell sum. Its translation formula is therefore proved from
the finite corner expansion and the ordinary scalar height cocycle, without realizing a
pointwise continuum integral as an `L²`-valued Bochner integral.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge
open Filter Topology

/-- The deterministic scalar coefficient of a frozen height cell. It is the integral of the
rescaled test over one unit cell; the random field enters only through a finite scalar sum. -/
noncomputable def hmsosDiagonalFrozenCellCoefficient
    (k : ℝ) (F : DiagonalPoint → ℝ) (x : HexCoord) : ℝ :=
  ∫ u in hmsosDiagonalOriginCell,
    F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x))

/-- Each frozen cell coefficient is bounded by the global test-function bound because the unit
cell has area one. -/
theorem hmsosDiagonalFrozenCellCoefficient_abs_le
    (k : ℝ) (F : DiagonalPoint → ℝ) (x : HexCoord) (W : ℝ)
    (hW : 0 ≤ W) (hFbound : ∀ t, |F t| ≤ W) :
    |hmsosDiagonalFrozenCellCoefficient k F x| ≤ W := by
  let f : DiagonalPoint → ℝ := fun u =>
    F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x))
  have hfinite : volume hmsosDiagonalOriginCell < ⊤ := by
    change (volume : Measure ℝ).prod (volume : Measure ℝ)
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) < ⊤
    rw [Measure.prod_prod]
    simp [Real.volume_Ico]
  have hpoint : ∀ᵐ u ∂volume, u ∈ hmsosDiagonalOriginCell → ‖f u‖ ≤ W := by
    filter_upwards [] with u hu
    rw [Real.norm_eq_abs]
    exact hFbound _
  have hnorm := norm_setIntegral_le_of_norm_le_const_ae'
    (μ := (volume : Measure DiagonalPoint)) (s := hmsosDiagonalOriginCell)
    (f := f) (C := W) hfinite hpoint
  have hvol : volume.real hmsosDiagonalOriginCell = 1 := by
    have hmeasure : volume hmsosDiagonalOriginCell = 1 := by
      change (volume : Measure ℝ).prod (volume : Measure ℝ)
        (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) = 1
      rw [Measure.prod_prod]
      simp [Real.volume_Ico]
    change (volume hmsosDiagonalOriginCell).toReal = 1
    rw [hmeasure]
    norm_num
  simpa [hmsosDiagonalFrozenCellCoefficient, f, Real.norm_eq_abs, hvol] using hnorm

/-- Translating a frozen integral-zero scalar pairing removes the additive root-height term.
The error is a finite weighted sum of lattice height increments. -/
theorem hmsosDiagonalFrozenTestPairingL2_liftShift_sub_ae
    (L : StationaryErgodicLozengeLaw) [IsProbabilityMeasure L.measure]
    (k : ℕ+) (F : DiagonalPoint → ℝ) (R : ℕ)
    (hF : Continuous F) (hcompact : HasCompactSupport F) (hzero : ∫ t, F t = 0)
    (hR : ∀ t ∈ tsupport F, ‖t‖ ≤ (R : ℝ)) (z : HexCoord) :
    (Lp.compMeasurePreserving (liftShift z)
        (coordinateChangeLiftShift_measurePreserving L z)
        (hmsosDiagonalFrozenTestPairingL2 L k F R) -
      hmsosDiagonalFrozenTestPairingL2 L k F R) =ᵐ[L.measure]
      fun M => ((k : ℝ)⁻¹) ^ 2 *
        ∑ x ∈ coordinateChangeSupportCellCover R (k : ℕ),
          (∫ u in hmsosDiagonalOriginCell,
            F (coordinateChangeRescale (k : ℝ)
              (u + diagonalPointOfHexCoord x))) *
            (quantitativeCoordinateChangeG L M
                (diagonalPointOfHexCoord x + diagonalPointOfHexCoord z) -
              quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x)) := by
  classical
  let S := coordinateChangeSupportCellCover R (k : ℕ)
  let a : HexCoord → ℝ := fun x =>
    ∫ u in hmsosDiagonalOriginCell,
      F (coordinateChangeRescale (k : ℝ)
        (u + diagonalPointOfHexCoord x))
  have hcellzero : ∀ x, x ∉ S → ∀ u ∈ coordinateChangePhysicalUnitCell x,
      F (coordinateChangeRescale (k : ℝ) u) = 0 := by
    intro x hx u hu
    exact hmsosDiagonal_scaledTest_cellzero_outside_cover k F R hR x hx u hu
  have hpair := hmsosDiagonalFrozenTestPairingL2_ae_eq_testPairing
    L k F R hR
  have hcorner (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) :
      TiltedIsing.testPairing (L.measure.map matchingHeight) k
        (coordinateChangeProductTest F) (matchingHeight M) =
        ((k : ℝ)⁻¹) ^ 2 * ∑ x ∈ S,
          quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) * a x := by
    simpa [S, a] using hmsosDiagonalTestPairing_eq_corner_sum L M k F S hcellzero
  have hform : (hmsosDiagonalFrozenTestPairingL2 L k F R :
      TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → ℝ) =ᵐ[L.measure]
      fun M => ((k : ℝ)⁻¹) ^ 2 * ∑ x ∈ S,
        quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) * a x := by
    filter_upwards [hpair] with M hM
    rw [hM, hcorner M]
  let hMP := coordinateChangeLiftShift_measurePreserving L z
  have hformShift := hMP.quasiMeasurePreserving.ae_eq_comp hform
  have hcomp := Lp.coeFn_compMeasurePreserving
    (hmsosDiagonalFrozenTestPairingL2 L k F R) hMP
  have hsub := Lp.coeFn_sub
    (Lp.compMeasurePreserving (liftShift z) hMP
      (hmsosDiagonalFrozenTestPairingL2 L k F R))
    (hmsosDiagonalFrozenTestPairingL2 L k F R)
  have hcoeffzero' : ∑ x ∈ S, a x = 0 := by
    simpa [S, a] using hmsosDiagonalFrozenCellCoefficients_sum_zero
      k F R hF hcompact hzero hR
  have hpoint (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) :
      (((k : ℝ)⁻¹) ^ 2 * ∑ x ∈ S,
          quantitativeCoordinateChangeG L (liftShift z M)
              (diagonalPointOfHexCoord x) * a x) -
        ((k : ℝ)⁻¹) ^ 2 * ∑ x ∈ S,
          quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) * a x =
      ((k : ℝ)⁻¹) ^ 2 * ∑ x ∈ S,
        a x * (quantitativeCoordinateChangeG L M
            (diagonalPointOfHexCoord x + diagonalPointOfHexCoord z) -
          quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x)) := by
    have hcocycle (x : HexCoord) :
        quantitativeCoordinateChangeG L (liftShift z M)
            (diagonalPointOfHexCoord x) =
          quantitativeCoordinateChangeG L M
              (diagonalPointOfHexCoord x + diagonalPointOfHexCoord z) -
            quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord z) :=
      quantitativeCoordinateChangeG_liftShift L M (diagonalPointOfHexCoord x) z
    have hsum :
        (∑ x ∈ S, quantitativeCoordinateChangeG L (liftShift z M)
            (diagonalPointOfHexCoord x) * a x) -
          ∑ x ∈ S, quantitativeCoordinateChangeG L M
            (diagonalPointOfHexCoord x) * a x =
        (∑ x ∈ S, a x * (quantitativeCoordinateChangeG L M
            (diagonalPointOfHexCoord x + diagonalPointOfHexCoord z) -
          quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x))) -
          quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord z) *
            ∑ x ∈ S, a x := by
      calc
        _ = ∑ x ∈ S,
            (quantitativeCoordinateChangeG L (liftShift z M)
                (diagonalPointOfHexCoord x) * a x -
              quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) * a x) := by
                rw [Finset.sum_sub_distrib]
        _ = ∑ x ∈ S,
            (a x * (quantitativeCoordinateChangeG L M
                (diagonalPointOfHexCoord x + diagonalPointOfHexCoord z) -
              quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x)) -
              quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord z) * a x) := by
                apply Finset.sum_congr rfl
                intro x hx
                rw [hcocycle]
                ring
        _ = (∑ x ∈ S, a x * (quantitativeCoordinateChangeG L M
                (diagonalPointOfHexCoord x + diagonalPointOfHexCoord z) -
              quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x))) -
              ∑ x ∈ S, quantitativeCoordinateChangeG L M
                (diagonalPointOfHexCoord z) * a x := by
                rw [Finset.sum_sub_distrib]
        _ = (∑ x ∈ S, a x * (quantitativeCoordinateChangeG L M
                (diagonalPointOfHexCoord x + diagonalPointOfHexCoord z) -
              quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x))) -
              quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord z) *
                ∑ x ∈ S, a x := by rw [Finset.mul_sum]
    calc
      ((k : ℝ)⁻¹) ^ 2 *
          ∑ x ∈ S, quantitativeCoordinateChangeG L (liftShift z M)
            (diagonalPointOfHexCoord x) * a x -
        ((k : ℝ)⁻¹) ^ 2 * ∑ x ∈ S,
          quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) * a x =
        ((k : ℝ)⁻¹) ^ 2 *
          ((∑ x ∈ S, quantitativeCoordinateChangeG L (liftShift z M)
              (diagonalPointOfHexCoord x) * a x) -
            ∑ x ∈ S, quantitativeCoordinateChangeG L M
              (diagonalPointOfHexCoord x) * a x) := by ring
      _ = ((k : ℝ)⁻¹) ^ 2 *
          ((∑ x ∈ S, a x * (quantitativeCoordinateChangeG L M
              (diagonalPointOfHexCoord x + diagonalPointOfHexCoord z) -
            quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x))) -
            quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord z) *
              ∑ x ∈ S, a x) := by rw [hsum]
      _ = ((k : ℝ)⁻¹) ^ 2 * ∑ x ∈ S,
          a x * (quantitativeCoordinateChangeG L M
              (diagonalPointOfHexCoord x + diagonalPointOfHexCoord z) -
            quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x)) := by
        rw [hcoeffzero']
        ring
  filter_upwards [hcomp, hsub, hformShift, hform] with M hcompM hsubM hshiftM hformM
  rw [hsubM]
  change (Lp.compMeasurePreserving (liftShift z) hMP
      (hmsosDiagonalFrozenTestPairingL2 L k F R) M -
    hmsosDiagonalFrozenTestPairingL2 L k F R M) = _
  rw [hcompM, hshiftM, hformM]
  exact hpoint M

/-- The lattice increment of the centered diagonal height under a fixed translation. -/
noncomputable def hmsosDiagonalFrozenHeightIncrement
    (L : StationaryErgodicLozengeLaw) (z x : HexCoord)
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) : ℝ :=
  quantitativeCoordinateChangeG L M
      (diagonalPointOfHexCoord x + diagonalPointOfHexCoord z) -
    quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x)

/-- A deterministic Lipschitz bound for increments of the centered diagonal height. -/
theorem quantitativeCoordinateChangeG_pointwise_difference_le
    (L : StationaryErgodicLozengeLaw)
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (t s : DiagonalPoint) :
    |quantitativeCoordinateChangeG L M t - quantitativeCoordinateChangeG L M s| ≤
      (15 + |lozengeOrientationDensity L 0| + |lozengeOrientationDensity L 1|) *
        coordinateLength (t - s) := by
  let C : ℝ := 15 + |lozengeOrientationDensity L 0| +
    |lozengeOrientationDensity L 1|
  have hheight := coordinateChange_diagonalHeight_lipschitz M t s
  have hdist := (periodDistance_comparison true t s).2
  have hlinear :
      |lozengeOrientationDensity L 0 * (t.1 - s.1) +
        lozengeOrientationDensity L 1 * (t.2 - s.2)| ≤
      (|lozengeOrientationDensity L 0| + |lozengeOrientationDensity L 1|) *
        coordinateLength (t - s) := by
    have hadd := abs_add_le
      (lozengeOrientationDensity L 0 * (t.1 - s.1))
      (lozengeOrientationDensity L 1 * (t.2 - s.2))
    have hparts :
        |lozengeOrientationDensity L 0 * (t.1 - s.1)| +
          |lozengeOrientationDensity L 1 * (t.2 - s.2)| ≤
        (|lozengeOrientationDensity L 0| + |lozengeOrientationDensity L 1|) *
          coordinateLength (t - s) := by
      rw [abs_mul, abs_mul]
      simp only [coordinateLength, Prod.fst_sub, Prod.snd_sub]
      calc
        _ ≤ |lozengeOrientationDensity L 0| *
              (|t.1 - s.1| + |t.2 - s.2|) +
            |lozengeOrientationDensity L 1| *
              (|t.1 - s.1| + |t.2 - s.2|) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_right (abs_nonneg (t.2 - s.2)))
              (abs_nonneg (lozengeOrientationDensity L 0))
          · exact mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_left (abs_nonneg (t.1 - s.1)))
              (abs_nonneg (lozengeOrientationDensity L 1))
        _ = _ := by ring
    exact hadd.trans hparts
  have hheight' :
      |diagonalLiftHeight M t - diagonalLiftHeight M s| ≤
        15 * coordinateLength (t - s) :=
    hheight.trans (mul_le_mul_of_nonneg_left hdist (by norm_num))
  have hdiff :
      quantitativeCoordinateChangeG L M t - quantitativeCoordinateChangeG L M s =
        (diagonalLiftHeight M t - diagonalLiftHeight M s) +
          (lozengeOrientationDensity L 0 * (t.1 - s.1) +
            lozengeOrientationDensity L 1 * (t.2 - s.2)) := by
    unfold quantitativeCoordinateChangeG
    ring
  rw [hdiff]
  calc
    _ ≤ |diagonalLiftHeight M t - diagonalLiftHeight M s| +
        |lozengeOrientationDensity L 0 * (t.1 - s.1) +
          lozengeOrientationDensity L 1 * (t.2 - s.2)| := abs_add_le _ _
    _ ≤ 15 * coordinateLength (t - s) +
        (|lozengeOrientationDensity L 0| + |lozengeOrientationDensity L 1|) *
          coordinateLength (t - s) := add_le_add hheight' hlinear
    _ = C * coordinateLength (t - s) := by dsimp [C]; ring

private theorem hmsosDiagonalFrozenHeightIncrement_measurable
    (L : StationaryErgodicLozengeLaw) (z x : HexCoord) :
    Measurable (hmsosDiagonalFrozenHeightIncrement L z x) := by
  have hpoint (q : HexCoord) : Measurable
      (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
        quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord q)) := by
    rw [show (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
        quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord q)) =
      fun M => (matchingHeight M q : ℝ) -
        ∫ N, (matchingHeight N q : ℝ) ∂L.measure by
        funext M
        exact quantitativeCoordinateChangeG_lattice_centered L M q]
    exact (measurable_of_countable fun n : ℤ => (n : ℝ)).comp
      (hmsosMatchingHeight_measurable q) |>.sub measurable_const
  have hadd : diagonalPointOfHexCoord (x + z) =
      diagonalPointOfHexCoord x + diagonalPointOfHexCoord z := by
    ext <;> simp [diagonalPointOfHexCoord]
  change Measurable (fun M =>
    quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x + diagonalPointOfHexCoord z) -
      quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x))
  rw [← hadd]
  exact (hpoint (x + z)).sub (hpoint x)

private theorem hmsosDiagonalFrozenHeightIncrement_abs_le
    (L : StationaryErgodicLozengeLaw) (z x : HexCoord)
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) :
    |hmsosDiagonalFrozenHeightIncrement L z x M| ≤
      (15 + |lozengeOrientationDensity L 0| + |lozengeOrientationDensity L 1|) *
        coordinateLength (diagonalPointOfHexCoord z) := by
  have h := quantitativeCoordinateChangeG_pointwise_difference_le L M
    (diagonalPointOfHexCoord x + diagonalPointOfHexCoord z)
    (diagonalPointOfHexCoord x)
  have hsub :
      diagonalPointOfHexCoord x + diagonalPointOfHexCoord z -
        diagonalPointOfHexCoord x = diagonalPointOfHexCoord z := by
    ext <;> simp
  simpa [hmsosDiagonalFrozenHeightIncrement, hsub] using h

private theorem hmsosDiagonalFrozenHeightIncrement_eq_shift
    (L : StationaryErgodicLozengeLaw)
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (z x : HexCoord) :
    hmsosDiagonalFrozenHeightIncrement L z x M =
      hmsosDiagonalFrozenHeightIncrement L z (0, 0) (liftShift x M) := by
  have hshift := quantitativeCoordinateChangeG_liftShift L M
    (diagonalPointOfHexCoord z) x
  have hshift0 := quantitativeCoordinateChangeG_liftShift L M
    (diagonalPointOfHexCoord (0, 0)) x
  have hzero : diagonalPointOfHexCoord (0, 0) = (0, 0) := by
    ext <;> simp [diagonalPointOfHexCoord]
  rw [hzero] at hshift0
  have hshift0' : quantitativeCoordinateChangeG L (liftShift x M) (0, 0) = 0 := by
    norm_num [diagonalPointOfHexCoord] at hshift0 ⊢
    linarith
  change quantitativeCoordinateChangeG L M
      (diagonalPointOfHexCoord x + diagonalPointOfHexCoord z) -
        quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) =
    quantitativeCoordinateChangeG L (liftShift x M)
      (diagonalPointOfHexCoord (0, 0) + diagonalPointOfHexCoord z) -
        quantitativeCoordinateChangeG L (liftShift x M) (diagonalPointOfHexCoord (0, 0))
  have hzadd : diagonalPointOfHexCoord (0, 0) + diagonalPointOfHexCoord z =
      diagonalPointOfHexCoord z := by
    rw [hzero]
    norm_num
  have hshift0'' : quantitativeCoordinateChangeG L (liftShift x M)
      (diagonalPointOfHexCoord (0, 0)) = 0 := by
    simpa [hzero] using hshift0'
  rw [hzadd, hshift0'', sub_zero, hshift]
  have hadd : diagonalPointOfHexCoord x + diagonalPointOfHexCoord z =
      diagonalPointOfHexCoord z + diagonalPointOfHexCoord x := add_comm _ _
  rw [hadd]

private theorem hmsosDiagonalFrozenHeightIncrement_mean_zero
    (L : StationaryErgodicLozengeLaw) (z : HexCoord) :
    ∫ M, hmsosDiagonalFrozenHeightIncrement L z (0, 0) M ∂L.measure = 0 := by
  letI : IsProbabilityMeasure L.measure := L.probability
  let m (x : HexCoord) : ℝ :=
    ∫ N, (matchingHeight N x : ℝ) ∂L.measure
  have hheightInt (x : HexCoord) : Integrable
      (fun N : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
        (matchingHeight N x : ℝ)) L.measure := by
    have hi := diagonalLiftHeight_integrable L.measure (diagonalPointOfHexCoord x)
    have heq : (fun N : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
        (matchingHeight N x : ℝ)) = fun N =>
          diagonalLiftHeight N (diagonalPointOfHexCoord x) := by
      funext N
      exact (diagonalLiftHeight_integer N x).symm
    rw [heq]
    exact hi
  have hqpoint (x : HexCoord) :
      (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
        quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x)) =
      fun M => (matchingHeight M x : ℝ) - m x := by
    funext M
    simpa [m] using quantitativeCoordinateChangeG_lattice_centered L M x
  have hqInt (x : HexCoord) : Integrable
      (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
        quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x)) L.measure := by
    rw [hqpoint x]
    exact (hheightInt x).sub (integrable_const (m x))
  have hmean (x : HexCoord) :
      ∫ M, quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) ∂L.measure = 0 := by
    rw [hqpoint x]
    have hsub := integral_sub (hheightInt x) (integrable_const (m x))
    rw [hsub]
    simp [m]
  have hzero : diagonalPointOfHexCoord (0, 0) = (0, 0) := by
    ext <;> simp [diagonalPointOfHexCoord]
  have hsum0 : diagonalPointOfHexCoord (0, 0) + diagonalPointOfHexCoord z =
      diagonalPointOfHexCoord z := by rw [hzero]; simp
  change ∫ M, (quantitativeCoordinateChangeG L M
      (diagonalPointOfHexCoord (0, 0) + diagonalPointOfHexCoord z) -
    quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord (0, 0))) ∂L.measure = 0
  rw [hsum0, integral_sub (hqInt z) (hqInt (0, 0)), hmean z, hmean (0, 0)]
  simp

/-- The covariance of two frozen-height increments depends only on their displacement. -/
noncomputable def hmsosDiagonalFrozenHeightIncrementCovariance
    (L : StationaryErgodicLozengeLaw) (z v : HexCoord) : ℝ :=
  ∫ M, hmsosDiagonalFrozenHeightIncrement L z (0, 0) M *
    hmsosDiagonalFrozenHeightIncrement L z v M ∂L.measure

private theorem hmsosDiagonalFrozenHeightIncrement_covariance_identity
    (L : StationaryErgodicLozengeLaw) (z x y : HexCoord) :
    ∫ M, hmsosDiagonalFrozenHeightIncrement L z x M *
      hmsosDiagonalFrozenHeightIncrement L z y M ∂L.measure =
    hmsosDiagonalFrozenHeightIncrementCovariance L z (y - x) := by
  letI : IsProbabilityMeasure L.measure := L.probability
  let f (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) :=
    hmsosDiagonalFrozenHeightIncrement L z (0, 0) M *
      hmsosDiagonalFrozenHeightIncrement L z (y - x) M
  have hfint : Integrable f L.measure := by
    have hfmeas := (hmsosDiagonalFrozenHeightIncrement_measurable L z (0, 0)).mul
      (hmsosDiagonalFrozenHeightIncrement_measurable L z (y - x))
    let B := (15 + |lozengeOrientationDensity L 0| +
      |lozengeOrientationDensity L 1|) * coordinateLength (diagonalPointOfHexCoord z)
    have hB : 0 ≤ B := by unfold B coordinateLength; positivity
    refine Integrable.of_bound hfmeas.aestronglyMeasurable (B * B) ?_
    filter_upwards [] with M
    rw [Real.norm_eq_abs, abs_mul]
    have h₁ := hmsosDiagonalFrozenHeightIncrement_abs_le L z (0, 0) M
    have h₂ := hmsosDiagonalFrozenHeightIncrement_abs_le L z (y - x) M
    have h₁' : |hmsosDiagonalFrozenHeightIncrement L z (0, 0) M| ≤ B := by
      simpa [B] using h₁
    have h₂' : |hmsosDiagonalFrozenHeightIncrement L z (y - x) M| ≤ B := by
      simpa [B] using h₂
    exact mul_le_mul h₁' h₂' (abs_nonneg _) hB
  have hstationary := L.stationary_integral x f hfint
  have hpoint (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) :
      f (liftShift x M) =
        hmsosDiagonalFrozenHeightIncrement L z x M *
          hmsosDiagonalFrozenHeightIncrement L z y M := by
    dsimp [f]
    have hfirst := (hmsosDiagonalFrozenHeightIncrement_eq_shift L M z x).symm
    have hsecond := hmsosDiagonalFrozenHeightIncrement_eq_shift L (liftShift x M)
      z (y - x)
    rw [hfirst, hsecond, coordinateChangeLiftShift_add_pointwise]
    have hxy : y - x + x = y := by ext <;> simp
    rw [hxy, ← hmsosDiagonalFrozenHeightIncrement_eq_shift L M z y]
  calc
    _ = ∫ M, f (liftShift x M) ∂L.measure := by
      apply integral_congr_ae
      filter_upwards [] with M
      exact (hpoint M).symm
    _ = ∫ M, f M ∂L.measure := hstationary
    _ = hmsosDiagonalFrozenHeightIncrementCovariance L z (y - x) := rfl

/-- Mixing makes the covariance of bounded centered diagonal-height increments tend to zero at
large lattice displacement. This is an ordinary scalar covariance statement. -/
theorem hmsosDiagonalFrozenHeightIncrementCovariance_tendsto_zero
    (L : StationaryErgodicLozengeLaw) (hMix : HmsosMixingLozengeLaw L)
    (z : HexCoord) :
    Tendsto (hmsosDiagonalFrozenHeightIncrementCovariance L z) cofinite (𝓝 0) := by
  let f : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → ℝ := fun M =>
    hmsosDiagonalFrozenHeightIncrement L z (0, 0) M
  let B : ℝ :=
    (15 + |lozengeOrientationDensity L 0| + |lozengeOrientationDensity L 1|) *
      coordinateLength (diagonalPointOfHexCoord z)
  have hB : 0 ≤ B := by unfold B coordinateLength; positivity
  have hf : Measurable f := by
    exact hmsosDiagonalFrozenHeightIncrement_measurable L z (0, 0)
  have hbound : ∀ M, |f M| ≤ B := by
    intro M
    exact hmsosDiagonalFrozenHeightIncrement_abs_le L z (0, 0) M
  have hcenter : (∫ M, f M ∂L.measure) = 0 := by
    exact hmsosDiagonalFrozenHeightIncrement_mean_zero L z
  have hdecay := hmsos_boundedScalarCovariance_tendsto_zero L hMix f B hB hf hbound hcenter
  have hcov : hmsosDiagonalFrozenHeightIncrementCovariance L z = fun v =>
      ∫ M, f M * f (TiltedIsing.Impl.Dimers.translatePlaneMatching (-v) M) ∂L.measure := by
    funext v
    unfold hmsosDiagonalFrozenHeightIncrementCovariance
    apply integral_congr_ae
    filter_upwards [] with M
    have hshift := hmsosDiagonalFrozenHeightIncrement_eq_shift L M z v
    change f M * hmsosDiagonalFrozenHeightIncrement L z v M = _
    rw [hshift]
    simp [f, liftShift]
  have hnegInjective : Function.Injective (fun v : HexCoord => -v) := by
    intro x y h
    exact neg_inj.mp h
  have hneg : Tendsto (fun v : HexCoord => -v) cofinite cofinite :=
    hnegInjective.tendsto_cofinite
  rw [hcov]
  exact hdecay.comp hneg

/-- The increment covariance is uniformly bounded by the square of its deterministic increment
bound. -/
theorem hmsosDiagonalFrozenHeightIncrementCovariance_abs_le
    (L : StationaryErgodicLozengeLaw) (z v : HexCoord) :
    |hmsosDiagonalFrozenHeightIncrementCovariance L z v| ≤
      ((15 + |lozengeOrientationDensity L 0| + |lozengeOrientationDensity L 1|) *
        coordinateLength (diagonalPointOfHexCoord z)) ^ 2 := by
  letI : IsProbabilityMeasure L.measure := L.probability
  let B : ℝ := (15 + |lozengeOrientationDensity L 0| +
    |lozengeOrientationDensity L 1|) * coordinateLength (diagonalPointOfHexCoord z)
  have hB : 0 ≤ B := by unfold B coordinateLength; positivity
  have hmeas : Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      hmsosDiagonalFrozenHeightIncrement L z (0, 0) M *
        hmsosDiagonalFrozenHeightIncrement L z v M) :=
    (hmsosDiagonalFrozenHeightIncrement_measurable L z (0, 0)).mul
      (hmsosDiagonalFrozenHeightIncrement_measurable L z v)
  have hbound : ∀ M, |hmsosDiagonalFrozenHeightIncrement L z (0, 0) M *
      hmsosDiagonalFrozenHeightIncrement L z v M| ≤ B * B := by
    intro M
    rw [abs_mul]
    have h₁ := hmsosDiagonalFrozenHeightIncrement_abs_le L z (0, 0) M
    have h₂ := hmsosDiagonalFrozenHeightIncrement_abs_le L z v M
    have h₁' : |hmsosDiagonalFrozenHeightIncrement L z (0, 0) M| ≤ B := by
      simpa [B] using h₁
    have h₂' : |hmsosDiagonalFrozenHeightIncrement L z v M| ≤ B := by
      simpa [B] using h₂
    exact mul_le_mul h₁' h₂' (abs_nonneg _) hB
  have hInt : Integrable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      hmsosDiagonalFrozenHeightIncrement L z (0, 0) M *
        hmsosDiagonalFrozenHeightIncrement L z v M) L.measure := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable (B * B) ?_
    filter_upwards [] with M
    rw [Real.norm_eq_abs]
    exact hbound M
  calc
    |hmsosDiagonalFrozenHeightIncrementCovariance L z v| =
        |∫ M, hmsosDiagonalFrozenHeightIncrement L z (0, 0) M *
          hmsosDiagonalFrozenHeightIncrement L z v M ∂L.measure| := rfl
    _ ≤ ∫ M, |hmsosDiagonalFrozenHeightIncrement L z (0, 0) M *
          hmsosDiagonalFrozenHeightIncrement L z v M| ∂L.measure :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching, (B * B) ∂L.measure := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ (fun _ => abs_nonneg _)
      · exact integrable_const _
      · filter_upwards [] with M
        exact hbound M
    _ = B ^ 2 := by simp [pow_two]
    _ = _ := by rfl

/-- The finite scalar frozen test pairing is asymptotically invariant under every fixed lattice
translation in probability. Its second moment is expanded as a finite covariance double sum and
the near/far split uses mixing; no vector-valued integral realization of a cell residual occurs.
-/
theorem hmsosDiagonalFrozenTestPairingL2_shift_tendstoInMeasure
    (L : StationaryErgodicLozengeLaw) (hMix : HmsosMixingLozengeLaw L)
    (F : DiagonalPoint → ℝ) (hF : Continuous F) (hcompact : HasCompactSupport F)
    (hzero : ∫ t, F t = 0) (R : ℕ)
    (hR : ∀ t ∈ tsupport F, ‖t‖ ≤ (R : ℝ)) (z : HexCoord) :
    TendstoInMeasure L.measure
      (fun n M =>
        (Lp.compMeasurePreserving (liftShift z)
          (coordinateChangeLiftShift_measurePreserving L z)
          (hmsosDiagonalFrozenTestPairingL2 L ⟨n + 1, Nat.succ_pos n⟩ F R) -
        hmsosDiagonalFrozenTestPairingL2 L ⟨n + 1, Nat.succ_pos n⟩ F R) M)
      atTop (fun _ => 0) ∧
    Tendsto
      (fun n => ‖Lp.compMeasurePreserving (liftShift z)
          (coordinateChangeLiftShift_measurePreserving L z)
          (hmsosDiagonalFrozenTestPairingL2 L ⟨n + 1, Nat.succ_pos n⟩ F R) -
        hmsosDiagonalFrozenTestPairingL2 L ⟨n + 1, Nat.succ_pos n⟩ F R‖)
      atTop (𝓝 0) := by
  classical
  letI : IsProbabilityMeasure L.measure := L.probability
  let S : ℕ → Finset HexCoord := fun n =>
    coordinateChangeSupportCellCover R (n + 1)
  let w : ℕ → HexCoord → ℝ := fun n x =>
    hmsosDiagonalFrozenCellCoefficient ((n + 1 : ℕ) : ℝ) F x
  let η : HexCoord → TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → ℝ :=
    fun x M => hmsosDiagonalFrozenHeightIncrement L z x M
  let c : HexCoord → ℝ := hmsosDiagonalFrozenHeightIncrementCovariance L z
  obtain ⟨W, hWbound⟩ := hF.bounded_above_of_compact_support hcompact
  have hW : 0 ≤ W := le_trans (norm_nonneg (F 0)) (hWbound 0)
  have hFbound : ∀ t, |F t| ≤ W := by
    intro t
    simpa [Real.norm_eq_abs] using hWbound t
  let Binc : ℝ := (15 + |lozengeOrientationDensity L 0| +
    |lozengeOrientationDensity L 1|) * coordinateLength (diagonalPointOfHexCoord z)
  have hBinc : 0 ≤ Binc := by unfold Binc coordinateLength; positivity
  have hηmeas : ∀ x, Measurable (η x) := by
    intro x
    exact hmsosDiagonalFrozenHeightIncrement_measurable L z x
  have hηbound : ∀ x M, |η x M| ≤ Binc := by
    intro x M
    exact hmsosDiagonalFrozenHeightIncrement_abs_le L z x M
  have hcov : ∀ x y, (∫ M, η x M * η y M ∂L.measure) = c (y - x) := by
    intro x y
    exact hmsosDiagonalFrozenHeightIncrement_covariance_identity L z x y
  have hcovLimit : Tendsto c cofinite (𝓝 0) :=
    hmsosDiagonalFrozenHeightIncrementCovariance_tendsto_zero L hMix z
  have hcovBound : ∀ v, |c v| ≤ Binc ^ 2 := by
    intro v
    exact hmsosDiagonalFrozenHeightIncrementCovariance_abs_le L z v
  have hweight : ∀ n x, x ∈ S n → |w n x| ≤ W := by
    intro n x hx
    exact hmsosDiagonalFrozenCellCoefficient_abs_le ((n + 1 : ℕ) : ℝ)
      F x W hW hFbound
  have hcard : ∀ n, ((S n).card : ℝ) ≤
      (((2 * R + 3 : ℕ) : ℝ) ^ 2) * (n + 1 : ℝ) ^ 2 := by
    intro n
    simpa [S] using hmsosInterpolationSupportCover_card_bound R n
  have hnear : ∀ D : Finset HexCoord, ∃ CD : ℝ, 0 ≤ CD ∧
      ∀ n, (((S n).product (S n)).filter (fun p => p.2 - p.1 ∈ D)).card ≤
        CD * (n + 1 : ℝ) ^ 2 := by
    intro D
    let CD : ℝ := (D.card : ℝ) * (((2 * R + 3 : ℕ) : ℝ) ^ 2)
    refine ⟨CD, by dsimp [CD]; positivity, ?_⟩
    intro n
    simpa [S, CD, mul_assoc] using hmsosInterpolationSupportCover_nearPairCount R n D
  have hcovCesaro := hmsos_normalizedCovarianceAverage_tendsto_zero S w c
    (Binc ^ 2) W (((2 * R + 3 : ℕ) : ℝ) ^ 2)
    (by positivity) hW (by positivity) hcovBound hcovLimit hweight hcard hnear
  have hscalar := hmsosFiniteScalarResidualAverage_tendstoInMeasure
    L.measure S w η Binc hBinc hηmeas hηbound c hcov hcovCesaro
  have hsecond : Tendsto
      (fun n => ∫ M, (hmsosFiniteScalarResidualAverage S w η n M) ^ 2 ∂L.measure)
      atTop (𝓝 0) := by
    apply hcovCesaro.congr'
    filter_upwards [] with n
    exact (hmsosFiniteScalarResidualAverage_secondMoment L.measure S w η
      Binc hBinc hηmeas hηbound c hcov n).symm
  let D : ℕ → Lp ℝ 2 L.measure := fun n =>
    Lp.compMeasurePreserving (liftShift z)
      (coordinateChangeLiftShift_measurePreserving L z)
      (hmsosDiagonalFrozenTestPairingL2 L ⟨n + 1, Nat.succ_pos n⟩ F R) -
    hmsosDiagonalFrozenTestPairingL2 L ⟨n + 1, Nat.succ_pos n⟩ F R
  let X : ℕ → TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → ℝ := fun n M => D n M
  let Y : ℕ → TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → ℝ := fun n M =>
    hmsosFiniteScalarResidualAverage S w η n M
  have hXY : ∀ n, X n =ᵐ[L.measure] Y n := by
    intro n
    let k : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    have hkreal : (k : ℝ) = (n + 1 : ℝ) := by norm_num [k]
    have hkNat : (k : ℕ) = n + 1 := by norm_num [k]
    filter_upwards [hmsosDiagonalFrozenTestPairingL2_liftShift_sub_ae
      L k F R hF hcompact hzero hR z] with M hM
    dsimp only [X, Y, D]
    change (Lp.compMeasurePreserving (liftShift z)
        (coordinateChangeLiftShift_measurePreserving L z)
        (hmsosDiagonalFrozenTestPairingL2 L k F R) -
      hmsosDiagonalFrozenTestPairingL2 L k F R) M = _
    rw [hM]
    simp only [Y, hmsosFiniteScalarResidualAverage, hmsosFiniteScalarResidualSum,
      S, w, η, hmsosDiagonalFrozenCellCoefficient, hkNat]
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by norm_num]
    congr 1
    field_simp
  have hscalar' : TendstoInMeasure L.measure Y atTop (fun _ => 0) := by
    simpa [Y] using hscalar
  have hYmem (n : ℕ) : MemLp (Y n) 2 L.measure := by
    have hXYD : (fun M => D n M) =ᵐ[L.measure] Y n := by
      simpa [X, D] using hXY n
    exact (memLp_congr_ae hXYD).mp (Lp.memLp (D n))
  have hDeq (n : ℕ) : D n = (hYmem n).toLp (Y n) := by
    apply Lp.ext
    filter_upwards [hXY n, (hYmem n).coeFn_toLp] with M hXYM hYM
    simpa [X, D] using hXYM.trans hYM.symm
  have hnorm (n : ℕ) : ‖D n‖ =
      (∫ M, (Y n M) ^ 2 ∂L.measure) ^ (1 / 2 : ℝ) := by
    rw [hDeq n, Lp.norm_toLp]
    rw [MeasureTheory.toReal_eLpNorm,
      MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
        (by norm_num) (by norm_num)
        (hYmem n).aestronglyMeasurable]
    simp [Real.norm_eq_abs, sq_abs]
  have hnormLimit : Tendsto (fun n => ‖D n‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hεsq : 0 < ε ^ 2 := pow_pos hε 2
    have heventually := hsecond.eventually (Iio_mem_nhds hεsq)
    filter_upwards [heventually] with n hn
    rw [hnorm n, Real.dist_eq]
    have hI : 0 ≤ ∫ M, (Y n M) ^ 2 ∂L.measure :=
      integral_nonneg (fun _ => sq_nonneg _)
    have hpow : 0 ≤ (∫ M, (Y n M) ^ 2 ∂L.measure) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg hI _
    rw [sub_zero, abs_of_nonneg hpow, ← Real.sqrt_eq_rpow]
    exact (Real.sqrt_lt' hε).2 hn
  refine ⟨hscalar'.congr_left (fun n => (hXY n).symm), ?_⟩
  simpa [D] using hnormLimit

end TiltedIsing.Impl.Transfer

end
