-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosDiagonalInterpolationBridge

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Tactic

/-! # Scalar-centered diagonal cell residual

The interpolation residual is defined here as the ordinary scalar integral on a unit cell,
centered by its ordinary scalar expectation. Its measurability, bound, and translation identity
are proved directly, without identifying it with a coeFn of an `L²`-valued Bochner integral.
Source: the proof of Theorem 5.58 [`thm:dimer-height-gff`]; .
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge

/-- Ordinary scalar expectation of the actual origin-cell height increment. -/
noncomputable def hmsosScalarActualCellResidualMean (L : StationaryErgodicLozengeLaw) : ℝ :=
  ∫ M, hmsosActualDiagonalCellResidual L M (0, 0) ∂L.measure

/-- The centered scalar local residual `η_x` used in the finite covariance sum. -/
noncomputable def hmsosScalarActualCellResidualCentered
    (L : StationaryErgodicLozengeLaw) (M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching) (x : HexCoord) : ℝ :=
  hmsosActualDiagonalCellResidual L M x - hmsosScalarActualCellResidualMean L

private theorem hmsosScalarActualCellResidualIntegrand_jointlyMeasurable
    (L : StationaryErgodicLozengeLaw) (x : HexCoord) :
    Measurable (Function.uncurry fun u : DiagonalPoint => fun M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching =>
      quantitativeCoordinateChangeG L M
        (u + diagonalPointOfHexCoord x) -
      quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x)) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · intro M
    have hadd : Continuous (fun u : DiagonalPoint => u + diagonalPointOfHexCoord x) := by
      fun_prop
    have hheight := diagonalLiftHeight_continuous_forVolume M
    have hcoord₁ : Continuous (fun u : DiagonalPoint =>
        (u + diagonalPointOfHexCoord x).1) := continuous_fst.comp hadd
    have hcoord₂ : Continuous (fun u : DiagonalPoint =>
        (u + diagonalPointOfHexCoord x).2) := continuous_snd.comp hadd
    unfold quantitativeCoordinateChangeG
    exact (((hheight.comp hadd).add (continuous_const.mul hcoord₁)).add
      (continuous_const.mul hcoord₂)).sub continuous_const
  · intro u
    have hheight : Measurable (fun M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching =>
        diagonalLiftHeight M (u + diagonalPointOfHexCoord x)) :=
      diagonalLiftHeight_measurable _
    have hbase : Measurable (fun M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching =>
        diagonalLiftHeight M (diagonalPointOfHexCoord x)) :=
      diagonalLiftHeight_measurable _
    unfold quantitativeCoordinateChangeG
    exact ((hheight.add measurable_const).add measurable_const).sub
      ((hbase.add measurable_const).add measurable_const)

/-- The pointwise scalar cell integral is measurable in the matching. The proof uses the
Carathéodory measurability theorem for a function continuous in the cell coordinate and
measurable in the matching, followed by measurability of scalar integration. -/
theorem hmsosActualDiagonalCellResidual_measurable
    (L : StationaryErgodicLozengeLaw) (x : HexCoord) :
    Measurable (fun M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching => hmsosActualDiagonalCellResidual L M x) := by
  have hjoint := hmsosScalarActualCellResidualIntegrand_jointlyMeasurable L x
  have hsm : StronglyMeasurable (Function.uncurry
      (fun u : DiagonalPoint => fun M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching =>
        quantitativeCoordinateChangeG L M (u + diagonalPointOfHexCoord x) -
          quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x))) :=
    hjoint.stronglyMeasurable
  have hIntMeas := hsm.integral_prod_left'
    (μ := (volume.restrict hmsosDiagonalOriginCell))
  change Measurable (fun M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching =>
    ∫ u, quantitativeCoordinateChangeG L M (u + diagonalPointOfHexCoord x) -
      quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x)
        ∂(volume.restrict hmsosDiagonalOriginCell))
  exact hIntMeas.measurable

/-- Every pointwise scalar unit-cell residual is bounded by the stepped-surface increment bound.
-/
theorem hmsosActualDiagonalCellResidual_abs_le
    (L : StationaryErgodicLozengeLaw) (M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching) (x : HexCoord) :
    |hmsosActualDiagonalCellResidual L M x| ≤ 32 := by
  have hfinite : (volume : Measure DiagonalPoint) hmsosDiagonalOriginCell < ⊤ := by
    change (volume : Measure ℝ).prod (volume : Measure ℝ)
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) < ⊤
    rw [Measure.prod_prod]
    simp [hmsosDiagonalOriginCell, Real.volume_Ico]
  have hbound := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure DiagonalPoint)) (s := hmsosDiagonalOriginCell)
    (f := fun u : DiagonalPoint =>
      quantitativeCoordinateChangeG L M (u + diagonalPointOfHexCoord x) -
        quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x))
    (C := 32) hfinite (by
      intro u hu
      rw [Real.norm_eq_abs]
      exact quantitativeCoordinateChangeG_cell_increment_bound L M x u hu)
  have hvol : (volume : Measure DiagonalPoint).real hmsosDiagonalOriginCell = 1 := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)).toReal = 1
    simp [hmsosDiagonalOriginCell, Measure.prod_prod, Real.volume_Ico]
  simpa [hmsosActualDiagonalCellResidual, Real.norm_eq_abs, hvol] using hbound

private theorem hmsosScalarActualCellResidual_integrable
    (L : StationaryErgodicLozengeLaw) :
    Integrable (fun M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching =>
      hmsosActualDiagonalCellResidual L M (0, 0)) L.measure := by
  letI : IsProbabilityMeasure L.measure := L.probability
  apply Integrable.of_bound
    (hmsosActualDiagonalCellResidual_measurable L (0, 0)).aestronglyMeasurable 32
  filter_upwards [] with M
  rw [Real.norm_eq_abs]
  exact hmsosActualDiagonalCellResidual_abs_le L M (0, 0)

/-- The pointwise cell residual is exactly the origin residual of the shifted matching. The
identity follows from the canonical lift cocycle inside the scalar cell integral. -/
theorem hmsosActualDiagonalCellResidual_eq_shift
    (L : StationaryErgodicLozengeLaw) (M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching) (x : HexCoord) :
    hmsosActualDiagonalCellResidual L M x =
      hmsosActualDiagonalCellResidual L (liftShift x M) (0, 0) := by
  apply setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico)
  intro u hu
  have hshiftU := quantitativeCoordinateChangeG_liftShift L M u x
  have hshift0 := quantitativeCoordinateChangeG_liftShift L M (0, 0) x
  have hzero : diagonalPointOfHexCoord (0, 0) = (0, 0) := by
    ext <;> simp [diagonalPointOfHexCoord]
  have hshift0' : quantitativeCoordinateChangeG L (liftShift x M) (0, 0) = 0 := by
    simpa [diagonalPointOfHexCoord] using hshift0
  simp only [hzero]
  have hadd : u + (0, 0) = u := by
    ext <;> simp
  have hshiftU' := hshiftU
  rw [← hshiftU', hshift0']
  rw [hadd]
  simp

/-- Stationarity makes the ordinary scalar mean independent of the cell base point. -/
theorem hmsosScalarActualCellResidualMean_eq_cell
    (L : StationaryErgodicLozengeLaw) (x : HexCoord) :
    (∫ M, hmsosActualDiagonalCellResidual L M x ∂L.measure) =
      hmsosScalarActualCellResidualMean L := by
  rw [show (fun M => hmsosActualDiagonalCellResidual L M x) =
      (fun M => hmsosActualDiagonalCellResidual L (liftShift x M) (0, 0)) from by
        funext M
        exact hmsosActualDiagonalCellResidual_eq_shift L M x]
  exact L.stationary_integral x
    (fun M => hmsosActualDiagonalCellResidual L M (0, 0))
    (hmsosScalarActualCellResidual_integrable L)

/-- The centered scalar residual is measurable and uniformly bounded. -/
theorem hmsosScalarActualCellResidualCentered_measurable
    (L : StationaryErgodicLozengeLaw) (x : HexCoord) :
    Measurable (fun M => hmsosScalarActualCellResidualCentered L M x) := by
  exact (hmsosActualDiagonalCellResidual_measurable L x).sub_const _

theorem hmsosScalarActualCellResidualCentered_abs_le
    (L : StationaryErgodicLozengeLaw) (M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching) (x : HexCoord) :
    |hmsosScalarActualCellResidualCentered L M x| ≤ 64 := by
  letI : IsProbabilityMeasure L.measure := L.probability
  have hmean : |hmsosScalarActualCellResidualMean L| ≤ 32 := by
    dsimp [hmsosScalarActualCellResidualMean]
    calc
      |∫ N, hmsosActualDiagonalCellResidual L N (0, 0) ∂L.measure| ≤
          ∫ N, |hmsosActualDiagonalCellResidual L N (0, 0)| ∂L.measure :=
        abs_integral_le_integral_abs
      _ ≤ ∫ _ : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching, (32 : ℝ) ∂L.measure := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ (fun _ => abs_nonneg _)
        · exact integrable_const 32
        · filter_upwards [] with N
          exact hmsosActualDiagonalCellResidual_abs_le L N (0, 0)
      _ = 32 := by simp [L.probability.measure_univ]
  calc
    |hmsosScalarActualCellResidualCentered L M x| ≤
        |hmsosActualDiagonalCellResidual L M x| +
          |hmsosScalarActualCellResidualMean L| := abs_sub _ _
    _ ≤ 32 + 32 := add_le_add
      (hmsosActualDiagonalCellResidual_abs_le L M x) hmean
    _ = 64 := by norm_num

/-- The exact finite-cell interpolation identity with the residual centered by its ordinary
scalar expectation. No `L²` cell-field realization is used: the raw scalar residual is split by
the definition of `hmsosScalarActualCellResidualCentered`. -/
theorem hmsosActualDiagonalCellPairing_difference_sum_eq_scalarCentered_and_mean
    (L : StationaryErgodicLozengeLaw) (M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching)
    (k : ℝ) (F : DiagonalPoint → ℝ) (hF : Continuous F) (S : Finset HexCoord) :
    (k⁻¹ ^ 2) * ∑ x ∈ S,
        ((∫ u in hmsosDiagonalOriginCell,
            quantitativeCoordinateChangeG L M (u + diagonalPointOfHexCoord x) *
              F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x))) -
          quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) *
            (∫ u in hmsosDiagonalOriginCell,
              F (coordinateChangeRescale k (u + diagonalPointOfHexCoord x)))) =
      (k⁻¹ ^ 2) *
        ((∑ x ∈ S, hmsosScalarActualCellResidualCentered L M x *
            F (coordinateChangeRescale k (diagonalPointOfHexCoord x))) +
          hmsosScalarActualCellResidualMean L *
            (∑ x ∈ S, F (coordinateChangeRescale k (diagonalPointOfHexCoord x))) +
          ∑ x ∈ S, hmsosActualDiagonalCellTestVariation L M x k F) := by
  rw [hmsosActualDiagonalCellPairing_difference_sum_eq_residual_and_variation
    L M k F hF S]
  congr 1
  have hres :
      (∑ x ∈ S, hmsosActualDiagonalCellResidual L M x *
          F (coordinateChangeRescale k (diagonalPointOfHexCoord x))) =
        (∑ x ∈ S, hmsosScalarActualCellResidualCentered L M x *
          F (coordinateChangeRescale k (diagonalPointOfHexCoord x))) +
          hmsosScalarActualCellResidualMean L *
            (∑ x ∈ S, F (coordinateChangeRescale k (diagonalPointOfHexCoord x))) := by
    calc
      _ = ∑ x ∈ S,
          (hmsosScalarActualCellResidualCentered L M x *
              F (coordinateChangeRescale k (diagonalPointOfHexCoord x)) +
            hmsosScalarActualCellResidualMean L *
              F (coordinateChangeRescale k (diagonalPointOfHexCoord x))) := by
        apply Finset.sum_congr rfl
        intro x hx
        simp only [hmsosScalarActualCellResidualCentered]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hres]

/-! ### Statement

`hmsosActualDiagonalCellResidual_measurable` proves measurability by scalar integration of the
jointly measurable cell integrand. `hmsosActualDiagonalCellResidual_eq_shift` and
`hmsosScalarActualCellResidualMean_eq_cell` prove stationarity and centering using the ordinary
scalar expectation. The bound is deterministic from the local stepped-surface Lipschitz estimate.
-/

end TiltedIsing.Impl.Transfer

end
