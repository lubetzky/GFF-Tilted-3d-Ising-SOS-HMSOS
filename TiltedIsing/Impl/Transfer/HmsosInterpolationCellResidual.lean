-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeMicroscopicShift
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmCellIntegral
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeErgodicAction

import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! # The translated diagonal cell residual

The residual used in the affine interpolation step is the actual canonical surface height
`diagonalLiftHeight`, with its stationary density plane included. This module first records its
unit-cell integral as an `L²` random variable. The translated-cell formula is written in
coordinates based at the cell origin; this is the change-of-variables form of integrating over
`C_x = x + [0,1)²` (the proof of Theorem 5.58 [`thm:dimer-height-gff`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open scoped ENNReal ContDiff

noncomputable section

/-- The origin unit cell in the diagonal chart. -/
def hmsosDiagonalOriginCell : Set DiagonalPoint :=
  Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1

/-- The `L²` integrand for the residual on the cell based at `x`, pulled back to the origin
cell.  Its values are the actual centered stepped-surface height increments, not an auxiliary
cell field. -/
def hmsosDiagonalCellResidualIntegrand (L : StationaryErgodicLozengeLaw)
    (x : HexCoord) (u : DiagonalPoint) : Lp ℝ 2 L.measure :=
  coordinateChangeG_L2 L (u + diagonalPointOfHexCoord x) -
    coordinateChangeG_L2 L (diagonalPointOfHexCoord x)

private theorem hmsosDiagonalOriginCell_subset_compactBox :
    hmsosDiagonalOriginCell ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  intro u hu
  rcases Set.mem_prod.mp hu with ⟨hu₁, hu₂⟩
  exact Set.mem_prod.mpr ⟨Set.Ico_subset_Icc_self hu₁, Set.Ico_subset_Icc_self hu₂⟩

/-- The pulled-back residual integrand is continuous in its cell coordinate. -/
theorem continuous_hmsosDiagonalCellResidualIntegrand
    (L : StationaryErgodicLozengeLaw) (x : HexCoord) :
    Continuous (hmsosDiagonalCellResidualIntegrand L x) := by
  have hshift : Continuous (fun u : DiagonalPoint =>
      u + diagonalPointOfHexCoord x) := by fun_prop
  exact (coordinateChangeG_L2_continuous L).comp hshift |>.sub continuous_const

/-- The actual diagonal interpolation residual integrated over the unit cell based at `x`,
represented in `L²(L.measure)`.  The pulled-back formula is
`∫_[0,1)² (g(u+x)-g(x)) du`; the `L²` field is the one represented by
`M ↦ diagonalLiftHeight M t + ρ₁t₁ + ρ₂t₂`. -/
noncomputable def hmsosDiagonalCellResidualL2
    (L : StationaryErgodicLozengeLaw) (x : HexCoord) : Lp ℝ 2 L.measure :=
  ∫ u in hmsosDiagonalOriginCell, hmsosDiagonalCellResidualIntegrand L x u

private theorem hmsosDiagonalCellResidualIntegrand_integrableOn
    (L : StationaryErgodicLozengeLaw) (x : HexCoord) :
    IntegrableOn (hmsosDiagonalCellResidualIntegrand L x)
      hmsosDiagonalOriginCell volume := by
  have hbox : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hbig : IntegrableOn (hmsosDiagonalCellResidualIntegrand L x)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume :=
    (continuous_hmsosDiagonalCellResidualIntegrand L x).continuousOn.integrableOn_compact hbox
  exact hbig.mono_set hmsosDiagonalOriginCell_subset_compactBox

/-- Translation covariance of the actual cell residual.  Translating the matching by `x`
turns the residual on the origin cell into the residual on `C_x`; the additive height cocycle
cancels inside each cell difference. -/
theorem hmsosDiagonalCellResidualL2_shift
    (L : StationaryErgodicLozengeLaw) (x : HexCoord) :
    hmsosDiagonalCellResidualL2 L x =
      Lp.compMeasurePreserving (liftShift x)
        (coordinateChangeLiftShift_measurePreserving L x)
        (hmsosDiagonalCellResidualL2 L (0, 0)) := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let S : Lp ℝ 2 L.measure →ₗᵢ[ℝ] Lp ℝ 2 L.measure :=
    Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (p := (2 : ℝ≥0∞)) (liftShift x)
      (coordinateChangeLiftShift_measurePreserving L x)
  have hInt := hmsosDiagonalCellResidualIntegrand_integrableOn L (0, 0)
  have hcomm : S (∫ u in hmsosDiagonalOriginCell,
      hmsosDiagonalCellResidualIntegrand L (0, 0) u) =
      ∫ u in hmsosDiagonalOriginCell,
        S (hmsosDiagonalCellResidualIntegrand L (0, 0) u) := by
    exact (S.toContinuousLinearMap.integral_comp_comm hInt).symm
  change (∫ u in hmsosDiagonalOriginCell,
      hmsosDiagonalCellResidualIntegrand L x u) =
    S (∫ u in hmsosDiagonalOriginCell,
      hmsosDiagonalCellResidualIntegrand L (0, 0) u)
  rw [hcomm]
  apply setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico)
  intro u hu
  letI : IsProbabilityMeasure L.measure := L.probability
  have hshift0 : S (coordinateChangeG_L2 L (0, 0)) = 0 := by
    change Lp.compMeasurePreserving (liftShift x)
      (coordinateChangeLiftShift_measurePreserving L x)
      (coordinateChangeG_L2 L (0, 0)) = 0
    simpa [diagonalPointOfHexCoord] using
      (coordinateChangeG_L2_liftShift L (0, 0) x)
  have hshiftu : S (coordinateChangeG_L2 L u) =
      coordinateChangeG_L2 L (u + diagonalPointOfHexCoord x) -
        coordinateChangeG_L2 L (diagonalPointOfHexCoord x) := by
    change Lp.compMeasurePreserving (liftShift x)
      (coordinateChangeLiftShift_measurePreserving L x)
      (coordinateChangeG_L2 L u) = _
    exact coordinateChangeG_L2_liftShift L u x
  calc
    hmsosDiagonalCellResidualIntegrand L x u =
        S (coordinateChangeG_L2 L u) - S (coordinateChangeG_L2 L (0, 0)) := by
      change coordinateChangeG_L2 L (u + diagonalPointOfHexCoord x) -
          coordinateChangeG_L2 L (diagonalPointOfHexCoord x) = _
      have hshiftu' : S (coordinateChangeG_L2 L u) =
          coordinateChangeG_L2 L (u + diagonalPointOfHexCoord x) -
            coordinateChangeG_L2 L (diagonalPointOfHexCoord x) := by
        simpa [diagonalPointOfHexCoord] using hshiftu
      rw [← hshiftu', hshift0]
      simp
    _ = S (hmsosDiagonalCellResidualIntegrand L (0, 0) u) := by
      calc
        _ = S (coordinateChangeG_L2 L u - coordinateChangeG_L2 L (0, 0)) :=
          (map_sub S _ _).symm
        _ = S (hmsosDiagonalCellResidualIntegrand L (0, 0) u) := by
          congr 1
          have hpoint : u + diagonalPointOfHexCoord (0, 0) = u := by
            ext <;> simp [diagonalPointOfHexCoord]
          change coordinateChangeG_L2 L u - coordinateChangeG_L2 L (0, 0) =
            coordinateChangeG_L2 L (u + diagonalPointOfHexCoord (0, 0)) -
              coordinateChangeG_L2 L (diagonalPointOfHexCoord (0, 0))
          rw [hpoint]
          simp [diagonalPointOfHexCoord]

/-- The centered cell residual is uniformly bounded in `L²`: every point of the unit cell is at
diagonal coordinate distance at most two from its base point, and the actual centered surface
has the deterministic stepped-surface Lipschitz bound. -/
theorem hmsosDiagonalCellResidualL2_norm_le
    (L : StationaryErgodicLozengeLaw) :
    ‖hmsosDiagonalCellResidualL2 L (0, 0)‖ ≤
      2 * (15 + |lozengeOrientationDensity L 0| +
        |lozengeOrientationDensity L 1|) := by
  let C : ℝ := 15 + |lozengeOrientationDensity L 0| +
    |lozengeOrientationDensity L 1|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpoint (u : DiagonalPoint) (hu : u ∈ hmsosDiagonalOriginCell) :
      ‖hmsosDiagonalCellResidualIntegrand L (0, 0) u‖ ≤ 2 * C := by
    have hu' : 0 ≤ u.1 ∧ u.1 ≤ 1 ∧ 0 ≤ u.2 ∧ u.2 ≤ 1 := by
      rcases Set.mem_prod.mp hu with ⟨h1, h2⟩
      exact ⟨h1.1, h1.2.le, h2.1, h2.2.le⟩
    have hlen : coordinateLength u ≤ 2 := by
      simp only [coordinateLength]
      have h1 : |u.1| = u.1 := abs_of_nonneg hu'.1
      have h2 : |u.2| = u.2 := abs_of_nonneg hu'.2.2.1
      rw [h1, h2]
      linarith [hu'.2.1, hu'.2.2.2]
    have hLip := coordinateChangeG_L2_lipschitz L u (0, 0)
    have hzero : diagonalPointOfHexCoord (0, 0) = (0, 0) := by
      ext <;> simp [diagonalPointOfHexCoord]
    change ‖coordinateChangeG_L2 L (u + diagonalPointOfHexCoord (0, 0)) -
      coordinateChangeG_L2 L (diagonalPointOfHexCoord (0, 0))‖ ≤ 2 * C
    rw [hzero]
    have hadd : u + (0, 0) = u := by ext <;> simp
    rw [hadd]
    have hLip' : ‖coordinateChangeG_L2 L u - coordinateChangeG_L2 L (0, 0)‖ ≤
        C * coordinateLength (u - (0, 0)) := by
      simpa [C] using hLip
    have hcoordinate : coordinateLength (u - (0, 0)) = coordinateLength u := by
      simp [coordinateLength]
    calc
      ‖coordinateChangeG_L2 L u - coordinateChangeG_L2 L (0, 0)‖ ≤
          C * coordinateLength (u - (0, 0)) := hLip'
      _ = C * coordinateLength u := by rw [hcoordinate]
      _ ≤ C * 2 := mul_le_mul_of_nonneg_left hlen hC
      _ = 2 * C := by ring
  have hnormint := norm_setIntegral_le_of_norm_le_const_ae'
    (μ := (volume : Measure DiagonalPoint)) (s := hmsosDiagonalOriginCell)
    (f := hmsosDiagonalCellResidualIntegrand L (0, 0)) (C := 2 * C)
    (by
      change (volume : Measure ℝ).prod (volume : Measure ℝ)
        (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) < (∞ : ℝ≥0∞)
      rw [Measure.prod_prod]
      simp [Real.volume_Ico])
    (by
      filter_upwards [] with u hu
      exact hpoint u hu)
  have hvol : volume.real hmsosDiagonalOriginCell = 1 := by
    have hmeasure : volume hmsosDiagonalOriginCell = 1 := by
      change (volume : Measure ℝ).prod (volume : Measure ℝ)
        (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) = 1
      rw [Measure.prod_prod]
      simp [Real.volume_Ico]
    change (volume hmsosDiagonalOriginCell).toReal = 1
    rw [hmeasure]
    norm_num
  simpa [hmsosDiagonalCellResidualL2, C, hvol] using hnormint

/-- The actual translated cell residual, after subtracting its mean, is a stationary centered
`L²` field. Its tested rescaled average vanishes in `L²`; ergodicity alone suffices for this
Cesàro step, so the stronger event-mixing premise is only needed when deriving correlation decay
directly (the proof of Theorem 5.58 [`thm:dimer-height-gff`]). -/
theorem hmsosDiagonalCellResidual_centeredPairing_tendsto_zero
    (L : StationaryErgodicLozengeLaw) [IsProbabilityMeasure L.measure]
    {F : DiagonalPoint → ℝ}
    (hF : ContDiff ℝ ∞ F)
    (hcompact : HasCompactSupport F) :
    Tendsto
      (fun k : ℕ+ => ergodicCorrectionFieldPairing
        (stationaryLozengeErgodicCorrectionAction L) k F
        (hmsosDiagonalCellResidualL2 L (0, 0))) atTop (𝓝 0) := by
  have hFint : Integrable F volume :=
    hF.continuous.integrable_of_hasCompactSupport hcompact
  exact ergodicCorrectionField_tendsto_zero_of_integrable
    (stationaryLozengeErgodicCorrectionAction L)
    (hmsosDiagonalCellResidualL2 L (0, 0))
    (by simpa [ergodicCorrectionPlaneVolume] using hFint)

/-! ### Helper statement

`hmsosDiagonalCellResidualL2` is the cell integral of the actual centered surface increment
`g(M,u+x)-g(M,x)`, represented in `L²` under the stationary lozenge law. The proof of
`hmsosDiagonalCellResidualL2_shift` uses the canonical lift cocycle and linearity of the
Bochner integral; the additive cocycle cancels. -/

end
end TiltedIsing.Impl.Transfer
end
