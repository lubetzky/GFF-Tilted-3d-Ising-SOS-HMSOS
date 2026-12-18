-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeVolumeIdentity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Weighted signed-volume identities -/

public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped ENNReal

/-- Integrating the absolute signed-region density with weight `|z + θ · u|` gives
the diagonal integral with weight `|r| / ρ₃` (the proof of Proposition 6.6 [`prop:physical-height-transfer`]). -/
theorem coordinateChangeWeightedSignedVolume_chart
    (M : PlaneHoneycombMatching) (hgraph : IsGraphConfiguration (matchingSurface M))
    (α : DiagonalPoint) (hρ : 0 < 1 - α.1 - α.2)
    (W : DiagonalPoint → ℝ≥0∞) (hW : Measurable W) :
    (∫⁻ p, W p.1 * ENNReal.ofReal
      |coordinateChangePhysicalSignedVolumeDensity M α 1 1 p *
        (p.2 + (α.1 / (1 - α.1 - α.2)) * p.1.1 +
          (α.2 / (1 - α.1 - α.2)) * p.1.2)| ∂((volume : Measure DiagonalPoint).prod volume)) =
    ∫⁻ p, W (coordinateChangePhysicalBase α p.1 p.2) * ENNReal.ofReal
      |coordinateChangeDiagonalSignedVolumeDensity M α 1 1 p *
        (p.2 / (1 - α.1 - α.2))| ∂((volume : Measure DiagonalPoint).prod volume) := by
  let chart := coordinateChangePhysicalProdChart α
  let plane : DiagonalPoint × ℝ → ℝ := fun p =>
    p.2 + (α.1 / (1 - α.1 - α.2)) * p.1.1 + (α.2 / (1 - α.1 - α.2)) * p.1.2
  let f : DiagonalPoint × ℝ → ℝ≥0∞ := fun p =>
    W p.1 * ENNReal.ofReal |coordinateChangePhysicalSignedVolumeDensity M α 1 1 p * plane p|
  have hfloor : Measurable (fun p : DiagonalPoint × ℝ => (⌊p.1.1⌋, ⌊p.1.2⌋)) := by
    fun_prop
  have hheight : Measurable (fun p : DiagonalPoint × ℝ =>
      (physicalPalmReferenceHeight M (⌊p.1.1⌋, ⌊p.1.2⌋) : ℝ)) :=
    (measurable_of_countable (fun z : ℤ × ℤ => (physicalPalmReferenceHeight M z : ℝ))).comp hfloor
  have hplane : Measurable plane := by unfold plane; fun_prop
  have hphysical : Measurable (coordinateChangePhysicalSignedVolumeDensity M α 1 1) := by
    have hocc : Measurable (fun p : DiagonalPoint × ℝ =>
        if p.2 < (physicalPalmReferenceHeight M (⌊p.1.1⌋, ⌊p.1.2⌋) : ℝ)
          then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_lt measurable_snd hheight) measurable_const measurable_const
    have href : Measurable (fun p : DiagonalPoint × ℝ =>
        if plane p < 0 then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_lt hplane measurable_const) measurable_const measurable_const
    unfold coordinateChangePhysicalSignedVolumeDensity
    exact (hocc.sub href).mul (measurable_const (a := (1 : ℝ)))
  have hf : Measurable f :=
    (hW.comp measurable_fst).mul ((hphysical.mul hplane).abs.ennreal_ofReal)
  have hmp := coordinateChangePhysicalProdChart_measurePreserving α
  change (∫⁻ p, f p ∂((volume : Measure DiagonalPoint).prod volume)) = _
  rw [← hmp.lintegral_comp hf]
  apply lintegral_congr_ae
  filter_upwards [coordinateChangePhysicalSignedVolumeDensity_pullback_ae
    M hgraph α 1 1 hρ] with p hp
  have hbase : (chart p).1 = coordinateChangePhysicalBase α p.1 p.2 := by
    ext <;> simp [chart, coordinateChangePhysicalProdChart, coordinateChangePhysicalBase,
      coordinateChangeLinearBase] <;> ring
  have hvertical : plane (chart p) = p.2 / (1 - α.1 - α.2) := by
    dsimp [plane, chart, coordinateChangePhysicalProdChart]
    field_simp [hρ.ne']
    ring
  dsimp only [f]
  rw [hbase, hvertical, hp]

/-- The weighted vertical slice between two half-lines has mass half the squared
height difference (the proof of Proposition 6.6 [`prop:physical-height-transfer`]). -/
theorem coordinateChangeWeightedVerticalSlice (a b : ℝ) :
    (∫ z : ℝ, |((if z < b then (1 : ℝ) else 0) -
        (if z < a then 1 else 0)) * (z - a)|) = (b - a) ^ 2 / 2 := by
  have haffine (x y : ℝ) :
      (∫ z in x..y, z - a) = (y ^ 2 - x ^ 2) / 2 - (y - x) * a := by
    rw [intervalIntegral.integral_sub (f := fun z : ℝ => z) (g := fun _ => a)
      (continuous_id.intervalIntegrable x y) (continuous_const.intervalIntegrable x y), integral_id, intervalIntegral.integral_const, smul_eq_mul]
  rcases le_total a b with hab | hba
  · have hfun (z : ℝ) :
        |((if z < b then (1 : ℝ) else 0) - (if z < a then 1 else 0)) * (z - a)| =
        (Set.Ico a b).indicator (fun z => z - a) z := by
      by_cases hza : z < a
      · simp [hza, hza.trans_le hab, Set.indicator, not_le.mpr hza]
      by_cases hzb : z < b
      · simp [hza, hzb, Set.indicator, le_of_not_gt hza,
          abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hza))]
      · simp [hza, hzb, Set.indicator]
    simp_rw [hfun]
    rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab, haffine]
    ring
  · have hfun (z : ℝ) :
        |((if z < b then (1 : ℝ) else 0) - (if z < a then 1 else 0)) * (z - a)| =
        (Set.Ico b a).indicator (fun z => -(z - a)) z := by
      by_cases hzb : z < b
      · simp [hzb, hzb.trans_le hba, Set.indicator, not_le.mpr hzb]
      by_cases hza : z < a
      · simp [hza, hzb, Set.indicator, le_of_not_gt hzb, hza.le]
      · simp [hza, hzb, Set.indicator]
    simp_rw [hfun]
    rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc, integral_neg,
      ← intervalIntegral.integral_of_le hba, haffine]
    ring

end TiltedIsing.Impl.Transfer
