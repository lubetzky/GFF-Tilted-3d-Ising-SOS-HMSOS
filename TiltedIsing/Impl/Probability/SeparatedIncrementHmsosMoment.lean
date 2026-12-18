-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Probability.SeparatedIncrementVariance
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferDiagonalStatement
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeMoments

import TiltedIsing.Impl.Transfer.HmsosDiagonalInterpolationBridge
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmPatch
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # Real-point height moments from separated increments

Route (K), The real-point target is the upper bound in
the proof of Proposition 6.6 [`prop:physical-height-transfer`], including the square-root bound on its logarithm. -/

public section

open MeasureTheory Filter
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open scoped BigOperators

namespace TiltedIsing.Impl.Probability

private noncomputable def matchingRealHeight (M : PlaneHoneycombMatching) (x : ℤ × ℤ) : ℝ :=
  (matchingHeight M x : ℝ)

private theorem matchingRealHeight_stationaryBoundedGradient (ν : StationaryErgodicLozengeLaw) :
    StationaryBoundedGradient ν.measure matchingRealHeight := by
  let matchingProbability : IsProbabilityMeasure ν.measure := ν.probability
  constructor
  · intro x
    simpa only [matchingRealHeight, diagonalLiftHeight_integer] using
      diagonalLiftHeight_integrable ν.measure (diagonalPointOfHexCoord x)
  · refine ⟨15, by norm_num, Eventually.of_forall fun M x y => ?_⟩
    have hb := coordinateChange_diagonalHeight_lipschitz M (diagonalPointOfHexCoord x)
      (diagonalPointOfHexCoord y)
    have hp := (periodDistance_comparison true (diagonalPointOfHexCoord x)
      (diagonalPointOfHexCoord y)).2
    rw [diagonalLiftHeight_integer, diagonalLiftHeight_integer] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hp (by norm_num))
  · apply stationaryLatticeIncrements_of_measurePreserving_shifts
    · intro z
      simpa only [matchingRealHeight, diagonalLiftHeight_integer] using
        (diagonalLiftHeight_measurable (diagonalPointOfHexCoord z)).aestronglyMeasurable
    · intro k
      refine ⟨liftShift k, coordinateChangeLiftShift_measurePreserving ν k,
        Eventually.of_forall fun M x y => ?_⟩
      have hl (z : HexCoord) :
          matchingRealHeight (liftShift k M) z =
            matchingRealHeight M (z + k) - matchingRealHeight M k := by
        rw [matchingRealHeight, ← diagonalLiftHeight_integer (liftShift k M),
          liftShift, diagonalLiftHeight_translate]
        have he : diagonalPointOfHexCoord z + diagonalPointOfHexCoord k =
            diagonalPointOfHexCoord (z + k) := by
          ext <;> simp [diagonalPointOfHexCoord]
        rw [he, diagonalLiftHeight_integer]
        rfl
      rw [hl, hl]
      ring

private theorem matchingHeight_measurable_field : Measurable
    (fun M : PlaneHoneycombMatching => matchingHeight M) :=
  (continuous_pi fun z => hmsosMatchingHeight_continuous z).measurable

private theorem diagonalLaw_measure_eq (ν : StationaryErgodicLozengeLaw) :
    (hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ)) =
      ν.measure.map (fun M : PlaneHoneycombMatching => matchingHeight M) :=
  ProbabilityMeasure.toMeasure_map _

private theorem realHeight_measurable_eval (x : HexCoord) :
    Measurable (fun h : HexCoord → ℤ => (h x : ℝ)) :=
  (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (measurable_pi_apply x)

/-- The canonical HMSOS height law inherits stationarity and the uniform gradient bound
from the cocycle on matchings. -/
theorem hmsosDiagonalHeightLaw_stationaryBoundedGradient (ν : StationaryErgodicLozengeLaw) :
    StationaryBoundedGradient (hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ))
      (fun h x => (h x : ℝ)) := by
  let G (M : PlaneHoneycombMatching) := matchingHeight M
  have hG : Measurable G := matchingHeight_measurable_field
  have hs := matchingRealHeight_stationaryBoundedGradient ν
  rw [diagonalLaw_measure_eq]
  constructor
  · intro x
    exact (integrable_map_measure (realHeight_measurable_eval x).aestronglyMeasurable
      hG.aemeasurable).mpr (hs.integrable x)
  · obtain ⟨B, hB, hb⟩ := hs.bounded
    refine ⟨B, hB, ?_⟩
    simp_rw [ae_all_iff]
    intro x y
    have hm : MeasurableSet {g : HexCoord → ℤ |
        |(g x : ℝ) - (g y : ℝ)| ≤ B * (|(x.1 : ℝ) - y.1| + |(x.2 : ℝ) - y.2|)} :=
      measurableSet_le ((realHeight_measurable_eval x).sub (realHeight_measurable_eval y)).abs
        measurable_const
    exact (ae_map_iff hG.aemeasurable hm).mpr (hb.mono fun M hM => hM x y)
  · intro q k x y F hF
    have hm (u v : Fin q → ℤ × ℤ) : Measurable
        (fun g : HexCoord → ℤ => F (fun i => (g (u i) : ℝ) - (g (v i) : ℝ))) :=
      hF.comp (Measurable.of_eval fun i =>
        (realHeight_measurable_eval (u i)).sub (realHeight_measurable_eval (v i)))
    rw [integral_map hG.aemeasurable (hm (fun i => x i + k) (fun i => y i + k)).aestronglyMeasurable,
      integral_map hG.aemeasurable (hm x y).aestronglyMeasurable]
    exact hs.stationary q k x y F hF

private theorem centeredHeight_map (ν : StationaryErgodicLozengeLaw)
    (M : PlaneHoneycombMatching) (x : HexCoord) :
    centeredLatticeHeight (hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ)) (fun h z => (h z : ℝ))
        (matchingHeight M) x =
      centeredLatticeHeight ν.measure matchingRealHeight M x := by
  unfold centeredLatticeHeight matchingRealHeight
  rw [diagonalLaw_measure_eq, integral_map matchingHeight_measurable_field.aemeasurable
    (realHeight_measurable_eval x).aestronglyMeasurable]

private theorem separatedWickOrder_matching_of_heightLaw (ν : StationaryErgodicLozengeLaw)
    {σ : ℝ} {L : IncrementPlane ≃ₗ[ℝ] IncrementPlane} {q : ℕ}
    (hK : SeparatedWickOrder (hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ)) (fun h x => (h x : ℝ)) σ L q) :
    SeparatedWickOrder ν.measure matchingRealHeight σ L q := by
  intro a b δ hδ ε hε
  filter_upwards [hK a b δ hδ ε hε] with n hn
  intro x y hx hxy
  let F (h : HexCoord → ℤ) := ∏ i,
    (centeredLatticeHeight (hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ)) (fun g z => (g z : ℝ))
        h (incrementCell n (x i)) -
      centeredLatticeHeight (hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ)) (fun g z => (g z : ℝ))
        h (incrementCell n (y i)))
  have hc (z : HexCoord) : Measurable (fun h =>
      centeredLatticeHeight (hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ)) (fun g z => (g z : ℝ)) h z) :=
    (realHeight_measurable_eval z).sub measurable_const
  have hF : Measurable F :=
    Finset.measurable_prod _ (fun i _ => (hc _).sub (hc _))
  have hmap : (∫ h, F h ∂(hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ))) =
      ∫ M, F (matchingHeight M) ∂ν.measure := by
    rw [diagonalLaw_measure_eq, integral_map matchingHeight_measurable_field.aemeasurable
      hF.aestronglyMeasurable]
  have hh := hn x y hx hxy
  change |(∫ h, F h ∂(hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ))) - _| < ε at hh
  rw [hmap] at hh
  simpa only [F, centeredHeight_map] using hh

private theorem latticeMoment_eq_variance (ν : StationaryErgodicLozengeLaw) (z : HexCoord) :
    coordinateChangeGSecondMoment ν (diagonalPointOfHexCoord z) =
      incrementVariance ν.measure matchingRealHeight z := by
  unfold coordinateChangeGSecondMoment incrementVariance
  apply integral_congr_ae
  refine Eventually.of_forall fun M => ?_
  dsimp only
  rw [sq_abs, quantitativeCoordinateChangeG_lattice_centered]
  simp only [centeredLatticeHeight, matchingRealHeight, matchingHeight_zero, Int.cast_zero, integral_zero, sub_zero]

private theorem log_two_add_le_rpow_half {r : ℝ} (hr : 0 ≤ r) :
    Real.log (2 + r) ≤ (1 + r) ^ (1 / 2 : ℝ) := by
  let f (x : ℝ) := x - Real.log (1 + x ^ 2)
  have hd (x : ℝ) : HasDerivAt f ((x - 1) ^ 2 / (1 + x ^ 2)) x := by
    have harg : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (0 + 2 * x ^ (2 - 1)) x :=
      (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).pow 2) |>.congr_deriv (by simp)
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hd' : HasDerivAt f (1 - (0 + 2 * x ^ (2 - 1)) / (1 + x ^ 2)) x := by
      have hf : f = (id : ℝ → ℝ) - (fun y => Real.log (1 + y ^ 2)) := by
        funext y
        rfl
      rw [hf]
      exact (hasDerivAt_id x).sub (harg.log hpos.ne')
    convert hd' using 1
    norm_num
    field_simp
    ring
  have hmono : Monotone f := monotone_of_deriv_nonneg
    (fun x => (hd x).differentiableAt) (fun x => by rw [(hd x).deriv]; positivity)
  rw [← Real.sqrt_eq_rpow]
  have hroot : 0 ≤ Real.sqrt (1 + r) := Real.sqrt_nonneg _
  have hlog := hmono hroot
  have he : 1 + Real.sqrt (1 + r) ^ 2 = 2 + r := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  simpa [f, he, sub_nonneg] using hlog

private theorem floor_coord_error (x : ℝ) : |x - (⌊x⌋ : ℤ)| ≤ 1 := by
  have hlo := Int.floor_le x
  have hhi := Int.lt_floor_add_one x
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

private theorem roundedField_error (ν : StationaryErgodicLozengeLaw)
    (M : PlaneHoneycombMatching) (t : DiagonalPoint) :
    |quantitativeCoordinateChangeG ν M t -
      quantitativeCoordinateChangeG ν M (diagonalPointOfHexCoord (⌊t.1⌋, ⌊t.2⌋))| ≤
      30 + |lozengeOrientationDensity ν 0| + |lozengeOrientationDensity ν 1| := by
  let s := diagonalPointOfHexCoord (⌊t.1⌋, ⌊t.2⌋)
  have h₁ : |t.1 - s.1| ≤ 1 := floor_coord_error _
  have h₂ : |t.2 - s.2| ≤ 1 := floor_coord_error _
  have hd : periodDistance true t s ≤ 2 := by
    apply (periodDistance_comparison true t s).2.trans
    change |t.1 - s.1| + |t.2 - s.2| ≤ _
    linarith
  have h := (coordinateChange_diagonalHeight_lipschitz M t s).trans (by
    linarith : 15 * periodDistance true t s ≤ 30)
  let d₀ := lozengeOrientationDensity ν 0
  let d₁ := lozengeOrientationDensity ν 1
  change |quantitativeCoordinateChangeG ν M t - quantitativeCoordinateChangeG ν M s| ≤ _
  have he : quantitativeCoordinateChangeG ν M t - quantitativeCoordinateChangeG ν M s =
      diagonalLiftHeight M t - diagonalLiftHeight M s +
        d₀ * (t.1 - s.1) + d₁ * (t.2 - s.2) := by
    dsimp only [quantitativeCoordinateChangeG, d₀, d₁]
    ring
  rw [he]
  calc
    _ ≤ |diagonalLiftHeight M t - diagonalLiftHeight M s| +
        |d₀ * (t.1 - s.1)| + |d₁ * (t.2 - s.2)| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      linarith [mul_le_mul_of_nonneg_left h₁ (abs_nonneg d₀),
        mul_le_mul_of_nonneg_left h₂ (abs_nonneg d₁)]

/-- The real-point height second moment follows from the order-two clause of (K)
on the diagonal height law. The mean-slope identity identifies the lattice values,
and affine rounding has a bounded error at every real point. -/
theorem hmsosDiagonalHeightSecondMoment_of_separatedWickOrder_two
    (ν : StationaryErgodicLozengeLaw) {σ : ℝ}
    {L : IncrementPlane ≃ₗ[ℝ] IncrementPlane}
    (hK : SeparatedWickOrder (hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ)) (fun h x => (h x : ℝ)) σ L 2) :
    HmsosDiagonalHeightSecondMoment ν := by
  let matchingProbability : IsProbabilityMeasure ν.measure := ν.probability
  obtain ⟨C, hC, hlat⟩ := incrementVariance_log_le_of_separatedWickOrder_two
    (matchingRealHeight_stationaryBoundedGradient ν) (separatedWickOrder_matching_of_heightLaw ν hK)
  let B := 30 + |lozengeOrientationDensity ν 0| + |lozengeOrientationDensity ν 1|
  have hB : 0 ≤ B := by unfold B; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C' := 4 * C + (2 * B ^ 2) / Real.log 2
  have hC' : 0 < C' := by unfold C'; positivity
  refine ⟨C', hC', fun t => ⟨coordinateChangeG_square_integrable ν t, ?_, ?_⟩⟩
  · let z : HexCoord := (⌊t.1⌋, ⌊t.2⌋)
    let s := diagonalPointOfHexCoord z
    let r := ‖t‖
    let a := max |(z.1 : ℝ)| |(z.2 : ℝ)|
    have hr : 0 ≤ r := norm_nonneg _
    have ha : 0 ≤ a := (abs_nonneg _).trans (le_max_left _ _)
    have hrad : a ≤ r + 1 := by
      have h₁ : |t.1| ≤ r := by
        unfold r
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact le_max_left _ _
      have h₂ : |t.2| ≤ r := by
        unfold r
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact le_max_right _ _
      have hcoord (x : ℝ) (hx : |x| ≤ r) : |(⌊x⌋ : ℝ)| ≤ r + 1 := by
        have hh := abs_sub x (x - (⌊x⌋ : ℝ))
        rw [sub_sub_cancel] at hh
        linarith [floor_coord_error x]
      exact max_le (hcoord t.1 h₁) (hcoord t.2 h₂)
    have hlog : Real.log (2 + a) ≤ 2 * Real.log (2 + r) := by
      calc
        Real.log (2 + a) ≤ Real.log ((2 + r) ^ 2) :=
          Real.log_le_log (by positivity) (by nlinarith)
        _ = _ := by simp [Real.log_pow]
    have hlat' : coordinateChangeGSecondMoment ν s ≤ C * Real.log (2 + a) :=
      (latticeMoment_eq_variance ν z).trans_le (hlat z)
    have hpoint (M : PlaneHoneycombMatching) :
        |quantitativeCoordinateChangeG ν M t| ^ 2 ≤
          2 * |quantitativeCoordinateChangeG ν M s| ^ 2 + 2 * B ^ 2 := by
      have hb : |quantitativeCoordinateChangeG ν M t - quantitativeCoordinateChangeG ν M s| ≤ B :=
        roundedField_error ν M t
      have hp := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs] at hp
      rw [sq_abs, sq_abs]
      nlinarith [sq_nonneg (quantitativeCoordinateChangeG ν M t -
        2 * quantitativeCoordinateChangeG ν M s)]
    have hmoment : coordinateChangeGSecondMoment ν t ≤
        2 * coordinateChangeGSecondMoment ν s + 2 * B ^ 2 := by
      unfold coordinateChangeGSecondMoment
      have hi := (coordinateChangeG_square_integrable ν s).const_mul 2
      have hj := (integrable_const (2 * B ^ 2) : Integrable (fun _ : PlaneHoneycombMatching =>
        2 * B ^ 2) ν.measure)
      have hm := integral_mono (coordinateChangeG_square_integrable ν t) (hi.add hj) hpoint
      simp only [Pi.add_apply] at hm
      rw [integral_add hi hj, integral_const_mul, integral_const] at hm
      simpa using hm
    have hbase : Real.log 2 ≤ Real.log (2 + r) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hconst := mul_le_mul_of_nonneg_left hbase
      (show 0 ≤ (2 * B ^ 2) / Real.log 2 by positivity)
    rw [div_mul_cancel₀ _ hlog2.ne'] at hconst
    have hscale := mul_le_mul_of_nonneg_left hlog hC.le
    dsimp only [C']
    rw [add_mul]
    linarith
  · exact mul_le_mul_of_nonneg_left (log_two_add_le_rpow_half (norm_nonneg t)) hC'.le

/-- Route (K) implies the real-point diagonal height second moment. -/
theorem hmsosDiagonalHeightSecondMoment_of_separatedWick
    (ν : StationaryErgodicLozengeLaw) {σ : ℝ}
    {L : IncrementPlane ≃ₗ[ℝ] IncrementPlane}
    (hK : SeparatedWick (hmsosDiagonalHeightLaw ν) σ L) :
    HmsosDiagonalHeightSecondMoment ν :=
  hmsosDiagonalHeightSecondMoment_of_separatedWickOrder_two ν (hK 2 le_rfl)

end TiltedIsing.Impl.Probability

end
