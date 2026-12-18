-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeMoments
public import TiltedIsing.Impl.Transfer.PhysicalReconstructionPalmGeometry

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Real-coordinate interpolation for the coordinate-change height moment

This derives the real-coordinate and Palm bounds in
the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`], from
`HmsosDiagonalHeightSecondMoment`, an expanded form of the moment hypothesis of Proposition 6.6:
the paper assumes `E|g(x)|² ≤ C log(2+|x|)` at lattice vertices and its proof extends the bound
between vertices by affine interpolation and convexity, whereas the Lean premise assumes the bound,
with integrability, at every real diagonal point. A separate helper,
`diagonalHeightSecondMoment_of_logarithmicVariance`, starts instead from the lattice asymptotic
eq. (5.81) [`eq:logarithmic-height-variance`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

private theorem coordinateLength_nonneg (t : DiagonalPoint) :
    0 ≤ coordinateLength t := by
  unfold coordinateLength
  positivity

/-- The source event `A₃(o)`: the orientation-2 horizontal face at the origin. -/
def coordinateChangePalmRootEvent : Set PlaneHoneycombMatching :=
  {M | M.val (blackVertex 0) = 2}

/-- The second moment of `g(t)` under origin horizontal-face Palm conditioning. -/
noncomputable def coordinateChangePalmGSecondMoment
    (L : StationaryErgodicLozengeLaw) (t : DiagonalPoint) : ℝ :=
  (∫ M in coordinateChangePalmRootEvent,
      |quantitativeCoordinateChangeG L M t| ^ 2 ∂L.measure) /
    lozengeOrientationDensity L 2

/-- Deterministic Lipschitz control of the canonical diagonal lift in Euclidean coordinates. -/
theorem coordinateChange_diagonalHeight_lipschitz
    (M : PlaneHoneycombMatching) (t s : DiagonalPoint) :
    |diagonalLiftHeight M t - diagonalLiftHeight M s| ≤
      15 * periodDistance true t s := by
  have ht := (diagonalSurfacePoint_spec M t).1
  have hs := (diagonalSurfacePoint_spec M s).1
  have hl := steppedSurface_lipschitz (matchingSurface_monotone M) ht hs
  rw [(diagonalSurfacePoint_spec M t).2, (diagonalSurfacePoint_spec M s).2] at hl
  have hcoord : |diagonalSurfacePoint M t 2 - diagonalSurfacePoint M s 2| ≤
      ∑ i : Fin 3, |diagonalSurfacePoint M t i - diagonalSurfacePoint M s i| :=
    Finset.single_le_sum (s := Finset.univ)
      (f := fun i : Fin 3 => |diagonalSurfacePoint M t i - diagonalSurfacePoint M s i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ (2 : Fin 3))
  have hheight : |diagonalLiftHeight M t - diagonalLiftHeight M s| =
      |diagonalSurfacePoint M t 2 - diagonalSurfacePoint M s 2| := by
    simp [diagonalLiftHeight]
  rw [hheight]
  exact hcoord.trans hl

/-- Each canonical centered-height coordinate has a finite second moment under the stationary
diagonal law. This is the integrability input for the later Bochner `L²` realization of the
microscopic translation pairing (§6.1 [`sec:quantitative-coordinate-change`]). -/
theorem coordinateChangeG_square_integrable
    (L : StationaryErgodicLozengeLaw) (t : DiagonalPoint) :
    Integrable (fun M : PlaneHoneycombMatching =>
      |quantitativeCoordinateChangeG L M t| ^ 2) L.measure := by
  letI : IsProbabilityMeasure L.measure := L.probability
  let B : ℝ := 15 * periodDistance true t (0, 0) +
    |lozengeOrientationDensity L 0| * |t.1| +
    |lozengeOrientationDensity L 1| * |t.2|
  have hdist : 0 ≤ periodDistance true t (0, 0) := by
    exact (div_nonneg (coordinateLength_nonneg (t - (0, 0))) (by norm_num)).trans
      (periodDistance_comparison true t (0, 0)).1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hmeasG : Measurable (fun M : PlaneHoneycombMatching =>
      quantitativeCoordinateChangeG L M t) := by
    unfold quantitativeCoordinateChangeG
    exact ((diagonalLiftHeight_measurable t).add
      (measurable_const : Measurable fun _ : PlaneHoneycombMatching =>
        lozengeOrientationDensity L 0 * t.1)).add
      (measurable_const : Measurable fun _ : PlaneHoneycombMatching =>
        lozengeOrientationDensity L 1 * t.2)
  have hmeas : Measurable (fun M : PlaneHoneycombMatching =>
      |quantitativeCoordinateChangeG L M t| ^ 2) := hmeasG.abs.pow_const 2
  have hpoint : ∀ M : PlaneHoneycombMatching,
      |quantitativeCoordinateChangeG L M t| ^ 2 ≤ B ^ 2 := by
    intro M
    have hh := coordinateChange_diagonalHeight_lipschitz M t (0, 0)
    have hzero : diagonalLiftHeight M (0, 0) = 0 := by
      have h0 : matchingHeight M (0, 0) = 0 := matchingHeight_zero M
      simpa [diagonalPointOfHexCoord, h0] using
        diagonalLiftHeight_integer M (0, 0)
    rw [hzero, sub_zero] at hh
    have hheight : |diagonalLiftHeight M t| ≤ 15 * periodDistance true t (0, 0) := by
      simpa using hh
    have hplane : |lozengeOrientationDensity L 0 * t.1 +
        lozengeOrientationDensity L 1 * t.2| ≤
        |lozengeOrientationDensity L 0| * |t.1| +
          |lozengeOrientationDensity L 1| * |t.2| := by
      calc
        _ ≤ |lozengeOrientationDensity L 0 * t.1| +
            |lozengeOrientationDensity L 1 * t.2| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul]
    have hsum := abs_add_le (diagonalLiftHeight M t)
      (lozengeOrientationDensity L 0 * t.1 + lozengeOrientationDensity L 1 * t.2)
    have habs : |diagonalLiftHeight M t + lozengeOrientationDensity L 0 * t.1 +
        lozengeOrientationDensity L 1 * t.2| ≤ B := by
      calc
        _ ≤ |diagonalLiftHeight M t| +
            |lozengeOrientationDensity L 0 * t.1 +
              lozengeOrientationDensity L 1 * t.2| := by
          simpa only [add_assoc] using hsum
        _ ≤ B := by dsimp [B]; linarith
    unfold quantitativeCoordinateChangeG
    nlinarith [mul_nonneg
      (sub_nonneg.mpr habs)
      (add_nonneg hB (abs_nonneg
        (diagonalLiftHeight M t + lozengeOrientationDensity L 0 * t.1 +
          lozengeOrientationDensity L 1 * t.2)))]
  apply Integrable.mono' (integrable_const (B ^ 2)) hmeas.aestronglyMeasurable
  filter_upwards [] with M
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hpoint M

private theorem coordinateChangeG_lattice_rounding_bound
    (L : StationaryErgodicLozengeLaw) (t : DiagonalPoint) (x : HexCoord)
    (h₁ : |t.1 - (x.1 : ℝ)| ≤ 1) (h₂ : |t.2 - (x.2 : ℝ)| ≤ 1) :
    ∀ M : PlaneHoneycombMatching,
      |quantitativeCoordinateChangeG L M t -
        quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x)| ≤ 32 := by
  letI : IsProbabilityMeasure L.measure := L.probability
  have hdist : periodDistance true t (diagonalPointOfHexCoord x) ≤ 2 := by
    have h := (periodDistance_comparison true t (diagonalPointOfHexCoord x)).2
    unfold coordinateLength at h
    change periodDistance true t (diagonalPointOfHexCoord x) ≤
      |t.1 - (x.1 : ℝ)| + |t.2 - (x.2 : ℝ)| at h
    exact h.trans (by linarith)
  have hρ₀ : 0 ≤ lozengeOrientationDensity L 0 := measureReal_nonneg
  have hρ₁ : 0 ≤ lozengeOrientationDensity L 1 := measureReal_nonneg
  have hρ₀le : lozengeOrientationDensity L 0 ≤ 1 := by
    simpa [lozengeOrientationDensity] using
      (measureReal_le_one (μ := L.measure)
        (s := {M : PlaneHoneycombMatching | M.val (blackVertex 0) = 0}))
  have hρ₁le : lozengeOrientationDensity L 1 ≤ 1 := by
    simpa [lozengeOrientationDensity] using
      (measureReal_le_one (μ := L.measure)
        (s := {M : PlaneHoneycombMatching | M.val (blackVertex 0) = 1}))
  intro M
  have hheight := coordinateChange_diagonalHeight_lipschitz M t
    (diagonalPointOfHexCoord x)
  have hheight' : |diagonalLiftHeight M t -
      diagonalLiftHeight M (diagonalPointOfHexCoord x)| ≤ 30 := by
    have := mul_le_mul_of_nonneg_left hdist (by norm_num : 0 ≤ (15 : ℝ))
    linarith
  have hline : |lozengeOrientationDensity L 0 * (t.1 - (x.1 : ℝ)) +
      lozengeOrientationDensity L 1 * (t.2 - (x.2 : ℝ))| ≤ 2 := by
    calc
      _ ≤ |lozengeOrientationDensity L 0 * (t.1 - (x.1 : ℝ))| +
          |lozengeOrientationDensity L 1 * (t.2 - (x.2 : ℝ))| := abs_add_le _ _
      _ = lozengeOrientationDensity L 0 * |t.1 - (x.1 : ℝ)| +
          lozengeOrientationDensity L 1 * |t.2 - (x.2 : ℝ)| := by
        rw [abs_mul, abs_of_nonneg hρ₀, abs_mul, abs_of_nonneg hρ₁]
      _ ≤ 2 := by nlinarith
  change |(diagonalLiftHeight M t + lozengeOrientationDensity L 0 * t.1 +
      lozengeOrientationDensity L 1 * t.2) -
    (diagonalLiftHeight M (diagonalPointOfHexCoord x) +
      lozengeOrientationDensity L 0 * (x.1 : ℝ) +
      lozengeOrientationDensity L 1 * (x.2 : ℝ))| ≤ 32
  rw [show diagonalLiftHeight M t + lozengeOrientationDensity L 0 * t.1 +
      lozengeOrientationDensity L 1 * t.2 -
    (diagonalLiftHeight M (diagonalPointOfHexCoord x) +
      lozengeOrientationDensity L 0 * (x.1 : ℝ) +
      lozengeOrientationDensity L 1 * (x.2 : ℝ)) =
      (diagonalLiftHeight M t - diagonalLiftHeight M (diagonalPointOfHexCoord x)) +
        (lozengeOrientationDensity L 0 * (t.1 - (x.1 : ℝ)) +
          lozengeOrientationDensity L 1 * (t.2 - (x.2 : ℝ))) by ring]
  calc
    _ ≤ |diagonalLiftHeight M t - diagonalLiftHeight M
          (diagonalPointOfHexCoord x)| +
        |lozengeOrientationDensity L 0 * (t.1 - (x.1 : ℝ)) +
          lozengeOrientationDensity L 1 * (t.2 - (x.2 : ℝ))| := abs_add_le _ _
    _ ≤ 32 := by linarith

private theorem coordinateChangeGSecondMoment_real_log_bound
    (L : StationaryErgodicLozengeLaw)
    (hvar : LogarithmicHeightVarianceInput L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : DiagonalPoint,
      coordinateChangeGSecondMoment L t ≤ C * Real.log (2 + coordinateLength t) := by
  letI : IsProbabilityMeasure L.measure := L.probability
  obtain ⟨C₀, hC₀, hlat⟩ := coordinateChangeGSecondMoment_lattice_log_bound L hvar
  let C : ℝ := 4 * C₀ + 2048 / Real.log 2
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro t
  let x : HexCoord := (Int.floor t.1, Int.floor t.2)
  let q : DiagonalPoint := diagonalPointOfHexCoord x
  have hx₁lo : 0 ≤ t.1 - (Int.floor t.1 : ℝ) := by
    exact sub_nonneg.mpr (Int.floor_le t.1)
  have hx₁hi : t.1 - (Int.floor t.1 : ℝ) < 1 := by
    have h := Int.lt_floor_add_one t.1
    linarith
  have hx₂lo : 0 ≤ t.2 - (Int.floor t.2 : ℝ) := by
    exact sub_nonneg.mpr (Int.floor_le t.2)
  have hx₂hi : t.2 - (Int.floor t.2 : ℝ) < 1 := by
    have h := Int.lt_floor_add_one t.2
    linarith
  have hx₁ : |t.1 - q.1| ≤ 1 := by
    change |t.1 - (Int.floor t.1 : ℝ)| ≤ 1
    rw [abs_of_nonneg hx₁lo]
    exact hx₁hi.le
  have hx₂ : |t.2 - q.2| ≤ 1 := by
    change |t.2 - (Int.floor t.2 : ℝ)| ≤ 1
    rw [abs_of_nonneg hx₂lo]
    exact hx₂hi.le
  have hround := coordinateChangeG_lattice_rounding_bound L t x ?_ ?_
  · have hqInt := coordinateChangeG_square_integrable L q
    have htInt := coordinateChangeG_square_integrable L t
    have hRhsInt : Integrable (fun M : PlaneHoneycombMatching =>
        2 * |quantitativeCoordinateChangeG L M q| ^ 2 + 2048) L.measure := by
      exact (hqInt.const_mul 2).add (integrable_const 2048)
    have hpoint : ∀ M : PlaneHoneycombMatching,
        |quantitativeCoordinateChangeG L M t| ^ 2 ≤
          2 * |quantitativeCoordinateChangeG L M q| ^ 2 + 2048 := by
      intro M
      have hdiff := hround M
      have habs : |quantitativeCoordinateChangeG L M t| ≤
          |quantitativeCoordinateChangeG L M q| + 32 := by
        calc
          _ = |(quantitativeCoordinateChangeG L M t -
              quantitativeCoordinateChangeG L M q) +
              quantitativeCoordinateChangeG L M q| := by congr 1 <;> ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ _ := by
            calc
              _ ≤ 32 + |quantitativeCoordinateChangeG L M q| :=
                add_le_add hdiff le_rfl
              _ = |quantitativeCoordinateChangeG L M q| + 32 := by ring
      have hprod := mul_nonneg (sub_nonneg.mpr habs)
        (add_nonneg (abs_nonneg (quantitativeCoordinateChangeG L M t))
          (add_nonneg (abs_nonneg (quantitativeCoordinateChangeG L M q))
            (by norm_num : (0 : ℝ) ≤ 32)))
      nlinarith [hprod, sq_nonneg
        (|quantitativeCoordinateChangeG L M q| - 32)]
    have hInt := integral_mono htInt hRhsInt hpoint
    have hmean : coordinateChangeGSecondMoment L t ≤
        2 * coordinateChangeGSecondMoment L q + 2048 := by
      change (∫ M, |quantitativeCoordinateChangeG L M t| ^ 2 ∂L.measure) ≤ _
      calc
        _ ≤ ∫ M, 2 * |quantitativeCoordinateChangeG L M q| ^ 2 + 2048 ∂L.measure := hInt
        _ = 2 * coordinateChangeGSecondMoment L q + 2048 := by
          rw [integral_add (hqInt.const_mul 2) (integrable_const 2048)]
          rw [integral_const_mul]
          simp [coordinateChangeGSecondMoment]
    have hqbound := hlat x
    have hlenq : coordinateLength q ≤ coordinateLength t + 2 := by
      unfold coordinateLength at *
      dsimp [q, x, diagonalPointOfHexCoord]
      have h₁' : |(Int.floor t.1 : ℝ)| ≤ |t.1| + 1 := by
        have hfloor := Int.floor_le t.1
        have hfloor' := Int.lt_floor_add_one t.1
        apply abs_le.mpr
        constructor
        · have hneg : -|t.1| ≤ t.1 := neg_abs_le _
          linarith
        · calc
            (Int.floor t.1 : ℝ) ≤ t.1 := hfloor
            _ ≤ |t.1| := le_abs_self _
            _ ≤ |t.1| + 1 := le_add_of_nonneg_right (by norm_num)
      have h₂' : |(Int.floor t.2 : ℝ)| ≤ |t.2| + 1 := by
        have hfloor := Int.floor_le t.2
        have hfloor' := Int.lt_floor_add_one t.2
        apply abs_le.mpr
        constructor
        · have hneg : -|t.2| ≤ t.2 := neg_abs_le _
          linarith
        · calc
            (Int.floor t.2 : ℝ) ≤ t.2 := hfloor
            _ ≤ |t.2| := le_abs_self _
            _ ≤ |t.2| + 1 := le_add_of_nonneg_right (by norm_num)
      linarith
    have hlen : 0 ≤ coordinateLength t := coordinateLength_nonneg t
    have harg : 2 + coordinateLength q ≤ (2 + coordinateLength t) ^ 2 := by
      nlinarith [hlenq]
    have hlogq : Real.log (2 + coordinateLength q) ≤
        2 * Real.log (2 + coordinateLength t) := by
      have hp1 : 0 < 2 + coordinateLength q := by
        linarith [coordinateLength_nonneg q]
      have hh := Real.log_le_log hp1 harg
      rw [Real.log_pow] at hh
      exact hh
    have hlogpos : 0 ≤ Real.log (2 + coordinateLength t) :=
      Real.log_nonneg (by linarith [hlen])
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hconst : 2048 ≤ 2048 / Real.log 2 *
        Real.log (2 + coordinateLength t) := by
      calc
        2048 = 2048 / Real.log 2 * Real.log 2 := by
          field_simp [ne_of_gt hlog2]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.log_le_log (by norm_num) (by linarith [hlen])) (by positivity)
    have hbound : 2 * coordinateChangeGSecondMoment L q + 2048 ≤
        C * Real.log (2 + coordinateLength t) := by
      calc
        2 * coordinateChangeGSecondMoment L q + 2048 ≤
            2 * (C₀ * Real.log (2 + coordinateLength q)) + 2048 := by gcongr
        _ ≤ 4 * C₀ * Real.log (2 + coordinateLength t) + 2048 := by
          nlinarith [hlogq, hC₀]
        _ ≤ (4 * C₀ + 2048 / Real.log 2) *
              Real.log (2 + coordinateLength t) := by nlinarith [hconst]
    exact hmean.trans hbound
  · simpa [q, diagonalPointOfHexCoord] using hx₁
  · simpa [q, diagonalPointOfHexCoord] using hx₂

/-- Conversion from the stronger exact lattice logarithmic-variance input. The
coordinate-change source chain instead calls `diagonalHeightSecondMoment_of_sourceUpperBound`. -/
theorem diagonalHeightSecondMoment_of_logarithmicVariance
    (L : StationaryErgodicLozengeLaw)
    (hvar : LogarithmicHeightVarianceInput L) :
    ∃ C C' : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧
      (∀ t : DiagonalPoint,
        coordinateChangeGSecondMoment L t ≤ C * Real.log (2 + coordinateLength t)) ∧
      (∀ t : DiagonalPoint,
        coordinateChangeGSecondMoment L t ≤
          (4 * C) * Real.sqrt (1 + coordinateLength t)) ∧
      (∀ t : DiagonalPoint,
        coordinateChangePalmGSecondMoment L t ≤ C' * Real.log (2 + coordinateLength t)) ∧
      (∀ t : DiagonalPoint,
        coordinateChangePalmGSecondMoment L t ≤
          (4 * C') * Real.sqrt (1 + coordinateLength t)) := by
  letI : IsProbabilityMeasure L.measure := L.probability
  obtain ⟨C, hC, hbase⟩ := coordinateChangeGSecondMoment_real_log_bound L hvar
  have hp : 0 < lozengeOrientationDensity L 2 := L.density_positive 2
  let C' : ℝ := C / lozengeOrientationDensity L 2
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  have hPalm : ∀ t : DiagonalPoint,
      coordinateChangePalmGSecondMoment L t ≤ C' * Real.log (2 + coordinateLength t) := by
    intro t
    have hInt := coordinateChangeG_square_integrable L t
    have hnonneg : 0 ≤ᵐ[L.measure] (fun M : PlaneHoneycombMatching =>
        |quantitativeCoordinateChangeG L M t| ^ 2) := by
      filter_upwards [] with M
      positivity
    have hrestricted :
        (∫ M in coordinateChangePalmRootEvent,
          |quantitativeCoordinateChangeG L M t| ^ 2 ∂L.measure) ≤
          coordinateChangeGSecondMoment L t := by
      change (∫ M, |quantitativeCoordinateChangeG L M t| ^ 2 ∂
        (L.measure.restrict coordinateChangePalmRootEvent)) ≤ _
      exact integral_mono_measure Measure.restrict_le_self hnonneg hInt
    have hdiv := div_le_div_of_nonneg_right hrestricted hp.le
    have hdiv' := div_le_div_of_nonneg_right (hbase t) hp.le
    simpa [coordinateChangePalmGSecondMoment, C', div_eq_mul_inv,
      mul_assoc, mul_left_comm, mul_comm] using hdiv.trans hdiv'
  have hlogsqrt : ∀ t : DiagonalPoint,
      Real.log (2 + coordinateLength t) ≤ 4 * Real.sqrt (1 + coordinateLength t) := by
    intro t
    have hlen : 0 ≤ coordinateLength t := coordinateLength_nonneg t
    have harg : 0 < 2 + coordinateLength t := by linarith
    have hsqrt : 0 < Real.sqrt (2 + coordinateLength t) := Real.sqrt_pos.2 harg
    have hroot := Real.log_le_sub_one_of_pos hsqrt
    rw [Real.log_sqrt (le_of_lt harg)] at hroot
    have hsquare₁ := Real.sq_sqrt (show 0 ≤ 2 + coordinateLength t by linarith)
    have hsquare₂ := Real.sq_sqrt (show 0 ≤ 1 + coordinateLength t by linarith)
    have hsqrtbound : Real.sqrt (2 + coordinateLength t) ≤
        2 * Real.sqrt (1 + coordinateLength t) := by
      have hnonneg₁ := Real.sqrt_nonneg (2 + coordinateLength t)
      have hnonneg₂ := Real.sqrt_nonneg (1 + coordinateLength t)
      nlinarith [sq_nonneg (Real.sqrt (2 + coordinateLength t) -
        2 * Real.sqrt (1 + coordinateLength t))]
    nlinarith
  have hbaseSqrt : ∀ t : DiagonalPoint,
      coordinateChangeGSecondMoment L t ≤
        (4 * C) * Real.sqrt (1 + coordinateLength t) := by
    intro t
    calc
      coordinateChangeGSecondMoment L t ≤
          C * Real.log (2 + coordinateLength t) := hbase t
      _ ≤ C * (4 * Real.sqrt (1 + coordinateLength t)) :=
        mul_le_mul_of_nonneg_left (hlogsqrt t) hC
      _ = (4 * C) * Real.sqrt (1 + coordinateLength t) := by ring
  refine ⟨C, C', hC, hC', hbase, hbaseSqrt, hPalm, ?_⟩
  intro t
  calc
    coordinateChangePalmGSecondMoment L t ≤
        C' * Real.log (2 + coordinateLength t) := hPalm t
    _ ≤ C' * (4 * Real.sqrt (1 + coordinateLength t)) :=
      mul_le_mul_of_nonneg_left (hlogsqrt t) hC'
    _ = (4 * C') * Real.sqrt (1 + coordinateLength t) := by ring

/-- Convert `HmsosDiagonalHeightSecondMoment`, an expanded form of the moment hypothesis of
Proposition 6.6 [`prop:physical-height-transfer`], to the all-real-point logarithmic and Palm estimates used by the
coordinate-change chain. The real-point estimate is part of the Lean premise, whereas the paper
assumes the bound at lattice vertices only, so this helper needs no interpolation and does not use
the stronger two-sided logarithmic asymptotic. -/
theorem diagonalHeightSecondMoment_of_sourceUpperBound
    (L : StationaryErgodicLozengeLaw)
    (hvar : HmsosDiagonalHeightSecondMoment L) :
    ∃ C C' : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧
      (∀ t : DiagonalPoint,
        coordinateChangeGSecondMoment L t ≤ C * Real.log (2 + coordinateLength t)) ∧
      (∀ t : DiagonalPoint,
        coordinateChangeGSecondMoment L t ≤
          (4 * C) * Real.sqrt (1 + coordinateLength t)) ∧
      (∀ t : DiagonalPoint,
        coordinateChangePalmGSecondMoment L t ≤ C' * Real.log (2 + coordinateLength t)) ∧
      (∀ t : DiagonalPoint,
        coordinateChangePalmGSecondMoment L t ≤
          (4 * C') * Real.sqrt (1 + coordinateLength t)) := by
  letI : IsProbabilityMeasure L.measure := L.probability
  rcases hvar with ⟨C, hC, hmoment⟩
  have hC0 : 0 ≤ C := hC.le
  have hnorm (t : DiagonalPoint) : ‖t‖ ≤ coordinateLength t := by
    rcases t with ⟨x, y⟩
    simp only [coordinateLength, Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (abs_nonneg y))
      (le_add_of_nonneg_left (abs_nonneg x))
  have hbase : ∀ t : DiagonalPoint,
      coordinateChangeGSecondMoment L t ≤ C * Real.log (2 + coordinateLength t) := by
    intro t
    have hlog := Real.log_le_log (by positivity : 0 < 2 + ‖t‖)
      (by linarith [hnorm t] : 2 + ‖t‖ ≤ 2 + coordinateLength t)
    exact (hmoment t).2.1.trans (mul_le_mul_of_nonneg_left hlog hC0)
  have hlogsqrt : ∀ t : DiagonalPoint,
      Real.log (2 + coordinateLength t) ≤
        4 * Real.sqrt (1 + coordinateLength t) := by
    intro t
    have hlen : 0 ≤ coordinateLength t := coordinateLength_nonneg t
    have harg : 0 < 2 + coordinateLength t := by linarith
    have hsqrt : 0 < Real.sqrt (2 + coordinateLength t) := Real.sqrt_pos.2 harg
    have hroot := Real.log_le_sub_one_of_pos hsqrt
    rw [Real.log_sqrt (le_of_lt harg)] at hroot
    have hsquare₁ := Real.sq_sqrt (show 0 ≤ 2 + coordinateLength t by linarith)
    have hsquare₂ := Real.sq_sqrt (show 0 ≤ 1 + coordinateLength t by linarith)
    have hsqrtbound : Real.sqrt (2 + coordinateLength t) ≤
        2 * Real.sqrt (1 + coordinateLength t) := by
      have hnonneg₁ := Real.sqrt_nonneg (2 + coordinateLength t)
      have hnonneg₂ := Real.sqrt_nonneg (1 + coordinateLength t)
      nlinarith [sq_nonneg (Real.sqrt (2 + coordinateLength t) -
        2 * Real.sqrt (1 + coordinateLength t))]
    nlinarith
  have hbaseSqrt : ∀ t : DiagonalPoint,
      coordinateChangeGSecondMoment L t ≤
        (4 * C) * Real.sqrt (1 + coordinateLength t) := by
    intro t
    calc
      coordinateChangeGSecondMoment L t ≤
          C * Real.log (2 + coordinateLength t) := hbase t
      _ ≤ C * (4 * Real.sqrt (1 + coordinateLength t)) :=
        mul_le_mul_of_nonneg_left (hlogsqrt t) hC0
      _ = (4 * C) * Real.sqrt (1 + coordinateLength t) := by ring
  have hp : 0 < lozengeOrientationDensity L 2 := L.density_positive 2
  let C' : ℝ := C / lozengeOrientationDensity L 2
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  have hPalm : ∀ t : DiagonalPoint,
      coordinateChangePalmGSecondMoment L t ≤ C' * Real.log (2 + coordinateLength t) := by
    intro t
    have hInt := coordinateChangeG_square_integrable L t
    have hnonneg : 0 ≤ᵐ[L.measure] (fun M : PlaneHoneycombMatching =>
        |quantitativeCoordinateChangeG L M t| ^ 2) := by
      filter_upwards [] with M
      positivity
    have hrestricted :
        (∫ M in coordinateChangePalmRootEvent,
          |quantitativeCoordinateChangeG L M t| ^ 2 ∂L.measure) ≤
          coordinateChangeGSecondMoment L t := by
      change (∫ M, |quantitativeCoordinateChangeG L M t| ^ 2 ∂
        (L.measure.restrict coordinateChangePalmRootEvent)) ≤ _
      exact integral_mono_measure Measure.restrict_le_self hnonneg hInt
    have hdiv := div_le_div_of_nonneg_right hrestricted hp.le
    have hdiv' := div_le_div_of_nonneg_right (hbase t) hp.le
    simpa [coordinateChangePalmGSecondMoment, C', div_eq_mul_inv,
      mul_assoc, mul_left_comm, mul_comm] using hdiv.trans hdiv'
  refine ⟨C, C', hC0, hC', hbase, hbaseSqrt, hPalm, ?_⟩
  intro t
  calc
    coordinateChangePalmGSecondMoment L t ≤
        C' * Real.log (2 + coordinateLength t) := hPalm t
    _ ≤ C' * (4 * Real.sqrt (1 + coordinateLength t)) :=
      mul_le_mul_of_nonneg_left (hlogsqrt t) hC'
    _ = (4 * C') * Real.sqrt (1 + coordinateLength t) := by ring

/-- The moment bounds used in the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`], under
`HmsosDiagonalHeightSecondMoment`, an expanded form of its moment hypothesis (see its docstring). -/
theorem lem_diagonal_height_second_moment
    (L : StationaryErgodicLozengeLaw)
    (hvar : HmsosDiagonalHeightSecondMoment L) :
    ∃ C C' : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧
      (∀ t : DiagonalPoint,
        coordinateChangeGSecondMoment L t ≤ C * Real.log (2 + coordinateLength t)) ∧
      (∀ t : DiagonalPoint,
        coordinateChangeGSecondMoment L t ≤
          (4 * C) * Real.sqrt (1 + coordinateLength t)) ∧
      (∀ t : DiagonalPoint,
        coordinateChangePalmGSecondMoment L t ≤ C' * Real.log (2 + coordinateLength t)) ∧
      (∀ t : DiagonalPoint,
        coordinateChangePalmGSecondMoment L t ≤
          (4 * C') * Real.sqrt (1 + coordinateLength t)) := by
  exact diagonalHeightSecondMoment_of_sourceUpperBound L hvar

/-! ### Statement — the proof of Proposition 6.6 [`prop:physical-height-transfer`]

`lem_diagonal_height_second_moment` states the all-real-point
logarithmic bounds, their horizontal-face Palm versions, and square-root consequences of both,
which the paper does not state.

- The fixed-sector law is `L : StationaryErgodicLozengeLaw`.
- The moment hypothesis of Proposition 6.6 [`prop:physical-height-transfer`] (§6.1 [`sec:quantitative-coordinate-change`]) enters through
  the premise `hvar : HmsosDiagonalHeightSecondMoment L`, an expanded Lean form of it (see its docstring).
- The centered height is `quantitativeCoordinateChangeG L M t`; the source
  quantifier over every `t ∈ ℝ²` is recorded in each of the four `∀ t` clauses.
- The Palm event `A₃(o)` is `coordinateChangePalmRootEvent`, and the
  normalization is its orientation density `lozengeOrientationDensity L 2`.
- No interpolation is needed, since the premise covers every real point; the nearest-lattice
  interpolation with `Int.floor` and the rounding constant 32 is used only by
  `diagonalHeightSecondMoment_of_logarithmicVariance`.

The public lemma consumes `HmsosDiagonalHeightSecondMoment`, the expanded Lean form of the moment
hypothesis of Proposition 6.6 [`prop:physical-height-transfer`]; it does not require the two-sided asymptotic
eq. (5.81) [`eq:logarithmic-height-variance`].

Verbatim Lean node statement:

```lean
theorem lem_diagonal_height_second_moment
    (L : StationaryErgodicLozengeLaw)
    (hvar : HmsosDiagonalHeightSecondMoment L) :
    ∃ C C' : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧
      (∀ t : DiagonalPoint,
        coordinateChangeGSecondMoment L t ≤ C * Real.log (2 + coordinateLength t)) ∧
      (∀ t : DiagonalPoint,
        coordinateChangeGSecondMoment L t ≤
          (4 * C) * Real.sqrt (1 + coordinateLength t)) ∧
      (∀ t : DiagonalPoint,
        coordinateChangePalmGSecondMoment L t ≤ C' * Real.log (2 + coordinateLength t)) ∧
      (∀ t : DiagonalPoint,
        coordinateChangePalmGSecondMoment L t ≤
          (4 * C') * Real.sqrt (1 + coordinateLength t))
```

- Source fixed-sector law: `L : StationaryErgodicLozengeLaw`.
- Source's unconditioned `E|g(t)|²` logarithmic bound: the first `∀ t` clause.
- The unconditioned square-root consequence: the second `∀ t` clause.
- The source's changed-constant Palm logarithmic bound under `A₃(o)`: the third `∀ t` clause.
- The Palm square-root consequence: the fourth `∀ t` clause.
- The separate `diagonalHeightSecondMoment_of_logarithmicVariance` helper retains its explicit
  stronger premise for upstream covariance-limit work; it is not used in this source node. -/

end TiltedIsing.Impl.Transfer

end
