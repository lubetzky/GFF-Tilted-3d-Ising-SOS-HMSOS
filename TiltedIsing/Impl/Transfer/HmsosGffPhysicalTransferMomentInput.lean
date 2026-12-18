-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferStatement
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeMomentInterpolation

/-! # Supplying the physical-transfer moment from the exact variance input

§6.1 [`sec:quantitative-coordinate-change`]. The sole analytic input is the
`LogarithmicHeightVarianceInput`, retained explicitly as requested.
The conversion to the moment statement uses the equivalence of planar norms.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge
noncomputable section

private theorem hmsosTransfer_coordinateLength_nonneg (t : DiagonalPoint) :
    0 ≤ coordinateLength t := by
  unfold coordinateLength
  positivity

private theorem hmsosTransfer_diagonalHeight_lipschitz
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

theorem hmsosTransfer_coordinateChangeG_square_integrable
    (L : StationaryErgodicLozengeLaw) (t : DiagonalPoint) :
    Integrable (fun M : PlaneHoneycombMatching =>
      |quantitativeCoordinateChangeG L M t| ^ 2) L.measure := by
  letI : IsProbabilityMeasure L.measure := L.probability
  let B : ℝ := 15 * periodDistance true t (0, 0) +
    |lozengeOrientationDensity L 0| * |t.1| +
    |lozengeOrientationDensity L 1| * |t.2|
  have hdist : 0 ≤ periodDistance true t (0, 0) := by
    exact (div_nonneg (hmsosTransfer_coordinateLength_nonneg (t - (0, 0))) (by norm_num)).trans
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
    have hh := hmsosTransfer_diagonalHeight_lipschitz M t (0, 0)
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

private theorem hmsosTransfer_log_le_sqrt (r : ℝ) (hr : 0 ≤ r) :
    Real.log (2 + r) ≤ (1 + r) ^ (1 / 2 : ℝ) := by
  let y := Real.sqrt (1 + r)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y ^ 2 = 1 + r := Real.sq_sqrt (by positivity)
  have he := Real.sum_le_exp_of_nonneg hy 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hpoly : 1 + y ^ 2 ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by
    nlinarith [mul_nonneg hy (sq_nonneg (y - 3 / 2))]
  have harg : 2 + r ≤ Real.exp y := by nlinarith
  have hlog := Real.log_le_log (by positivity : 0 < 2 + r) harg
  rw [Real.log_exp] at hlog
  simpa only [y, Real.sqrt_eq_rpow] using hlog

/-- The exact RG logarithmic-variance input supplies the full moment
predicate of the physical-height-transfer statement, including integrability.
The norm conversion changes only the existential constant. -/
theorem hmsosGffPhysicalTransfer_heightMoment_of_logarithmicVariance
    (L : StationaryErgodicLozengeLaw) (hvar : LogarithmicHeightVarianceInput L) :
    HmsosDiagonalHeightSecondMoment L := by
  obtain ⟨C, C', hC, _, hb, _⟩ := diagonalHeightSecondMoment_of_logarithmicVariance L hvar
  refine ⟨2 * C + 1, by positivity, ?_⟩
  intro t
  refine ⟨hmsosTransfer_coordinateChangeG_square_integrable L t, ?_, ?_⟩
  · have ht : coordinateLength t ≤ 2 * ‖t‖ := by
      rcases t with ⟨x, y⟩
      simp only [coordinateLength, Prod.norm_def, Real.norm_eq_abs]
      nlinarith [le_max_left |x| |y|, le_max_right |x| |y|]
    have hn := norm_nonneg t
    have hlog : Real.log (2 + coordinateLength t) ≤ 2 * Real.log (2 + ‖t‖) := by
      have he : 2 + coordinateLength t ≤ (2 + ‖t‖) ^ (2 : ℕ) := by nlinarith
      have hh := Real.log_le_log (by
        have := hmsosTransfer_coordinateLength_nonneg t
        positivity : 0 < 2 + coordinateLength t) he
      simpa only [Real.log_pow, Nat.cast_ofNat] using hh
    have hlogpos : 0 ≤ Real.log (2 + ‖t‖) := Real.log_nonneg (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hlog hC
    have hbound := hb t
    nlinarith
  · exact mul_le_mul_of_nonneg_left (hmsosTransfer_log_le_sqrt ‖t‖ (norm_nonneg t))
      (by positivity)

end
end TiltedIsing.Impl.Transfer
end

/-!
## Statements for this provider

These are construction or explicitly named conditional helpers, not a
registration of the parent physical-local-limit or physical-GFF theorem.
The docstring immediately above each declaration gives its tex location.

* Reference/family hypotheses: `φ` is the actual ended monotone reference;
  `σ`, `τ`, and admissible marks have their complete source meanings.
* Windows and coordinates: all displayed `A`, `z`, `c`, `k`, and other
  local data are universally quantified exactly in the Lean statement.
* Quotient hypotheses: equality is of a whole common-list class; no mark
  is quotiented or anchored independently of the rest of its list.
* Law hypotheses: each named `...Statement` or variance input is retained
  verbatim. Thresholds and witnesses occur in the displayed order.
* Convergence and physical-law conditions: where present, `hQ`, `hL`,
  Palm, gradient and displacement conditions are explicit. They are not
  silently discharged by a deterministic decoder identity.
* Conclusions: the final type of each displayed declaration is its exact
  proved conclusion. `..._of_...` declarations remain conditional helpers.

### `hmsosTransfer_coordinateChangeG_square_integrable`

```lean
theorem hmsosTransfer_coordinateChangeG_square_integrable
    (L : StationaryErgodicLozengeLaw) (t : DiagonalPoint) :
    Integrable (fun M : PlaneHoneycombMatching =>
      |quantitativeCoordinateChangeG L M t| ^ 2) L.measure
```

### `hmsosGffPhysicalTransfer_heightMoment_of_logarithmicVariance`

```lean
theorem hmsosGffPhysicalTransfer_heightMoment_of_logarithmicVariance
    (L : StationaryErgodicLozengeLaw) (hvar : LogarithmicHeightVarianceInput L) :
    HmsosDiagonalHeightSecondMoment L
```

-/
