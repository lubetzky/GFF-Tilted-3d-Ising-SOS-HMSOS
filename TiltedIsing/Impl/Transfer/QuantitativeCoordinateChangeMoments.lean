-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChange

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Logarithmic input for the coordinate-change height moment

The helper input below is exactly the uniform-O(1) lattice variance display
eq. (5.81) [`eq:logarithmic-height-variance`].
That display is folded into `cor:height-covariance-limit`, so it is kept explicit
as a helper hypothesis here.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge

/-- The second moment of the centered coordinate-change height in the
stationary diagonal law. -/
noncomputable def coordinateChangeGSecondMoment
    (L : StationaryErgodicLozengeLaw) (t : DiagonalPoint) : ℝ :=
  ∫ M, |quantitativeCoordinateChangeG L M t| ^ 2 ∂L.measure

/-- An expanded Lean form of the moment hypothesis of Proposition 6.6 [`prop:physical-height-transfer`],
§6.1 [`sec:quantitative-coordinate-change`]. The paper assumes `E|g(x)|² ≤ C log(2+|x|)` at lattice
vertices, and its proof extends the bound between lattice vertices by affine interpolation and
convexity. This condition imposes the logarithmic upper bound (and its square-root consequence) at
every real diagonal point, with integrability. It is the bound used by the coordinate-change
proposition; it does not encode the two-sided asymptotic in eq. (5.81) [`eq:logarithmic-height-variance`]. -/
def HmsosDiagonalHeightSecondMoment (L : StationaryErgodicLozengeLaw) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : DiagonalPoint,
    Integrable (fun M => |quantitativeCoordinateChangeG L M t| ^ 2) L.measure ∧
    coordinateChangeGSecondMoment L t ≤ C * Real.log (2 + ‖t‖) ∧
    C * Real.log (2 + ‖t‖) ≤ C * (1 + ‖t‖) ^ (1 / 2 : ℝ)

/-- The source's exact lattice logarithmic variance assertion. `aStar` is
`a_*`, `detAD` is `|det A_D|`, and `inverseTranspose` represents
`A_D^{-T}`. The uniform additive error is the source's `O(1)` term
(eq. (5.81) [`eq:logarithmic-height-variance`]). -/
def LogarithmicHeightVarianceInput (L : StationaryErgodicLozengeLaw) : Prop :=
  ∃ (aStar detAD : ℝ) (inverseTranspose : DiagonalPoint ≃L[ℝ] DiagonalPoint)
    (B : ℝ),
      0 < aStar ∧ 0 < detAD ∧ 0 ≤ B ∧
      ∀ x : HexCoord,
        |coordinateChangeGSecondMoment L (diagonalPointOfHexCoord x) -
          aStar / (Real.pi * detAD) *
            Real.log (2 + ‖inverseTranspose (diagonalPointOfHexCoord x)‖)| ≤ B

private theorem coordinateLength_nonneg (t : DiagonalPoint) :
    0 ≤ coordinateLength t := by
  unfold coordinateLength
  positivity

private theorem diagonalPoint_norm_le_coordinateLength (t : DiagonalPoint) :
    ‖t‖ ≤ coordinateLength t := by
  rcases t with ⟨x, y⟩
  simp only [coordinateLength, Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (abs_nonneg y))
    (le_add_of_nonneg_left (abs_nonneg x))

/-- The exact logarithmic variance display implies its coarser `C log(2+|x|)`
bound on lattice vertices. This is the lattice part of the proof of
Proposition 6.6 [`prop:physical-height-transfer`], using only finite-dimensional boundedness
of the fixed map `A_D^{-T}`. -/
theorem coordinateChangeGSecondMoment_lattice_log_bound
    (L : StationaryErgodicLozengeLaw)
    (hvar : LogarithmicHeightVarianceInput L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : HexCoord,
      coordinateChangeGSecondMoment L (diagonalPointOfHexCoord x) ≤
        C * Real.log (2 + coordinateLength (diagonalPointOfHexCoord x)) := by
  rcases hvar with ⟨aStar, detAD, T, B, ha, hdet, hB, hvariance⟩
  let CT : ℝ := ‖(T : DiagonalPoint →L[ℝ] DiagonalPoint)‖
  let K : ℝ := 2 + CT
  have hCT : 0 ≤ CT := norm_nonneg _
  have hK : 2 ≤ K := by dsimp [K]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := aStar / (Real.pi * detAD)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hcK : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  have hcoef : 0 ≤ Real.log K / Real.log 2 := div_nonneg hcK hlog2.le
  refine ⟨c * (1 + Real.log K / Real.log 2) +
      B / Real.log 2, ?_, ?_⟩
  · positivity
  · intro x
    have hxnorm := diagonalPoint_norm_le_coordinateLength
      (diagonalPointOfHexCoord x)
    have hxlen := coordinateLength_nonneg (diagonalPointOfHexCoord x)
    have hT : ‖T (diagonalPointOfHexCoord x)‖ ≤
        CT * ‖diagonalPointOfHexCoord x‖ := T.toContinuousLinearMap.le_opNorm _
    have harg : 2 + ‖T (diagonalPointOfHexCoord x)‖ ≤
        K * (2 + coordinateLength (diagonalPointOfHexCoord x)) := by
      dsimp [K, CT]
      nlinarith [mul_nonneg (norm_nonneg (T : DiagonalPoint →L[ℝ] DiagonalPoint)) hxlen]
    have hlogarg : 0 < 2 + ‖T (diagonalPointOfHexCoord x)‖ := by positivity
    have hlogrhs : 0 < K * (2 + coordinateLength (diagonalPointOfHexCoord x)) := by
      positivity
    have hlogle := Real.log_le_log hlogarg harg
    rw [Real.log_mul (by linarith : K ≠ 0)
      (by positivity : 2 + coordinateLength (diagonalPointOfHexCoord x) ≠ 0)] at hlogle
    have hsmall : Real.log 2 ≤ Real.log
        (2 + coordinateLength (diagonalPointOfHexCoord x)) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hlogKsmall : Real.log K ≤
        (Real.log K / Real.log 2) *
          Real.log (2 + coordinateLength (diagonalPointOfHexCoord x)) := by
      calc
        Real.log K = (Real.log K / Real.log 2) * Real.log 2 := by
          field_simp [ne_of_gt hlog2]
        _ ≤ (Real.log K / Real.log 2) *
            Real.log (2 + coordinateLength (diagonalPointOfHexCoord x)) :=
          mul_le_mul_of_nonneg_left hsmall hcoef
    have hlogT : Real.log (2 + ‖T (diagonalPointOfHexCoord x)‖) ≤
        (1 + Real.log K / Real.log 2) *
          Real.log (2 + coordinateLength (diagonalPointOfHexCoord x)) := by
      nlinarith
    have hsource := hvariance x
    have hmoment : coordinateChangeGSecondMoment L
        (diagonalPointOfHexCoord x) ≤
        c * Real.log (2 + ‖T (diagonalPointOfHexCoord x)‖) + B := by
      dsimp [c] at hsource ⊢
      have := abs_le.mp hsource
      linarith
    have hbound : B ≤ B / Real.log 2 *
        Real.log (2 + coordinateLength (diagonalPointOfHexCoord x)) := by
      calc
        B = B / Real.log 2 * Real.log 2 := by
          field_simp [ne_of_gt hlog2]
        _ ≤ B / Real.log 2 *
            Real.log (2 + coordinateLength (diagonalPointOfHexCoord x)) :=
          mul_le_mul_of_nonneg_left hsmall (div_nonneg hB hlog2.le)
    calc
      coordinateChangeGSecondMoment L (diagonalPointOfHexCoord x)
          ≤ c * Real.log (2 + ‖T (diagonalPointOfHexCoord x)‖) + B := hmoment
      _ ≤ c * ((1 + Real.log K / Real.log 2) *
            Real.log (2 + coordinateLength (diagonalPointOfHexCoord x))) +
            B / Real.log 2 * Real.log (2 + coordinateLength (diagonalPointOfHexCoord x)) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hlogT hc.le) hbound
      _ = (c * (1 + Real.log K / Real.log 2) + B / Real.log 2) *
            Real.log (2 + coordinateLength (diagonalPointOfHexCoord x)) := by ring

/-! ### Statement — logarithmic-variance helper

The helper hypothesis is `LogarithmicHeightVarianceInput L`, verbatim:

```lean
∃ (aStar detAD : ℝ) (inverseTranspose : DiagonalPoint ≃L[ℝ] DiagonalPoint)
  (B : ℝ),
    0 < aStar ∧ 0 < detAD ∧ 0 ≤ B ∧
    ∀ x : HexCoord,
      |coordinateChangeGSecondMoment L (diagonalPointOfHexCoord x) -
        aStar / (Real.pi * detAD) *
          Real.log (2 + ‖inverseTranspose (diagonalPointOfHexCoord x)‖)| ≤ B
```

- `a_*`, `|det A_D|`, and `A_D^{-T}` in the tex display at eq. (5.81) [`eq:logarithmic-height-variance`] are the existential data `aStar`, `detAD`, and `inverseTranspose`.
- `x ∈ ℤ²` is `x : HexCoord`; its embedded point is `diagonalPointOfHexCoord x`.
- The uniform `O(1)` remainder is the single `B`, chosen before `x`.

The compiled consequence `coordinateChangeGSecondMoment_lattice_log_bound` is a helper toward
the proof of Proposition 6.6 [`prop:physical-height-transfer`], not that node declaration: it proves the lattice logarithmic
upper bound from this exact display. -/

end TiltedIsing.Impl.Transfer

end
