-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowFixedDispersionStatement
public import TiltedIsing.Impl.RG.DressedDispersionContinuity

/-! # Tuned critical data in the moving family, Lemma 5.28 [`lem:critical-data-moving-dispersion`] -/

public section
namespace TiltedIsing.Impl.RG

/-- The tuned-data statement with the moving first-integration outputs
as arguments. The quadratic history uses both Fermi charts. The incoming
quartic and remainder are extracted from the same first-step kernel. -/
@[expose] noncomputable def CriticalDataMovingDispersionStatement
    (s₀ b ε : ℝ)
    (outer : DressedSourceParameter s₀ b → AdaptedInfraredCutoffData)
    (U : (β : ℝ) → (y : DressedSourceParameter s₀ b) → JetKernel (outer y).shell.p)
    (d : ℝ → ℝ) : Prop :=
  ∃ β₀ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ β ≥ β₀,
    ∃ x : DressedSourceParameter s₀ b → SourceCriticalCoordinates,
      (∀ y,
        let D := criticalHalfCutoff (outer y)
        let t := ((U β y).localReadout (infraredScale D.shell 0)).quartic.re
        let V := U β y
        let B := sourceSampledCausalCriticalBeta (outer y) V
        ‖x y‖ ≤ c * ε ∧
        SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t (x y)) ∧
        SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t (x y)) ∧
        (∀ x', ‖x'‖ ≤ c * ε →
          SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x') →
          SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x') → x' = x y) ∧
        ∀ j, ‖criticalHistoryQuadratic (x y) j‖ +
          |criticalHistoryIncrement (x y).2.2 j| ≤ C * d β * criticalTailRatio ^ j) ∧
      (∀ j, Continuous (fun y => criticalHistoryQuadratic (x y) j) ∧
        Continuous (fun y => criticalHistoryIncrement (x y).2.2 j)) ∧
      Continuous (fun y =>
        let D := criticalHalfCutoff (outer y)
        let t := ((U β y).localReadout (infraredScale D.shell 0)).quartic.re
        criticalHistoryQuarticLimit t (x y).2.2)

end TiltedIsing.Impl.RG

/-!
## Statement

```lean
@[expose] noncomputable def CriticalDataMovingDispersionStatement
    (s₀ b ε : ℝ)
    (outer : DressedSourceParameter s₀ b → AdaptedInfraredCutoffData)
    (U : (β : ℝ) → (y : DressedSourceParameter s₀ b) → JetKernel (outer y).shell.p)
    (d : ℝ → ℝ) : Prop :=
  ∃ β₀ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ β ≥ β₀,
    ∃ x : DressedSourceParameter s₀ b → SourceCriticalCoordinates,
      (∀ y,
        let D := criticalHalfCutoff (outer y)
        let t := ((U β y).localReadout (infraredScale D.shell 0)).quartic.re
        let V := U β y
        let B := sourceSampledCausalCriticalBeta (outer y) V
        ‖x y‖ ≤ c * ε ∧
        SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t (x y)) ∧
        SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t (x y)) ∧
        (∀ x', ‖x'‖ ≤ c * ε →
          SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x') →
          SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x') → x' = x y) ∧
        ∀ j, ‖criticalHistoryQuadratic (x y) j‖ +
          |criticalHistoryIncrement (x y).2.2 j| ≤ C * d β * criticalTailRatio ^ j) ∧
      (∀ j, Continuous (fun y => criticalHistoryQuadratic (x y) j) ∧
        Continuous (fun y => criticalHistoryIncrement (x y).2.2 j)) ∧
      Continuous (fun y =>
        let D := criticalHalfCutoff (outer y)
        let t := ((U β y).localReadout (infraredScale D.shell 0)).quartic.re
        criticalHistoryQuarticLimit t (x y).2.2)
```

* Lemma 5.28 [`lem:critical-data-moving-dispersion`]: `outer y` is the moving cutoff and `U β y`
  is its first-integration output. `t` and `V` are the actual
  localized quartic and complementary remainder of that output.
* Lemma 5.28 [`lem:critical-data-moving-dispersion`]: the same positive history-radius coefficient and
  estimate constant serve the entire closed parameter ball. The forward
  equation is the causal source recursion and its solution is unique
  in the real history ball.
* eq. (5.26) [`eq:moving-critical-data-size`]: the estimate bounds the two original coordinates,
  quadratic jet and quartic increment, in their scale-dependent units.
* Lemma 5.28 [`lem:critical-data-moving-dispersion`]: continuity is coordinatewise on the closed chart.
  The quartic limit includes the incoming coefficient, which varies
  with `y`, as well as the convergent sum of the increments.

The data arguments must be instantiated with the corresponding source
outputs of the moving first integration when this Prop is consumed.
-/
