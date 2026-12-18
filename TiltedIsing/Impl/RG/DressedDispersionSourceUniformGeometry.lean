-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceLocalGevrey
public import TiltedIsing.Impl.RG.DressedDispersionSourceTaylorBounds

import Mathlib.Tactic

/-!
# Uniform local geometry of the dressed zero pair

This module packages the source-derived common simple-zero neighborhood and torus separation
needed by a shell-family constructor (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- Both moving dressed zeros have a common simple-zero radius and lower-bound constant. -/
theorem DressedDispersionSourceFamilySmall.uniformBothZeroLowerBounds
    (F : DressedDispersionSourceFamilySmall) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ q : ℝ × ℝ,
        q ∈ Metric.ball (0 : ℝ × ℝ) r →
          (c * momentumNorm q ≤
              ‖physicalDressedDispersion
                (dressedDispersionSourceFamilySetup F.toSourceFamily y)
                (physicalDispersionPlusCenter
                  (dressedDispersionSourceFamilySetup F.toSourceFamily y) + q)‖ ∧
            c * momentumNorm q ≤
              ‖physicalDispersionLinearPlus
                (dressedDispersionSourceFamilySetup F.toSourceFamily y) q‖) ∧
          (c * momentumNorm q ≤
              ‖physicalDressedDispersion
                (dressedDispersionSourceFamilySetup F.toSourceFamily y)
                (physicalDispersionMinusCenter
                  (dressedDispersionSourceFamilySetup F.toSourceFamily y) + q)‖ ∧
            c * momentumNorm q ≤
              ‖physicalDispersionLinearMinus
                (dressedDispersionSourceFamilySetup F.toSourceFamily y) q‖) := by
  obtain ⟨rPlus, cPlus, hrPlus, hcPlus, hplus⟩ := F.plus_uniformSimpleZeroLowerBound
  obtain ⟨rMinus, cMinus, hrMinus, hcMinus, hminus⟩ := F.minus_uniformSimpleZeroLowerBound
  let r := min rPlus rMinus
  let c := min cPlus cMinus
  have hr : 0 < r := by dsimp [r]; exact lt_min hrPlus hrMinus
  have hc : 0 < c := by dsimp [c]; exact lt_min hcPlus hcMinus
  refine ⟨r, c, hr, hc, ?_⟩
  intro y q hq
  have hqNorm : dist q (0 : ℝ × ℝ) < min rPlus rMinus := by
    simpa [r, Metric.mem_ball] using hq
  have hqPlus : q ∈ Metric.ball (0 : ℝ × ℝ) rPlus :=
    Metric.mem_ball.mpr (hqNorm.trans_le (min_le_left rPlus rMinus))
  have hqMinus : q ∈ Metric.ball (0 : ℝ × ℝ) rMinus :=
    Metric.mem_ball.mpr (hqNorm.trans_le (min_le_right rPlus rMinus))
  have hn := momentumNorm_nonneg q
  constructor
  · obtain ⟨hD, hL⟩ := hplus y q hqPlus
    constructor
    · exact (mul_le_mul_of_nonneg_right (min_le_left cPlus cMinus) hn).trans hD
    · exact (mul_le_mul_of_nonneg_right (min_le_left cPlus cMinus) hn).trans hL
  · obtain ⟨hD, hL⟩ := hminus y q hqMinus
    constructor
    · exact (mul_le_mul_of_nonneg_right (min_le_right cPlus cMinus) hn).trans hD
    · exact (mul_le_mul_of_nonneg_right (min_le_right cPlus cMinus) hn).trans hL

/-- The two dressed zeros remain uniformly separated on the source parameter ball. The bound is
half the bare torus separation, derived from the chart displacement estimate (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceFamilySmall.uniformZeroSeparation
    (F : DressedDispersionSourceFamilySmall) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar,
        δ ≤ momentumTorusDistance
          (Complex.equivRealProd
            (dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1))
          (Complex.equivRealProd
            (-dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1)) := by
  obtain ⟨hbare, _⟩ := dressedSourceBareZeroSeparation_spec F.source
  refine ⟨dressedSourceBareZeroSeparation F.source / 2, div_pos hbare (by norm_num), ?_⟩
  intro y
  exact dressedDispersionSourceFamilySmall_zeroSeparation F y

/-!
## Common simple-zero neighborhood

Verbatim Lean statement:

```lean
theorem DressedDispersionSourceFamilySmall.uniformBothZeroLowerBounds
    (F : DressedDispersionSourceFamilySmall) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ q : ℝ × ℝ,
        q ∈ Metric.ball (0 : ℝ × ℝ) r →
          (c * momentumNorm q ≤ ‖D_y(p⁺(y)+q)‖ ∧ c * momentumNorm q ≤ ‖L_{y,+}(q)‖) ∧
          (c * momentumNorm q ≤ ‖D_y(p⁻(y)+q)‖ ∧ c * momentumNorm q ≤ ‖L_{y,-}(q)‖)
```

* The source parameter ball `y` is the quantifier from §5.4.3 [`sec:physical-matching`].
* The common radius and positive constant are the existential `r,c`; they are the minima of the
  plus and minus bounds derived from the common Taylor estimate and chart lower bound
  (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
* The plus center and differential are `physicalDispersionPlusCenter` and
  `physicalDispersionLinearPlus` (§5.4.3 [`sec:physical-matching`]).
* The minus center and differential are `physicalDispersionMinusCenter` and
  `physicalDispersionLinearMinus` (§5.4.3 [`sec:physical-matching`]); conjugation transports the same lower bound.

## Common zero separation

Verbatim Lean statement:

```lean
theorem DressedDispersionSourceFamilySmall.uniformZeroSeparation
    (F : DressedDispersionSourceFamilySmall) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar,
        δ ≤ momentumTorusDistance (p⁺(y)) (p⁻(y))
```

* The paired moving zeros are the chart branch and its negative (§5.4.3 [`sec:physical-matching`]).
* The lower bound is half the source's bare torus separation, from the point-displacement estimate
  (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

end TiltedIsing.Impl.RG

