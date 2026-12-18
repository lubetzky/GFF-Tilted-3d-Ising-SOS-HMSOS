-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointDegree
import Mathlib.Tactic

/-! # Quantitative spatial reserve for the initial norm

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. These numerical estimates retain a strictly positive
exponential reserve while paying the diameter's second moment. The tree
and diameter comparisons are stated explicitly in the helper; they are
not hypotheses of an endpoint-verification node.
-/

public section
namespace TiltedIsing.Impl.RG

/-- Explicit cost of the diameter moment at an arbitrary unused
stretched-exponential rate. -/
theorem initialEndpoint_diameterMoment (η t : ℝ) (hη : 0 < η) (ht : 0 ≤ t) :
    (1 + t ^ 2) ^ 2 ≤
      (1 + 4 / η ^ 2 + 24 / η ^ 4) * Real.exp (η * t) := by
  have h₂ := initialEndpoint_polynomialMoment 2 η t hη ht
  have h₄ := initialEndpoint_polynomialMoment 4 η t hη ht
  have h₀ : 1 ≤ Real.exp (η * t) := Real.one_le_exp (mul_nonneg hη.le ht)
  norm_num at h₂ h₄
  calc
    (1 + t ^ 2) ^ 2 = 1 + 2 * t ^ 2 + t ^ 4 := by ring
    _ ≤ Real.exp (η * t) + 2 * (2 / η ^ 2 * Real.exp (η * t)) +
        24 / η ^ 4 * Real.exp (η * t) :=
      add_le_add (add_le_add h₀ (mul_le_mul_of_nonneg_left h₂ (by norm_num))) h₄
    _ = _ := by ring

/-- After comparing the two tree metrics, the strict exponent margin
pays the entire squared diameter moment with a constant fixed before β.
This helper keeps the metric comparisons visible. -/
theorem initialEndpoint_spatialWeight_le
    (s κ a η t diameter scaledTree : ℝ)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hκ : 0 ≤ κ) (hη : 0 < η)
    (ht : 0 ≤ t) (hd : 0 ≤ diameter) (hd₂ : diameter ≤ t ^ 2)
    (htree : scaledTree ≤ Real.sqrt s * t)
    (hmargin : 2 * κ * Real.sqrt s + η ≤ a) :
    (1 + s * diameter) ^ 2 * Real.exp (2 * κ * scaledTree) ≤
      (1 + 4 / η ^ 2 + 24 / η ^ 4) * Real.exp (a * t) := by
  have hpoly : (1 + s * diameter) ^ 2 ≤ (1 + t ^ 2) ^ 2 := by
    have hsd : s * diameter ≤ diameter := mul_le_of_le_one_left hd hs₁
    nlinarith [mul_nonneg hs hd, sq_nonneg t]
  have he : Real.exp (2 * κ * scaledTree) ≤
      Real.exp (2 * κ * Real.sqrt s * t) :=
    Real.exp_le_exp.mpr (by nlinarith [htree])
  have hC : 0 ≤ 1 + 4 / η ^ 2 + 24 / η ^ 4 := by positivity
  calc
    _ ≤ (1 + t ^ 2) ^ 2 * Real.exp (2 * κ * Real.sqrt s * t) :=
      mul_le_mul hpoly he (Real.exp_pos _).le (sq_nonneg _)
    _ ≤ ((1 + 4 / η ^ 2 + 24 / η ^ 4) * Real.exp (η * t)) *
        Real.exp (2 * κ * Real.sqrt s * t) :=
      mul_le_mul_of_nonneg_right (initialEndpoint_diameterMoment η t hη ht)
        (Real.exp_pos _).le
    _ = (1 + 4 / η ^ 2 + 24 / η ^ 4) *
        Real.exp ((2 * κ * Real.sqrt s + η) * t) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hmargin ht)) hC

end TiltedIsing.Impl.RG

/-!
## Statement — internal EndpointWeights helpers

These declarations are internal proof ingredients for the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. They are not the endpoint-verification source node.

Verbatim statements:

```lean
theorem initialEndpoint_diameterMoment (η t : ℝ) (hη : 0 < η) (ht : 0 ≤ t) :
    (1 + t ^ 2) ^ 2 ≤
      (1 + 4 / η ^ 2 + 24 / η ^ 4) * Real.exp (η * t)

theorem initialEndpoint_spatialWeight_le
    (s κ a η t diameter scaledTree : ℝ)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hκ : 0 ≤ κ) (hη : 0 < η)
    (ht : 0 ≤ t) (hd : 0 ≤ diameter) (hd₂ : diameter ≤ t ^ 2)
    (htree : scaledTree ≤ Real.sqrt s * t)
    (hmargin : 2 * κ * Real.sqrt s + η ≤ a) :
    (1 + s * diameter) ^ 2 * Real.exp (2 * κ * scaledTree) ≤
      (1 + 4 / η ^ 2 + 24 / η ^ 4) * Real.exp (a * t)
```

- η is a strictly positive unused exponential rate.
- t is a nonnegative original tree length, fixed before β.
- The metric comparisons are helper premises here; they are proved for the source metrics in EndpointGeometry and EndpointDiameter.
- The conclusion pays the entire squared diameter moment while retaining the original exponent a.
-/
