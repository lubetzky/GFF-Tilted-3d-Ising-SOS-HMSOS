-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointMoments
import Mathlib.Tactic

/-! # Fixed degree reserve for the initial endpoint norm

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The degree weight can be chosen before the spatial
scale: for scales at most one, the entire unfavorable scale factor
is bounded by `s₀⁻²`, independently of degree. The factor per field
accounts for flavor and any further fixed exponential combinatorial cost.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The engineering scale factor has a degree-independent upper bound.
The scale can therefore be chosen after the fixed degree reserve. -/
theorem initialEndpoint_engineeringWeight_le (n : ℕ) (s : ℝ)
    (hs : 0 < s) (hs₁ : s ≤ 1) :
    Real.rpow s ((n : ℝ) / 2 - 2) ≤ (s ^ 2)⁻¹ := by
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_sub hs, Real.rpow_ofNat]
  exact (div_le_iff₀ (sq_pos_of_pos hs)).mpr (by
    simpa only [inv_mul_cancel₀ (ne_of_gt (sq_pos_of_pos hs))] using
      Real.rpow_le_one hs.le hs₁ (by positivity : 0 ≤ (n : ℝ) / 2))

/-- A fixed per-field cost is absorbed by an exponential support weight
chosen independently of the infrared scale and temperature. -/
theorem initialEndpoint_degreeWeight_le (ε : ConditionalRGDegreeParameter)
    (n : ℕ) (s A : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) (hA : 0 ≤ A) :
    Real.rpow ε.val (-(n : ℝ)) *
        Real.rpow s ((n : ℝ) / 2 - 2) * A ^ n ≤
      (s ^ 2)⁻¹ * (A / ε.val) ^ n := by
  have he : Real.rpow ε.val (-(n : ℝ)) = (ε.val ^ n)⁻¹ := by
    simp only [Real.rpow_eq_pow]
    rw [Real.rpow_neg ε.property.1.le, Real.rpow_natCast]
  rw [he, div_pow]
  calc
    _ ≤ (ε.val ^ n)⁻¹ * (s ^ 2)⁻¹ * A ^ n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (initialEndpoint_engineeringWeight_le n s hs hs₁)
          (inv_nonneg.mpr (pow_nonneg ε.property.1.le n))) (pow_nonneg hA n)
    _ = _ := by ring

end TiltedIsing.Impl.RG

/-!
## Statement — internal EndpointDegree helpers

These declarations are internal proof ingredients for the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. They are not the endpoint-verification source node.

Verbatim statements:

```lean
theorem initialEndpoint_engineeringWeight_le (n : ℕ) (s : ℝ)
    (hs : 0 < s) (hs₁ : s ≤ 1) :
    Real.rpow s ((n : ℝ) / 2 - 2) ≤ (s ^ 2)⁻¹

theorem initialEndpoint_degreeWeight_le (ε : ConditionalRGDegreeParameter)
    (n : ℕ) (s A : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) (hA : 0 ≤ A) :
    Real.rpow ε.val (-(n : ℝ)) *
        Real.rpow s ((n : ℝ) / 2 - 2) * A ^ n ≤
      (s ^ 2)⁻¹ * (A / ε.val) ^ n
```

- ε has exactly `0 < ε < 1`; the scale regime is `0 < s ≤ 1`.
- A is any fixed nonnegative cost per field.
- The exponential degree reserve is chosen before s and β; the remaining s⁻² is degree independent.
-/
