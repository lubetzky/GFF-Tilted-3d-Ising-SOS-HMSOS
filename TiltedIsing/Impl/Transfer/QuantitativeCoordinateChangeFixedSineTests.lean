-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeRectangleModes
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeMollifiedTests

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Fixed integral-zero tests

The mode coordinates for the Palm finite-vector theorem are the fixed, zero-extended Dirichlet
sine modes on a rectangle. Subtracting each mode's mean times the same fixed unit-integral bump
makes each test integral zero without changing its scale or making it depend on `k`
(§6.1 [`sec:quantitative-coordinate-change`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl
open TiltedIsing.Impl.Lozenge
open scoped NNReal

/-- The integral of the zero-extended Dirichlet product-sine mode. -/
noncomputable def coordinateChangeRectangleZeroSineModeIntegral
    (U : CorrectionRectangle) (j : ℕ × ℕ) : ℝ :=
  ∫ x, coordinateChangeRectangleZeroSineMode U j x ∂volume

/-- A fixed sine mode with its mean removed using the common unit-integral bump. -/
noncomputable def coordinateChangeRectangleMeanZeroSineMode
    (U : CorrectionRectangle) (j : ℕ × ℕ) : DiagonalPoint → ℝ :=
  fun x => coordinateChangeRectangleZeroSineMode U j x -
    coordinateChangeRectangleZeroSineModeIntegral U j * coordinateChangeFixedUnitIntegralBump x

/-- The fixed bump's selected Lipschitz constant. -/
noncomputable def coordinateChangeFixedUnitIntegralBumpLipschitzConstant : ℝ≥0 :=
  (coordinateChangeFixedUnitIntegralBump_properties).2.2.2.choose

/-- The selected Lipschitz bound is valid for the common unit-integral bump. -/
theorem coordinateChangeFixedUnitIntegralBump_lipschitz :
    LipschitzWith coordinateChangeFixedUnitIntegralBumpLipschitzConstant
      coordinateChangeFixedUnitIntegralBump :=
  (coordinateChangeFixedUnitIntegralBump_properties).2.2.2.choose_spec

/-- The fixed sine mode is continuous, compactly supported, and integrable. -/
theorem coordinateChangeRectangleZeroSineMode_integrable
    (U : CorrectionRectangle) (j : ℕ × ℕ) :
    Integrable (coordinateChangeRectangleZeroSineMode U j) volume := by
  obtain ⟨hcont, hcompact⟩ :=
    coordinateChangeRectangleZeroSineMode_continuous_hasCompactSupport U j
  exact hcont.integrable_of_hasCompactSupport hcompact

/-- The common fixed bump is integrable and has integral one. -/
theorem coordinateChangeFixedUnitIntegralBump_integrable :
    Integrable coordinateChangeFixedUnitIntegralBump volume := by
  obtain ⟨hcont, hcompact, _, _⟩ := coordinateChangeFixedUnitIntegralBump_properties
  exact hcont.continuous.integrable_of_hasCompactSupport hcompact

/-- The mean-corrected fixed sine test is integral zero. -/
theorem coordinateChangeRectangleMeanZeroSineMode_integral
    (U : CorrectionRectangle) (j : ℕ × ℕ) :
    ∫ x, coordinateChangeRectangleMeanZeroSineMode U j x ∂volume = 0 := by
  let μ := coordinateChangeRectangleZeroSineModeIntegral U j
  have hmode := coordinateChangeRectangleZeroSineMode_integrable U j
  have hbump := coordinateChangeFixedUnitIntegralBump_integrable
  unfold coordinateChangeRectangleMeanZeroSineMode
  rw [integral_sub hmode
    (hbump.const_mul (coordinateChangeRectangleZeroSineModeIntegral U j)),
    integral_const_mul]
  rw [(coordinateChangeFixedUnitIntegralBump_properties).2.2.1]
  simp [coordinateChangeRectangleZeroSineModeIntegral]

/-- The integral of each zero-extended sine mode is bounded uniformly in its frequency by its
rectangle amplitude times the rectangle area. -/
theorem coordinateChangeRectangleZeroSineModeIntegral_abs_le
    (U : CorrectionRectangle) (j : ℕ × ℕ) :
    |coordinateChangeRectangleZeroSineModeIntegral U j| ≤
      (Real.sqrt (2 / (U.upper.1 - U.lower.1)) *
        Real.sqrt (2 / (U.upper.2 - U.lower.2))) * U.measure.real Set.univ := by
  have hmodeBound : ∀ᵐ x ∂U.measure,
      ‖U.sineMode j x‖ ≤
        Real.sqrt (2 / (U.upper.1 - U.lower.1)) *
          Real.sqrt (2 / (U.upper.2 - U.lower.2)) := by
    exact Filter.Eventually.of_forall fun x => by
      exact U.sineMode_bound j x
  have hint := norm_integral_le_of_norm_le_const hmodeBound
  have hconvert : coordinateChangeRectangleZeroSineModeIntegral U j =
      ∫ x, U.sineMode j x ∂U.measure := by
    unfold coordinateChangeRectangleZeroSineModeIntegral
    rw [show coordinateChangeRectangleZeroSineMode U j =
        U.window.indicator (U.sineMode j) from
          funext (coordinateChangeRectangleZeroSineMode_eq_indicator U j)]
    rw [integral_indicator U.measurableSet_window]
    rfl
  rw [← hconvert, Real.norm_eq_abs] at hint
  exact hint

/-- The Lipschitz constant for a fixed mean-corrected sine mode. -/
noncomputable def coordinateChangeRectangleMeanZeroSineModeLipschitzConstant
    (U : CorrectionRectangle) (j : ℕ × ℕ) : ℝ≥0 :=
  Real.toNNReal (coordinateChangeRectangleSineC1Constant U *
      Real.sqrt (U.eigenvalue j) +
    |coordinateChangeRectangleZeroSineModeIntegral U j| *
      (coordinateChangeFixedUnitIntegralBumpLipschitzConstant : ℝ))

/-- A fixed coefficient bound for the normalized sine modes, including the common bump correction.
The strictly positive first eigenvalue absorbs the frequency-independent mean term. -/
noncomputable def coordinateChangeRectangleMeanZeroSineScaleConstant
    (U : CorrectionRectangle) : ℝ :=
  coordinateChangeRectangleSineC1Constant U +
    ((Real.sqrt (2 / (U.upper.1 - U.lower.1)) *
        Real.sqrt (2 / (U.upper.2 - U.lower.2))) * U.measure.real Set.univ *
      (coordinateChangeFixedUnitIntegralBumpLipschitzConstant : ℝ)) /
      Real.sqrt (U.eigenvalue (0, 0))

/-- The actual Lipschitz scale of the mean-corrected `j`-th mode is bounded by a rectangle
constant times `sqrt(λ_j)`. -/
theorem coordinateChangeRectangleMeanZeroSineMode_lipschitzConstant_le
    (U : CorrectionRectangle) (j : ℕ × ℕ) :
    (coordinateChangeRectangleMeanZeroSineModeLipschitzConstant U j : ℝ) ≤
      coordinateChangeRectangleMeanZeroSineScaleConstant U *
        Real.sqrt (U.eigenvalue j) := by
  let lambdaZero := U.eigenvalue (0, 0)
  let A := Real.sqrt (2 / (U.upper.1 - U.lower.1)) *
    Real.sqrt (2 / (U.upper.2 - U.lower.2))
  let B : ℝ := coordinateChangeFixedUnitIntegralBumpLipschitzConstant
  have hlambdaZero : 0 < lambdaZero := U.eigenvalue_pos (0, 0)
  have hrootZero : 0 < Real.sqrt lambdaZero := Real.sqrt_pos.2 hlambdaZero
  have hwidth₁ : 0 < U.upper.1 - U.lower.1 := sub_pos.mpr U.width_pos
  have hwidth₂ : 0 < U.upper.2 - U.lower.2 := sub_pos.mpr U.height_pos
  have hfreq₁ : Real.pi / (U.upper.1 - U.lower.1) ≤
      Real.pi * (j.1 + 1) / (U.upper.1 - U.lower.1) := by
    apply (div_le_div_iff_of_pos_right hwidth₁).2
    have hnat : (1 : ℝ) ≤ (j.1 : ℝ) + 1 := by
      exact_mod_cast (Nat.le_add_left 1 j.1)
    nlinarith [Real.pi_pos]
  have hfreq₂ : Real.pi / (U.upper.2 - U.lower.2) ≤
      Real.pi * (j.2 + 1) / (U.upper.2 - U.lower.2) := by
    apply (div_le_div_iff_of_pos_right hwidth₂).2
    have hnat : (1 : ℝ) ≤ (j.2 : ℝ) + 1 := by
      exact_mod_cast (Nat.le_add_left 1 j.2)
    nlinarith [Real.pi_pos]
  have hfreq₁sq :
      (Real.pi / (U.upper.1 - U.lower.1)) ^ 2 ≤
        (Real.pi * (j.1 + 1) / (U.upper.1 - U.lower.1)) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 hfreq₁
  have hfreq₂sq :
      (Real.pi / (U.upper.2 - U.lower.2)) ^ 2 ≤
        (Real.pi * (j.2 + 1) / (U.upper.2 - U.lower.2)) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 hfreq₂
  have hlambdaMono : lambdaZero ≤ U.eigenvalue j := by
    dsimp [lambdaZero, CorrectionRectangle.eigenvalue]
    norm_num
    exact add_le_add hfreq₁sq hfreq₂sq
  have hrootmono : Real.sqrt lambdaZero ≤ Real.sqrt (U.eigenvalue j) :=
    Real.sqrt_le_sqrt hlambdaMono
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hI := coordinateChangeRectangleZeroSineModeIntegral_abs_le U j
  have hI' :
      |coordinateChangeRectangleZeroSineModeIntegral U j| ≤
        (A * U.measure.real Set.univ) := by
    simpa [A, mul_assoc] using hI
  have hmean :
      |coordinateChangeRectangleZeroSineModeIntegral U j| * B ≤
        ((A * U.measure.real Set.univ * B) / Real.sqrt lambdaZero) *
          Real.sqrt (U.eigenvalue j) := by
    have hbase : 0 ≤ A * U.measure.real Set.univ * B := by positivity
    have hratio : 1 ≤ Real.sqrt (U.eigenvalue j) / Real.sqrt lambdaZero := by
      apply (le_div_iff₀ hrootZero).2
      simpa using hrootmono
    calc
      _ ≤ (A * U.measure.real Set.univ) * B := by
        exact mul_le_mul_of_nonneg_right hI' hB
      _ = A * U.measure.real Set.univ * B := by ring
      _ ≤ (A * U.measure.real Set.univ * B) *
          (Real.sqrt (U.eigenvalue j) / Real.sqrt lambdaZero) := by
        calc
          _ = (A * U.measure.real Set.univ * B) * 1 := by ring
          _ ≤ (A * U.measure.real Set.univ * B) *
              (Real.sqrt (U.eigenvalue j) / Real.sqrt lambdaZero) :=
            mul_le_mul_of_nonneg_left hratio hbase
      _ = ((A * U.measure.real Set.univ * B) / Real.sqrt lambdaZero) *
          Real.sqrt (U.eigenvalue j) := by
        field_simp [ne_of_gt hrootZero]
  have hC1 : 0 ≤ coordinateChangeRectangleSineC1Constant U := by
    dsimp [coordinateChangeRectangleSineC1Constant]
    positivity
  have htotal : 0 ≤ coordinateChangeRectangleSineC1Constant U *
      Real.sqrt (U.eigenvalue j) +
        |coordinateChangeRectangleZeroSineModeIntegral U j| * B := by
    exact add_nonneg (mul_nonneg hC1 (Real.sqrt_nonneg _))
      (mul_nonneg (abs_nonneg _) hB)
  have hcast :
      (coordinateChangeRectangleMeanZeroSineModeLipschitzConstant U j : ℝ) =
        coordinateChangeRectangleSineC1Constant U * Real.sqrt (U.eigenvalue j) +
          |coordinateChangeRectangleZeroSineModeIntegral U j| * B := by
    rw [coordinateChangeRectangleMeanZeroSineModeLipschitzConstant,
      Real.toNNReal_of_nonneg htotal]
    rfl
  rw [hcast]
  dsimp [coordinateChangeRectangleMeanZeroSineScaleConstant, A, B]
  rw [add_mul]
  calc
    _ = |coordinateChangeRectangleZeroSineModeIntegral U j| *
        (coordinateChangeFixedUnitIntegralBumpLipschitzConstant : ℝ) +
          coordinateChangeRectangleSineC1Constant U * Real.sqrt (U.eigenvalue j) := by ring
    _ ≤ ((Real.sqrt (2 / (U.upper.1 - U.lower.1)) *
        Real.sqrt (2 / (U.upper.2 - U.lower.2))) * U.measure.real Set.univ *
        (coordinateChangeFixedUnitIntegralBumpLipschitzConstant : ℝ) /
          Real.sqrt (U.eigenvalue (0, 0))) * Real.sqrt (U.eigenvalue j) +
        coordinateChangeRectangleSineC1Constant U * Real.sqrt (U.eigenvalue j) := by
      simpa [A, B, lambdaZero, mul_assoc] using
        add_le_add_right hmean
          (coordinateChangeRectangleSineC1Constant U * Real.sqrt (U.eigenvalue j))
    _ = _ := by ring

/-- Every fixed mean-corrected test is globally Lipschitz. Its scale is independent of the
rescaling parameter `k`. -/
theorem coordinateChangeRectangleMeanZeroSineMode_lipschitz
    (U : CorrectionRectangle) (j : ℕ × ℕ) :
    LipschitzWith (coordinateChangeRectangleMeanZeroSineModeLipschitzConstant U j)
      (coordinateChangeRectangleMeanZeroSineMode U j) := by
  let Lmode := Real.toNNReal (coordinateChangeRectangleSineC1Constant U *
    Real.sqrt (U.eigenvalue j))
  let Lbump := coordinateChangeFixedUnitIntegralBumpLipschitzConstant
  let μ := coordinateChangeRectangleZeroSineModeIntegral U j
  let Ctotal := coordinateChangeRectangleSineC1Constant U *
      Real.sqrt (U.eigenvalue j) + |μ| * (Lbump : ℝ)
  have hC1 : 0 ≤ coordinateChangeRectangleSineC1Constant U := by
    dsimp [coordinateChangeRectangleSineC1Constant]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (add_nonneg (div_nonneg (sub_nonneg.mpr U.width_pos.le) Real.pi_pos.le) (by norm_num))
  have hmodeC : 0 ≤ coordinateChangeRectangleSineC1Constant U *
      Real.sqrt (U.eigenvalue j) := mul_nonneg hC1 (Real.sqrt_nonneg _)
  have hmode : LipschitzWith Lmode (coordinateChangeRectangleZeroSineMode U j) := by
    simpa [Lmode] using coordinateChangeRectangleZeroSineMode_lipschitz U j
  have hbump : LipschitzWith Lbump coordinateChangeFixedUnitIntegralBump := by
    simpa [Lbump] using coordinateChangeFixedUnitIntegralBump_lipschitz
  have hCtotal : 0 ≤ Ctotal := by
    dsimp [Ctotal]
    exact add_nonneg hmodeC
      (mul_nonneg (abs_nonneg _) (NNReal.coe_nonneg _))
  have hcast :
      (coordinateChangeRectangleMeanZeroSineModeLipschitzConstant U j : ℝ) = Ctotal := by
    rw [coordinateChangeRectangleMeanZeroSineModeLipschitzConstant]
    rw [Real.toNNReal_of_nonneg hCtotal]
    rfl
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hm := hmode.dist_le_mul x y
  have hb := hbump.dist_le_mul x y
  rw [Real.dist_eq] at hm hb
  rw [Real.dist_eq, hcast]
  change |(coordinateChangeRectangleZeroSineMode U j x - μ *
      coordinateChangeFixedUnitIntegralBump x) -
    (coordinateChangeRectangleZeroSineMode U j y - μ *
      coordinateChangeFixedUnitIntegralBump y)| ≤ Ctotal * dist x y
  have htriangle :
      |(coordinateChangeRectangleZeroSineMode U j x - μ *
          coordinateChangeFixedUnitIntegralBump x) -
        (coordinateChangeRectangleZeroSineMode U j y - μ *
          coordinateChangeFixedUnitIntegralBump y)| ≤
      |coordinateChangeRectangleZeroSineMode U j x -
          coordinateChangeRectangleZeroSineMode U j y| +
        |μ| * |coordinateChangeFixedUnitIntegralBump x -
          coordinateChangeFixedUnitIntegralBump y| := by
    calc
      _ = |(coordinateChangeRectangleZeroSineMode U j x -
            coordinateChangeRectangleZeroSineMode U j y) -
          μ * (coordinateChangeFixedUnitIntegralBump x -
            coordinateChangeFixedUnitIntegralBump y)| := by
              congr 1 <;> ring
      _ ≤ |coordinateChangeRectangleZeroSineMode U j x -
            coordinateChangeRectangleZeroSineMode U j y| +
          |μ * (coordinateChangeFixedUnitIntegralBump x -
            coordinateChangeFixedUnitIntegralBump y)| := by
              simpa using abs_sub_le
                (coordinateChangeRectangleZeroSineMode U j x -
                  coordinateChangeRectangleZeroSineMode U j y) 0
                (μ * (coordinateChangeFixedUnitIntegralBump x -
                  coordinateChangeFixedUnitIntegralBump y))
      _ = _ := by rw [abs_mul]
  calc
    _ ≤ |coordinateChangeRectangleZeroSineMode U j x -
          coordinateChangeRectangleZeroSineMode U j y| +
        |μ| * |coordinateChangeFixedUnitIntegralBump x -
          coordinateChangeFixedUnitIntegralBump y| := htriangle
    _ ≤ (Lmode : ℝ) * dist x y + |μ| * ((Lbump : ℝ) * dist x y) := by
          exact add_le_add hm
            (mul_le_mul_of_nonneg_left hb (abs_nonneg μ))
    _ = Ctotal * dist x y := by
          dsimp [Ctotal]
          rw [show (Lmode : ℝ) = coordinateChangeRectangleSineC1Constant U *
              Real.sqrt (U.eigenvalue j) by
                simp [Lmode, Real.toNNReal_of_nonneg hmodeC]]
          simp [Lbump]
          ring

/-- The full fixed family used as the countable product carrier. -/
noncomputable def coordinateChangeRectangleMeanZeroSineTestFamily
    (U : CorrectionRectangle) : ℕ × ℕ → DiagonalPoint → ℝ :=
  fun j => coordinateChangeRectangleMeanZeroSineMode U j

/-- Every coordinate in the fixed mode family is compactly supported, integral zero, and
Lipschitz, so finite mode projections are admissible directly in the Palm conditioning lemma. -/
theorem coordinateChangeRectangleMeanZeroSineTestFamily_admissible
    (U : CorrectionRectangle) (j : ℕ × ℕ) :
    HasCompactSupport (coordinateChangeRectangleMeanZeroSineTestFamily U j) ∧
      (∫ x, coordinateChangeRectangleMeanZeroSineTestFamily U j x ∂volume = 0) ∧
      LipschitzWith (coordinateChangeRectangleMeanZeroSineModeLipschitzConstant U j)
        (coordinateChangeRectangleMeanZeroSineTestFamily U j) := by
  have hmode := coordinateChangeRectangleZeroSineMode_continuous_hasCompactSupport U j
  have hbump := coordinateChangeFixedUnitIntegralBump_properties
  constructor
  · dsimp [coordinateChangeRectangleMeanZeroSineTestFamily,
      coordinateChangeRectangleMeanZeroSineMode]
    exact hmode.2.sub (HasCompactSupport.mul_left hbump.2.1)
  constructor
  · simpa [coordinateChangeRectangleMeanZeroSineTestFamily] using
      coordinateChangeRectangleMeanZeroSineMode_integral U j
  · simpa [coordinateChangeRectangleMeanZeroSineTestFamily] using
      coordinateChangeRectangleMeanZeroSineMode_lipschitz U j

/-! ### Statement — fixed sine tests

`coordinateChangeRectangleMeanZeroSineTestFamily_admissible` states, verbatim:

```lean
theorem coordinateChangeRectangleMeanZeroSineTestFamily_admissible
 (U: CorrectionRectangle) (j: ℕ × ℕ):
 HasCompactSupport (coordinateChangeRectangleMeanZeroSineTestFamily U j) ∧
 (∫ x, coordinateChangeRectangleMeanZeroSineTestFamily U j x ∂volume = 0) ∧
 LipschitzWith (coordinateChangeRectangleMeanZeroSineModeLipschitzConstant U j)
 (coordinateChangeRectangleMeanZeroSineTestFamily U j)
```

- `U` is one fixed rectangle; `j` is a fixed mode coordinate.
- The test is the zero-extended sine mode minus its mean times the same unit-integral bump for all
 modes and all scales.
- Compact support, zero integral, and a global Lipschitz bound are proved on the full carrier.
- Source: §6.1 [`sec:quantitative-coordinate-change`].
-/

end TiltedIsing.Impl.Transfer

end
