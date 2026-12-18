-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmCenteringBridge

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-!
# Periodic centering cells

The mean-zero periodic factor in the centering step of
§6.1 [`sec:quantitative-coordinate-change`], is the centered fractional part of each physical
coordinate. These lemmas record its exact period and its zero average on each unit interval.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open Set

/-- The centered fractional part appearing in the physical centering correction. -/
noncomputable def coordinateChangePeriodicSawtooth (x : ℝ) : ℝ := Int.fract x - 1 / 2

/-- The centered fractional part is pointwise bounded by one half. -/
theorem coordinateChangePeriodicSawtooth_abs_le (x : ℝ) :
    |coordinateChangePeriodicSawtooth x| ≤ (1 / 2 : ℝ) := by
  dsimp [coordinateChangePeriodicSawtooth]
  have hlo := Int.fract_nonneg x
  have hhi := Int.fract_lt_one x
  rw [abs_le]
  constructor <;> linarith

/-- Measurability and boundedness make the sawtooth integrable on every bounded unit cell. -/
theorem coordinateChangePeriodicSawtooth_intervalIntegrable (n : ℤ) :
    IntervalIntegrable coordinateChangePeriodicSawtooth volume n (n + 1) := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
  have hfinite : volume (Set.Icc (n : ℝ) ((n : ℝ) + 1)) ≠ ⊤ := by
    rw [Real.volume_Icc]
    simp
  apply volume.integrableOn_of_bounded hfinite
    (measurable_fract.sub measurable_const).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact coordinateChangePeriodicSawtooth_abs_le x

/-- The sawtooth has period one. -/
theorem coordinateChangePeriodicSawtooth_add_one (x : ℝ) :
    coordinateChangePeriodicSawtooth (x + 1) = coordinateChangePeriodicSawtooth x := by
  simp [coordinateChangePeriodicSawtooth, Int.fract_add_one]

/-- Its average on every translated unit interval is zero. -/
theorem coordinateChangePeriodicSawtooth_intervalIntegral (n : ℤ) :
    ∫ x in (n : ℝ)..((n : ℝ) + 1), coordinateChangePeriodicSawtooth x = 0 := by
  have hshift :
      (∫ x in (0 : ℝ)..1, coordinateChangePeriodicSawtooth (x + (n : ℝ))) =
        ∫ x in (n : ℝ)..((n : ℝ) + 1), coordinateChangePeriodicSawtooth x := by
    simpa [add_comm] using
      (intervalIntegral.integral_comp_add_right (f := coordinateChangePeriodicSawtooth)
        (a := (0 : ℝ)) (b := 1) (d := (n : ℝ)))
  rw [← hshift]
  simp only [coordinateChangePeriodicSawtooth, Int.fract_add_intCast]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]
  calc
    (∫ x in Ioo (0 : ℝ) 1, (Int.fract x - 1 / 2)) =
        ∫ x in Ioo (0 : ℝ) 1, (x - 1 / 2) := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro x hx
          change Int.fract x - (1 : ℝ) / 2 = x - (1 : ℝ) / 2
          rw [(Int.fract_eq_self).2 ⟨le_of_lt hx.1, hx.2⟩]
    _ = ∫ x in (0 : ℝ)..1, (x - 1 / 2) := by
          rw [← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    _ = 0 := by
          have hsub : (∫ x in (0 : ℝ)..1, x - (1 / 2 : ℝ)) =
              (∫ x in (0 : ℝ)..1, x) - ∫ x in (0 : ℝ)..1, (1 / 2 : ℝ) := by
            simpa using (intervalIntegral.integral_sub
              (f := id) (g := fun _ : ℝ => (1 / 2 : ℝ))
              (continuous_id.intervalIntegrable 0 1)
              (intervalIntegrable_const :
                IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) volume 0 1))
          rw [hsub, integral_id, intervalIntegral.integral_const]
          norm_num

/-- A single zero-mean periodic cell contributes only a first-order test variation. The
integrability assumptions are stated explicitly so this estimate can be reused independently of
the later plane-cell partition. -/
theorem coordinateChangePeriodicSawtooth_cellRemainder_bound
    (n : ℤ) (k C : ℝ) (hk : 0 < k) (hC : 0 ≤ C)
    (F : ℝ → ℝ) (hF : Continuous F)
    (hLip : ∀ x y, |F x - F y| ≤ C * |x - y|)
    (hSawInt : IntervalIntegrable coordinateChangePeriodicSawtooth volume n (n + 1)) :
    |∫ x in (n : ℝ)..((n : ℝ) + 1),
        coordinateChangePeriodicSawtooth x * F (x / k)| ≤ C / (2 * k) := by
  let p := coordinateChangePeriodicSawtooth
  have hmean : ∫ x in (n : ℝ)..((n : ℝ) + 1), p x = 0 :=
    coordinateChangePeriodicSawtooth_intervalIntegral n
  have hscale : Continuous (fun x : ℝ => F (x / k)) := by
    exact hF.comp (continuous_id.div_const k)
  have hrem : IntervalIntegrable
      (fun x : ℝ => p x * (F (x / k) - F ((n : ℝ) / k))) volume n (n + 1) := by
    apply hSawInt.mul_continuousOn
    exact (hscale.sub continuous_const).continuousOn
  have hconstant : IntervalIntegrable
      (fun x : ℝ => p x * F ((n : ℝ) / k)) volume n (n + 1) :=
    hSawInt.mul_const _
  have hdecomp :
      (∫ x in (n : ℝ)..((n : ℝ) + 1), p x * F (x / k)) =
        (∫ x in (n : ℝ)..((n : ℝ) + 1),
          p x * (F (x / k) - F ((n : ℝ) / k))) +
        (∫ x in (n : ℝ)..((n : ℝ) + 1), p x * F ((n : ℝ) / k)) := by
    rw [← intervalIntegral.integral_add hrem hconstant]
    congr 1
    funext x
    ring
  have hconstant_zero :
      (∫ x in (n : ℝ)..((n : ℝ) + 1), p x * F ((n : ℝ) / k)) = 0 := by
    rw [intervalIntegral.integral_mul_const, hmean]
    simp
  rw [hdecomp, hconstant_zero, add_zero]
  have hsaw_abs (x : ℝ) : |p x| ≤ (1 / 2 : ℝ) := by
    dsimp [p, coordinateChangePeriodicSawtooth]
    have hlow := Int.fract_nonneg x
    have hhigh := Int.fract_lt_one x
    rw [abs_le]
    constructor <;> linarith
  have hdist (x : ℝ) (hx : x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1)) :
      |x / k - (n : ℝ) / k| ≤ 1 / k := by
    have hstep : |x - (n : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    rw [← sub_div, abs_div, abs_of_pos hk]
    exact (div_le_div_iff_of_pos_right hk).2 hstep
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1)) :
      |p x * (F (x / k) - F ((n : ℝ) / k))| ≤ C / (2 * k) := by
    rw [abs_mul]
    have hvariation : |F (x / k) - F ((n : ℝ) / k)| ≤ C / k := by
      calc
        _ ≤ C * |x / k - (n : ℝ) / k| := hLip _ _
        _ ≤ C * (1 / k) := mul_le_mul_of_nonneg_left (hdist x hx) hC
        _ = C / k := by ring
    calc
      |p x| * |F (x / k) - F ((n : ℝ) / k)| ≤ (1 / 2) * (C / k) :=
        mul_le_mul (hsaw_abs x) hvariation (abs_nonneg _) (by positivity)
      _ = C / (2 * k) := by ring
  have hab : (n : ℝ) ≤ (n : ℝ) + 1 := by norm_num
  have hremAbs : IntervalIntegrable
      (fun x : ℝ => |p x * (F (x / k) - F ((n : ℝ) / k))|)
      volume n (n + 1) := hrem.abs
  have hconstInt : IntervalIntegrable (fun _ : ℝ => C / (2 * k)) volume n (n + 1) :=
    intervalIntegrable_const
  have hbound := intervalIntegral.integral_mono_on (μ := volume)
    (a := (n : ℝ)) (b := (n : ℝ) + 1) hab hremAbs hconstInt hpoint
  calc
    |∫ x in (n : ℝ)..((n : ℝ) + 1),
        p x * (F (x / k) - F ((n : ℝ) / k))| ≤
        ∫ x in (n : ℝ)..((n : ℝ) + 1),
          |p x * (F (x / k) - F ((n : ℝ) / k))| :=
      intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ x in (n : ℝ)..((n : ℝ) + 1), C / (2 * k) := hbound
    _ = C / (2 * k) := by simp [intervalIntegral.integral_const]

/-! ### Statement — periodic unit-cell average

`coordinateChangePeriodicSawtooth_intervalIntegral` states, verbatim:

```lean
theorem coordinateChangePeriodicSawtooth_intervalIntegral (n : ℤ) :
    ∫ x in (n : ℝ)..((n : ℝ) + 1), coordinateChangePeriodicSawtooth x = 0
```

- The integer cell index is `n`.
- The centering integrand is the centered fractional part `coordinateChangePeriodicSawtooth`.
- The conclusion is its zero average on every unit cell.
- Source: §6.1 [`sec:quantitative-coordinate-change`].
- `coordinateChangePeriodicSawtooth_cellRemainder_bound` is the one-cell variation estimate:
  subtracting the test value at the cell corner leaves an error bounded by `C/(2k)` when the
  test is `C`-Lipschitz and `k>0`. The whole-plane `O(k⁻¹)` estimate still requires summing the
  finitely many cells meeting the scaled support.

`coordinateChangePeriodicSawtooth_cellRemainder_bound` states, verbatim:

```lean
theorem coordinateChangePeriodicSawtooth_cellRemainder_bound
    (n : ℤ) (k C : ℝ) (hk : 0 < k) (hC : 0 ≤ C)
    (F : ℝ → ℝ) (hF : Continuous F)
    (hLip : ∀ x y, |F x - F y| ≤ C * |x - y|)
    (hSawInt : IntervalIntegrable coordinateChangePeriodicSawtooth volume n (n + 1)) :
    |∫ x in (n : ℝ)..((n : ℝ) + 1),
        coordinateChangePeriodicSawtooth x * F (x / k)| ≤ C / (2 * k)
```

- `n`, `k`, and `C` are the cell corner, scale, and Lipschitz bound.
- The mean-zero cell correction is `coordinateChangePeriodicSawtooth`; `hSawInt` is its local
  integrability, `hF` supplies integrability of the product, and `hLip` controls the variation.
- The conclusion is the single-cell estimate after subtracting `F(n/k)` using the zero-average
  theorem above. Its two-dimensional sum and support-count estimate are not proved in this file.
-/

end TiltedIsing.Impl.Transfer

end
