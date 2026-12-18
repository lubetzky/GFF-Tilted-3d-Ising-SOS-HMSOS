-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeCenteringFubini

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.Tactic

/-! # Source centering node for the physical height field

This module connects the frozen centered pairing to the physical base integral and proves the
periodic unit-cell remainder estimate used in the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge

/-- The product-coordinate test used by the frozen pairing. -/
noncomputable def coordinateChangeProductTest (F : DiagonalPoint → ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun x => F (coordinateChangeEuclideanProductMeasurableEquiv x)

/-- The frozen side-`1/k` test cell is the `k⁻²`-weighted integral of the rescaled test over
the corresponding half-open unit cell. -/
theorem coordinateChangeFrozenCellTestIntegral_eq_scaledUnitCell
    (k : ℕ+) (F : DiagonalPoint → ℝ) (z : ℤ × ℤ) :
    coordinateChangePhysicalHeightCellTestIntegral k (coordinateChangeProductTest F) z =
      ((k : ℝ)⁻¹) ^ 2 *
        ∫ u in coordinateChangePhysicalUnitCell z,
          F (coordinateChangeRescale (k : ℝ) u) := by
  simpa [coordinateChangeProductTest, coordinateChangeRescale,
    coordinateChangeEuclideanProductMeasurableEquiv, smul_eq_mul,
    div_eq_mul_inv, mul_comm] using
    (coordinateChangePhysicalHeightCellTestIntegral_eq_scaledUnitCell k
      (coordinateChangeProductTest F) z)

/-- On each half-open cell the physical affine centering term splits into its value at the
integer corner plus the two fractional-coordinate corrections. This is the pointwise bridge from
the piecewise-constant height profile to the periodic centering integrand in the proof of Proposition 6.6 [`prop:physical-height-transfer`].
-/
theorem coordinateChangePhysicalCell_cornerFraction_split
    (h : ℤ × ℤ → ℤ) (z : ℤ × ℤ) (θ₁ θ₂ k : ℝ)
    (F : DiagonalPoint → ℝ) :
    ∫ u in coordinateChangePhysicalUnitCell z,
        ((h z : ℝ) + θ₁ * u.1 + θ₂ * u.2) *
          F (coordinateChangeRescale k u) =
      ∫ u in coordinateChangePhysicalUnitCell z,
        ((h z : ℝ) + θ₁ * (z.1 : ℝ) + θ₂ * (z.2 : ℝ) +
          θ₁ * Int.fract u.1 + θ₂ * Int.fract u.2) *
          F (coordinateChangeRescale k u) := by
  apply setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico)
  intro u hu
  rcases Set.mem_prod.mp hu with ⟨hu₁, hu₂⟩
  have hfloor₁ : ⌊u.1⌋ = z.1 := by
    apply Int.floor_eq_iff.mpr
    exact ⟨by exact_mod_cast hu₁.1, by exact_mod_cast hu₁.2⟩
  have hfloor₂ : ⌊u.2⌋ = z.2 := by
    apply Int.floor_eq_iff.mpr
    exact ⟨by exact_mod_cast hu₂.1, by exact_mod_cast hu₂.2⟩
  change ((h z : ℝ) + θ₁ * u.1 + θ₂ * u.2) *
      F (coordinateChangeRescale k u) =
    ((h z : ℝ) + θ₁ * (z.1 : ℝ) + θ₂ * (z.2 : ℝ) +
      θ₁ * Int.fract u.1 + θ₂ * Int.fract u.2) *
      F (coordinateChangeRescale k u)
  have hrepr₁ : u.1 = Int.fract u.1 + (z.1 : ℝ) := by
    calc
      u.1 = Int.fract u.1 + (⌊u.1⌋ : ℝ) := (Int.fract_add_floor u.1).symm
      _ = Int.fract u.1 + (z.1 : ℝ) := by rw [hfloor₁]
  have hrepr₂ : u.2 = Int.fract u.2 + (z.2 : ℝ) := by
    calc
      u.2 = Int.fract u.2 + (⌊u.2⌋ : ℝ) := (Int.fract_add_floor u.2).symm
      _ = Int.fract u.2 + (z.2 : ℝ) := by rw [hfloor₂]
  have hcoeff : (h z : ℝ) + θ₁ * u.1 + θ₂ * u.2 =
      (h z : ℝ) + θ₁ * (z.1 : ℝ) + θ₂ * (z.2 : ℝ) +
        θ₁ * Int.fract u.1 + θ₂ * Int.fract u.2 := by
    linear_combination θ₁ * hrepr₁ + θ₂ * hrepr₂
  rw [hcoeff]

/-- The same cell formula with the average `1/2` removed explicitly leaves precisely the
mean-zero periodic correction and its constant cell-average term. -/
theorem coordinateChangePhysicalCell_periodicAverage_split
    (h : ℤ × ℤ → ℤ) (z : ℤ × ℤ) (θ₁ θ₂ k : ℝ)
    (F : DiagonalPoint → ℝ) :
    ∫ u in coordinateChangePhysicalUnitCell z,
        ((h z : ℝ) + θ₁ * u.1 + θ₂ * u.2) *
          F (coordinateChangeRescale k u) =
      ∫ u in coordinateChangePhysicalUnitCell z,
        (((h z : ℝ) + θ₁ * (z.1 : ℝ) + θ₂ * (z.2 : ℝ) +
            (θ₁ + θ₂) / 2) +
          (θ₁ * coordinateChangePeriodicSawtooth u.1 +
            θ₂ * coordinateChangePeriodicSawtooth u.2)) *
          F (coordinateChangeRescale k u) := by
  rw [coordinateChangePhysicalCell_cornerFraction_split]
  apply setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico)
  intro u _
  simp only [coordinateChangePeriodicSawtooth]
  ring

/-! ### HELPER Statement — frozen test-cell affine map

`coordinateChangeFrozenCellTestIntegral_eq_scaledUnitCell` states, verbatim:

```lean
theorem coordinateChangeFrozenCellTestIntegral_eq_scaledUnitCell
    (k : ℕ+) (F : DiagonalPoint → ℝ) (z : ℤ × ℤ) :
    coordinateChangePhysicalHeightCellTestIntegral k (coordinateChangeProductTest F) z =
      ((k : ℝ)⁻¹) ^ 2 *
        ∫ u in coordinateChangePhysicalUnitCell z,
          F (coordinateChangeRescale (k : ℝ) u)
```

- The positive integer scale and lattice cell are `k` and `z`.
- `coordinateChangeProductTest` pulls the physical test back through the frozen Euclidean product coordinates.
- The conclusion is the unit-cell integral with Jacobian `k⁻²`, identifying the frozen pairing cell with the scaled physical cell.
- Source: §6.1 [`sec:quantitative-coordinate-change`].

`coordinateChangePhysicalCell_periodicAverage_split` states, verbatim:

```lean
theorem coordinateChangePhysicalCell_periodicAverage_split
    (h : ℤ × ℤ → ℤ) (z : ℤ × ℤ) (θ₁ θ₂ k : ℝ)
    (F : DiagonalPoint → ℝ) :
    ∫ u in coordinateChangePhysicalUnitCell z,
        ((h z : ℝ) + θ₁ * u.1 + θ₂ * u.2) *
          F (coordinateChangeRescale k u) =
      ∫ u in coordinateChangePhysicalUnitCell z,
        (((h z : ℝ) + θ₁ * (z.1 : ℝ) + θ₂ * (z.2 : ℝ) +
            (θ₁ + θ₂) / 2) +
          (θ₁ * coordinateChangePeriodicSawtooth u.1 +
            θ₂ * coordinateChangePeriodicSawtooth u.2)) *
          F (coordinateChangeRescale k u)
```

- `h` is the physical reference height, `z` is the unit-cell corner, and `θ₁, θ₂` are the mean-slope coefficients.
- The right side separates the corner term, the constant cell average, and the centered periodic sawtooth remainder.
- Source: §6.1 [`sec:quantitative-coordinate-change`]. -/

/-- The periodic cell integrands are integrable whenever the test is continuous and compactly
supported. On each unit square they are measurable and bounded, and the square has finite
Lebesgue measure. -/
theorem coordinateChangePeriodicCellCorrection_integrable
    (n m : ℤ) (k : ℝ) (F : ℝ × ℝ → ℝ)
    (hF : Continuous F) (hcompact : HasCompactSupport F) :
    IntegrableOn
      (fun p : ℝ × ℝ => coordinateChangePeriodicSawtooth p.1 *
        F (p.1 / k, p.2 / k))
      (Set.Ico (n : ℝ) ((n : ℝ) + 1) ×ˢ Set.Ico (m : ℝ) ((m : ℝ) + 1))
      (volume : Measure (ℝ × ℝ)) ∧
    IntegrableOn
      (fun p : ℝ × ℝ => coordinateChangePeriodicSawtooth p.2 *
        F (p.1 / k, p.2 / k))
      (Set.Ico (n : ℝ) ((n : ℝ) + 1) ×ˢ Set.Ico (m : ℝ) ((m : ℝ) + 1))
      (volume : Measure (ℝ × ℝ)) := by
  let A : Set ℝ := Set.Ico (n : ℝ) ((n : ℝ) + 1)
  let B : Set ℝ := Set.Ico (m : ℝ) ((m : ℝ) + 1)
  let S : Set (ℝ × ℝ) := A ×ˢ B
  obtain ⟨C, hC⟩ := hF.bounded_above_of_compact_support hcompact
  have hfinite : volume S ≠ ⊤ := by
    change volume (A ×ˢ B) ≠ ⊤
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp [A, B, Real.volume_Ico]
  have hsaw : Measurable coordinateChangePeriodicSawtooth :=
    measurable_fract.sub measurable_const
  have hFcomp : Continuous (fun p : ℝ × ℝ => F (p.1 / k, p.2 / k)) := by
    fun_prop
  have hM₁ : AEStronglyMeasurable
      (fun p : ℝ × ℝ => coordinateChangePeriodicSawtooth p.1 *
        F (p.1 / k, p.2 / k)) volume := by
    exact ((hsaw.comp measurable_fst).mul hFcomp.measurable).aestronglyMeasurable
  have hM₂ : AEStronglyMeasurable
      (fun p : ℝ × ℝ => coordinateChangePeriodicSawtooth p.2 *
        F (p.1 / k, p.2 / k)) volume := by
    exact ((hsaw.comp measurable_snd).mul hFcomp.measurable).aestronglyMeasurable
  have hB₁ : ∀ᵐ p ∂(volume.restrict S),
      ‖coordinateChangePeriodicSawtooth p.1 * F (p.1 / k, p.2 / k)‖ ≤ C / 2 := by
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |coordinateChangePeriodicSawtooth p.1| * |F (p.1 / k, p.2 / k)| ≤
          (1 / 2) * C :=
        mul_le_mul (coordinateChangePeriodicSawtooth_abs_le p.1)
          (by simpa [Real.norm_eq_abs] using hC (p.1 / k, p.2 / k))
          (abs_nonneg _) (by norm_num)
      _ = C / 2 := by ring
  have hB₂ : ∀ᵐ p ∂(volume.restrict S),
      ‖coordinateChangePeriodicSawtooth p.2 * F (p.1 / k, p.2 / k)‖ ≤ C / 2 := by
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |coordinateChangePeriodicSawtooth p.2| * |F (p.1 / k, p.2 / k)| ≤
          (1 / 2) * C :=
        mul_le_mul (coordinateChangePeriodicSawtooth_abs_le p.2)
          (by simpa [Real.norm_eq_abs] using hC (p.1 / k, p.2 / k))
          (abs_nonneg _) (by norm_num)
      _ = C / 2 := by ring
  constructor
  · exact volume.integrableOn_of_bounded hfinite hM₁ hB₁
  · exact volume.integrableOn_of_bounded hfinite hM₂ hB₂

/-- Partial integrals of a scaled test over the two opposite sides of one lattice cell. -/
noncomputable def coordinateChangeCellPartialIntegrals
    (n m : ℤ) (k : ℝ) (F : ℝ × ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun t => ∫ y in (m : ℝ)..((m : ℝ) + 1), F (t, y / k),
   fun t => ∫ x in (n : ℝ)..((n : ℝ) + 1), F (x / k, t))

/-- The two opposite-coordinate partial integrals inherit the coordinatewise Lipschitz bound
of the test, because each integration interval has length one. -/
theorem coordinateChangeCellPartialIntegrals_lipschitz
    (n m : ℤ) (k C : ℝ) (hC : 0 ≤ C) (F : ℝ × ℝ → ℝ)
    (hF : Continuous F)
    (hLip : ∀ p q, |F p - F q| ≤ C * max |p.1 - q.1| |p.2 - q.2|) :
    let H := coordinateChangeCellPartialIntegrals n m k F
    (LipschitzWith C.toNNReal H.1 ∧ LipschitzWith C.toNNReal H.2) := by
  dsimp [coordinateChangeCellPartialIntegrals]
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro a b
    have hIa : IntervalIntegrable (fun y : ℝ => F (a, y / k)) volume
        (m : ℝ) ((m : ℝ) + 1) := by
      have hc : Continuous (fun y : ℝ => F (a, y / k)) := by fun_prop
      exact hc.intervalIntegrable _ _
    have hIb : IntervalIntegrable (fun y : ℝ => F (b, y / k)) volume
        (m : ℝ) ((m : ℝ) + 1) := by
      have hc : Continuous (fun y : ℝ => F (b, y / k)) := by fun_prop
      exact hc.intervalIntegrable _ _
    have hdiff :
        (∫ y in (m : ℝ)..((m : ℝ) + 1), F (a, y / k)) -
          ∫ y in (m : ℝ)..((m : ℝ) + 1), F (b, y / k) =
        ∫ y in (m : ℝ)..((m : ℝ) + 1), F (a, y / k) - F (b, y / k) := by
      rw [← intervalIntegral.integral_sub hIa hIb]
    rw [Real.dist_eq, Real.dist_eq, hdiff]
    have hpoint (y : ℝ) :
        ‖F (a, y / k) - F (b, y / k)‖ ≤ C * |a - b| := by
      rw [Real.norm_eq_abs]
      have h := hLip (a, y / k) (b, y / k)
      simpa [max_eq_left (abs_nonneg (a - b))] using h
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (m : ℝ)) (b := (m : ℝ) + 1)
      (f := fun y : ℝ => F (a, y / k) - F (b, y / k))
      (C := C * |a - b|) (fun y hy => hpoint y)
    rw [Real.norm_eq_abs] at hnorm
    calc
      |∫ y in (m : ℝ)..((m : ℝ) + 1), F (a, y / k) - F (b, y / k)| ≤
          C * |a - b| := by
            simpa [abs_of_pos (show (0 : ℝ) < 1 by norm_num)] using hnorm
      _ = (C.toNNReal : ℝ) * |a - b| := by
        simp [Real.coe_toNNReal', hC]
  · apply LipschitzWith.of_dist_le_mul
    intro a b
    have hIa : IntervalIntegrable (fun x : ℝ => F (x / k, a)) volume
        (n : ℝ) ((n : ℝ) + 1) := by
      have hc : Continuous (fun x : ℝ => F (x / k, a)) := by fun_prop
      exact hc.intervalIntegrable _ _
    have hIb : IntervalIntegrable (fun x : ℝ => F (x / k, b)) volume
        (n : ℝ) ((n : ℝ) + 1) := by
      have hc : Continuous (fun x : ℝ => F (x / k, b)) := by fun_prop
      exact hc.intervalIntegrable _ _
    have hdiff :
        (∫ x in (n : ℝ)..((n : ℝ) + 1), F (x / k, a)) -
          ∫ x in (n : ℝ)..((n : ℝ) + 1), F (x / k, b) =
        ∫ x in (n : ℝ)..((n : ℝ) + 1), F (x / k, a) - F (x / k, b) := by
      rw [← intervalIntegral.integral_sub hIa hIb]
    rw [Real.dist_eq, Real.dist_eq, hdiff]
    have hpoint (x : ℝ) :
        ‖F (x / k, a) - F (x / k, b)‖ ≤ C * |a - b| := by
      rw [Real.norm_eq_abs]
      have h := hLip (x / k, a) (x / k, b)
      simpa [max_eq_right (abs_nonneg (a - b))] using h
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (n : ℝ)) (b := (n : ℝ) + 1)
      (f := fun x : ℝ => F (x / k, a) - F (x / k, b))
      (C := C * |a - b|) (fun x hx => hpoint x)
    rw [Real.norm_eq_abs] at hnorm
    calc
      |∫ x in (n : ℝ)..((n : ℝ) + 1), F (x / k, a) - F (x / k, b)| ≤
          C * |a - b| := by
            simpa [abs_of_pos (show (0 : ℝ) < 1 by norm_num)] using hnorm
      _ = (C.toNNReal : ℝ) * |a - b| := by
        simp [Real.coe_toNNReal', hC]

/-- The true two-coordinate periodic correction on one unit cell is bounded by the sum of the
two one-dimensional zero-average remainders. -/
theorem coordinateChangePeriodicCellCorrection_bound
    (n m : ℤ) (k C θ₁ θ₂ : ℝ) (hk : 0 < k) (hC : 0 ≤ C)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F)
    (hLip : ∀ p q, |F p - F q| ≤ C * max |p.1 - q.1| |p.2 - q.2|)
    (hInt₁ : IntegrableOn
      (fun p : ℝ × ℝ => coordinateChangePeriodicSawtooth p.1 *
        F (p.1 / k, p.2 / k))
      (Set.Ico (n : ℝ) ((n : ℝ) + 1) ×ˢ Set.Ico (m : ℝ) ((m : ℝ) + 1))
      (volume : Measure (ℝ × ℝ)))
    (hInt₂ : IntegrableOn
      (fun p : ℝ × ℝ => coordinateChangePeriodicSawtooth p.2 *
        F (p.1 / k, p.2 / k))
      (Set.Ico (n : ℝ) ((n : ℝ) + 1) ×ˢ Set.Ico (m : ℝ) ((m : ℝ) + 1))
      (volume : Measure (ℝ × ℝ))) :
    |coordinateChangePeriodicCellCorrection n m k θ₁ θ₂ F| ≤
      (|θ₁| + |θ₂|) * (C / (2 * k)) := by
  let H := coordinateChangeCellPartialIntegrals n m k F
  have hH := coordinateChangeCellPartialIntegrals_lipschitz n m k C hC F hF hLip
  have hHxLip : ∀ x y, |H.1 x - H.1 y| ≤ C * |x - y| := by
    intro x y
    have h := (lipschitzWith_iff_dist_le_mul.mp hH.1) x y
    simpa [H, Real.dist_eq, Real.coe_toNNReal', hC] using h
  have hHyLip : ∀ x y, |H.2 x - H.2 y| ≤ C * |x - y| := by
    intro x y
    have h := (lipschitzWith_iff_dist_le_mul.mp hH.2) x y
    simpa [H, Real.dist_eq, Real.coe_toNNReal', hC] using h
  have hcont₁ : Continuous H.1 := hH.1.continuous
  have hcont₂ : Continuous H.2 := hH.2.continuous
  rw [coordinateChangePeriodicCellCorrection_eq_fubiniRemainder
    n m k θ₁ θ₂ F H.1 H.2 (by intro t; rfl) (by intro t; rfl) hInt₁ hInt₂]
  exact coordinateChangePeriodicRectangleFubiniRemainder_bound
    n m k C θ₁ θ₂ hk hC F H.1 H.2 (by intro t; rfl) (by intro t; rfl)
    hcont₁ hcont₂ hHxLip hHyLip
    (coordinateChangePeriodicSawtooth_intervalIntegrable n)
    (coordinateChangePeriodicSawtooth_intervalIntegrable m)

/-- Summing the actual two-coordinate periodic cell corrections over the cells meeting the fixed
compact support gives the source's `O(k⁻¹)` estimate. The `k⁻²` Jacobian, `O(k²)` support
count, and `O(k⁻¹)` per-cell variation bound are all present in the conclusion. -/
theorem coordinateChangePeriodicCellCorrection_support_sum_bound
    (R k : ℕ) (hk : 1 ≤ k) (C θ₁ θ₂ : ℝ) (hC : 0 ≤ C)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F) (hcompact : HasCompactSupport F)
    (hLip : ∀ p q, |F p - F q| ≤ C * max |p.1 - q.1| |p.2 - q.2|) :
    |((k : ℝ)⁻¹) ^ 2 *
        ∑ z ∈ coordinateChangeSupportCellCover R k,
          coordinateChangePeriodicCellCorrection z.1 z.2 (k : ℝ) θ₁ θ₂ F| ≤
      (|θ₁| + |θ₂|) * (C / 2) *
        ((2 * R + 3 : ℕ) : ℝ) ^ 2 / (k : ℝ) := by
  have hbound : ∀ z ∈ coordinateChangeSupportCellCover R k,
      |coordinateChangePeriodicCellCorrection z.1 z.2 (k : ℝ) θ₁ θ₂ F| ≤
        (|θ₁| + |θ₂|) * (C / (2 * (k : ℝ))) := by
    intro z hz
    have hcell := coordinateChangePeriodicCellCorrection_integrable
      z.1 z.2 (k : ℝ) F hF hcompact
    exact coordinateChangePeriodicCellCorrection_bound z.1 z.2 (k : ℝ) C θ₁ θ₂
      (by positivity) hC F hF hLip hcell.1 hcell.2
  exact coordinateChange_periodicRemainder_sum_bound R k hk C θ₁ θ₂ hC
    (fun z => coordinateChangePeriodicCellCorrection z.1 z.2 (k : ℝ) θ₁ θ₂ F)
    hbound

end TiltedIsing.Impl.Transfer

end
