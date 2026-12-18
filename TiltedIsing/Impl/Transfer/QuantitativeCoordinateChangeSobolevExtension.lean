-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ergodic.ProductSineCompleteness
public import TiltedIsing.Impl.Ergodic.RectangleEigenfunctions
public import TiltedIsing.Impl.Transfer.SobolevTail
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# Spectral extension estimate

The local negative Sobolev norm in `prop:physical-height-transfer#sobolev-extension` is the Dirichlet sine
spectrum on a rectangle, together with the rectangle-uniform C¹ bound on each product sine
mode (§6.1 [`sec:quantitative-coordinate-change`]). The mode coefficient estimate is then summed by
the actual eigenvalues.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter Topology MeasureTheory
open TiltedIsing.Impl
open scoped BigOperators

/-- A rectangle-dependent C¹ bound for the sine modes. -/
noncomputable def coordinateChangeRectangleSineC1Constant (U : CorrectionRectangle) : ℝ :=
  Real.sqrt (2 / (U.upper.1 - U.lower.1)) *
    Real.sqrt (2 / (U.upper.2 - U.lower.2)) *
      ((U.upper.1 - U.lower.1) / Real.pi + 2)

/-- Pointwise C¹ size of a product sine mode. -/
noncomputable def coordinateChangeRectangleSineC1Size (U : CorrectionRectangle)
    (j : ℕ × ℕ) (x : ℝ × ℝ) : ℝ :=
  |U.sineMode j x| +
    |deriv (fun y : ℝ => U.sineMode j (y, x.2)) x.1| +
    |deriv (fun y : ℝ => U.sineMode j (x.1, y)) x.2|

private theorem coordinateChange_rectangleSineMode_dx (U : CorrectionRectangle)
    (j : ℕ × ℕ) (x : ℝ × ℝ) :
    deriv (fun y : ℝ => U.sineMode j (y, x.2)) x.1 =
      deriv (intervalSineMode U.lower.1 U.upper.1 j.1) x.1 *
        intervalSineMode U.lower.2 U.upper.2 j.2 x.2 := by
  change deriv (fun y : ℝ =>
    intervalSineMode U.lower.1 U.upper.1 j.1 y *
      intervalSineMode U.lower.2 U.upper.2 j.2 x.2) x.1 = _
  rw [deriv_mul_const_field]

private theorem coordinateChange_rectangleSineMode_dy (U : CorrectionRectangle)
    (j : ℕ × ℕ) (x : ℝ × ℝ) :
    deriv (fun y : ℝ => U.sineMode j (x.1, y)) x.2 =
      intervalSineMode U.lower.1 U.upper.1 j.1 x.1 *
        deriv (intervalSineMode U.lower.2 U.upper.2 j.2) x.2 := by
  change deriv (fun y : ℝ =>
    intervalSineMode U.lower.1 U.upper.1 j.1 x.1 *
      intervalSineMode U.lower.2 U.upper.2 j.2 y) x.2 = _
  rw [deriv_const_mul_field]

private theorem coordinateChange_intervalSineMode_deriv_bound (a b : ℝ)
    (n : ℕ) (x : ℝ) (hab : a < b) :
    |deriv (intervalSineMode a b n) x| ≤
      Real.sqrt (2 / (b - a)) * (Real.pi * (n + 1) / (b - a)) := by
  rw [TiltedIsing.Impl.deriv_intervalSineMode]
  have hsqrt : 0 ≤ Real.sqrt (2 / (b - a)) := Real.sqrt_nonneg _
  have hfreq : 0 ≤ Real.pi * (n + 1) / (b - a) := by positivity
  have hcos := Real.abs_cos_le_one
    (Real.pi * (n + 1) * ((x - a) / (b - a)))
  calc
    _ = Real.sqrt (2 / (b - a)) * (Real.pi * (n + 1) / (b - a)) *
        |Real.cos (Real.pi * (n + 1) * ((x - a) / (b - a)))| := by
          simp only [abs_mul, abs_of_nonneg hsqrt, abs_of_nonneg hfreq]
    _ ≤ Real.sqrt (2 / (b - a)) * (Real.pi * (n + 1) / (b - a)) * 1 :=
      mul_le_mul_of_nonneg_left hcos (mul_nonneg hsqrt hfreq)
    _ = _ := by ring

/-- The eigenfunction has C¹ size bounded by a rectangle-dependent constant times
`sqrt(eigenvalue)`, uniformly over the closed rectangle. -/
theorem coordinateChangeRectangleSineC1Size_le (U : CorrectionRectangle)
    (j : ℕ × ℕ) (x : ℝ × ℝ) :
    coordinateChangeRectangleSineC1Size U j x ≤
      coordinateChangeRectangleSineC1Constant U * Real.sqrt (U.eigenvalue j) := by
  let L₁ := U.upper.1 - U.lower.1
  let L₂ := U.upper.2 - U.lower.2
  let A₁ := Real.sqrt (2 / L₁)
  let A₂ := Real.sqrt (2 / L₂)
  let ω₁ := Real.pi * (j.1 + 1) / L₁
  let ω₂ := Real.pi * (j.2 + 1) / L₂
  have hL₁ : 0 < L₁ := sub_pos.mpr U.width_pos
  have hL₂ : 0 < L₂ := sub_pos.mpr U.height_pos
  have hA₁ : 0 ≤ A₁ := Real.sqrt_nonneg _
  have hA₂ : 0 ≤ A₂ := Real.sqrt_nonneg _
  have hω₁ : 0 < ω₁ := by dsimp [ω₁]; positivity
  have hω₂ : 0 < ω₂ := by dsimp [ω₂]; positivity
  have heigen : U.eigenvalue j = ω₁ ^ 2 + ω₂ ^ 2 := by
    simp [CorrectionRectangle.eigenvalue, ω₁, ω₂, L₁, L₂]
  have hω₁sq : ω₁ ^ 2 ≤ U.eigenvalue j := by rw [heigen]; nlinarith [sq_nonneg ω₂]
  have hω₂sq : ω₂ ^ 2 ≤ U.eigenvalue j := by rw [heigen]; nlinarith [sq_nonneg ω₁]
  have hroot₁ : ω₁ ≤ Real.sqrt (U.eigenvalue j) := by
    rw [← Real.sqrt_sq (le_of_lt hω₁)]
    exact Real.sqrt_le_sqrt hω₁sq
  have hroot₂ : ω₂ ≤ Real.sqrt (U.eigenvalue j) := by
    rw [← Real.sqrt_sq (le_of_lt hω₂)]
    exact Real.sqrt_le_sqrt hω₂sq
  have hfrequency : Real.pi / L₁ ≤ ω₁ := by
    dsimp [ω₁]
    apply (div_le_div_iff_of_pos_right hL₁).2
    have hn : (1 : ℝ) ≤ (j.1 : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 j.1
    have hm := mul_le_mul_of_nonneg_left hn Real.pi_pos.le
    simpa using hm
  have hunit : 1 ≤ (L₁ / Real.pi) * Real.sqrt (U.eigenvalue j) := by
    calc
      1 = (L₁ / Real.pi) * (Real.pi / L₁) := by
        field_simp [ne_of_gt hL₁, ne_of_gt Real.pi_pos]
      _ ≤ (L₁ / Real.pi) * ω₁ :=
        mul_le_mul_of_nonneg_left hfrequency (div_nonneg hL₁.le Real.pi_pos.le)
      _ ≤ (L₁ / Real.pi) * Real.sqrt (U.eigenvalue j) :=
        mul_le_mul_of_nonneg_left hroot₁ (div_nonneg hL₁.le Real.pi_pos.le)
  have hinterval (a b : ℝ) (n : ℕ) (y : ℝ) (_hab : a < b) :
      |intervalSineMode a b n y| ≤ Real.sqrt (2 / (b - a)) := by
    rw [intervalSineMode, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
  have hvalue : |U.sineMode j x| ≤ A₁ * A₂ := by
    change |intervalSineMode U.lower.1 U.upper.1 j.1 x.1 *
      intervalSineMode U.lower.2 U.upper.2 j.2 x.2| ≤ A₁ * A₂
    rw [abs_mul]
    simpa [A₁, A₂, L₁, L₂] using mul_le_mul
      (hinterval _ _ _ _ U.width_pos) (hinterval _ _ _ _ U.height_pos)
      (abs_nonneg _) (Real.sqrt_nonneg _)
  have hdx : |deriv (fun y : ℝ => U.sineMode j (y, x.2)) x.1| ≤
      A₁ * A₂ * ω₁ := by
    rw [coordinateChange_rectangleSineMode_dx, abs_mul]
    have hD₁ := coordinateChange_intervalSineMode_deriv_bound
      U.lower.1 U.upper.1 j.1 x.1 U.width_pos
    calc
      _ ≤ (Real.sqrt (2 / L₁) * ω₁) * A₂ := by
        exact mul_le_mul
          (by simpa [ω₁, L₁] using hD₁)
          (hinterval _ _ _ _ U.height_pos) (abs_nonneg _) (by positivity)
      _ = A₁ * A₂ * ω₁ := by dsimp [A₁]; ring
  have hdy : |deriv (fun y : ℝ => U.sineMode j (x.1, y)) x.2| ≤
      A₁ * A₂ * ω₂ := by
    rw [coordinateChange_rectangleSineMode_dy, abs_mul]
    have hD₂ := coordinateChange_intervalSineMode_deriv_bound
      U.lower.2 U.upper.2 j.2 x.2 U.height_pos
    calc
      _ ≤ A₁ * (Real.sqrt (2 / L₂) * ω₂) := by
        exact mul_le_mul
          (hinterval _ _ _ _ U.width_pos)
          (by simpa [ω₂, L₂] using hD₂)
          (abs_nonneg _) (by positivity)
      _ = A₁ * A₂ * ω₂ := by dsimp [A₂]; ring
  have hsum : coordinateChangeRectangleSineC1Size U j x ≤
      A₁ * A₂ * (1 + ω₁ + ω₂) := by
    change |U.sineMode j x| +
      |deriv (fun y : ℝ => U.sineMode j (y, x.2)) x.1| +
      |deriv (fun y : ℝ => U.sineMode j (x.1, y)) x.2| ≤ _
    calc
      _ ≤ A₁ * A₂ + (A₁ * A₂ * ω₁ + A₁ * A₂ * ω₂) := by
        rw [add_assoc]
        exact add_le_add hvalue (add_le_add hdx hdy)
      _ = A₁ * A₂ * (1 + ω₁ + ω₂) := by ring
  have hfreqsum : 1 + ω₁ + ω₂ ≤ (L₁ / Real.pi + 2) * Real.sqrt (U.eigenvalue j) := by
    calc
      1 + ω₁ + ω₂ = 1 + (ω₁ + ω₂) := by ring
      _ ≤ (L₁ / Real.pi) * Real.sqrt (U.eigenvalue j) +
          (Real.sqrt (U.eigenvalue j) + Real.sqrt (U.eigenvalue j)) :=
        add_le_add hunit (add_le_add hroot₁ hroot₂)
      _ = (L₁ / Real.pi + 2) * Real.sqrt (U.eigenvalue j) := by ring
  calc
    coordinateChangeRectangleSineC1Size U j x ≤ A₁ * A₂ * (1 + ω₁ + ω₂) := hsum
    _ ≤ A₁ * A₂ * ((L₁ / Real.pi + 2) * Real.sqrt (U.eigenvalue j)) :=
      mul_le_mul_of_nonneg_left hfreqsum (mul_nonneg hA₁ hA₂)
    _ = coordinateChangeRectangleSineC1Constant U * Real.sqrt (U.eigenvalue j) := by
      dsimp [coordinateChangeRectangleSineC1Constant, A₁, A₂, L₁]
      ring

/-- The two-dimensional eigenvalue series `Σ λ_j^(1-s)` is finite when `s>2`. The proof
uses the linear Weyl lower bound from `CorrectionRectangle.eigenvalue_unpair_lower_bound`. -/
theorem coordinateChangeRectangle_eigenvalue_power_summable (U : CorrectionRectangle)
    (s : ℝ) (hs : 2 < s) :
    Summable (fun j : ℕ × ℕ => U.eigenvalue j ^ (1 - s)) := by
  let q : ℝ := 1 - s
  have hq : q < -1 := by dsimp [q]; linarith
  have hc : 0 < U.spectralGrowth := U.spectralGrowth_pos
  have hnat : Summable (fun n : ℕ => (n : ℝ) ^ q) :=
    (Real.summable_nat_rpow).2 hq
  have hnatTail : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ q) := by
    simpa using (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ q) 1).mpr hnat
  have hbound : Summable (fun n : ℕ =>
      U.eigenvalue (Nat.unpair (n + 1)) ^ q) := by
    have hmajor : Summable (fun n : ℕ => U.spectralGrowth ^ q *
        ((n + 1 : ℕ) : ℝ) ^ q) := hnatTail.mul_left (U.spectralGrowth ^ q)
    apply Summable.of_nonneg_of_le
      (fun n => Real.rpow_nonneg (le_of_lt (U.eigenvalue_pos _)) _)
      (fun n => by
        have hEig := U.eigenvalue_unpair_lower_bound (n + 1)
        have hbase : 0 < U.spectralGrowth * ((n + 1 : ℕ) : ℝ) := by positivity
        have hqNonpos : q ≤ 0 := by dsimp [q]; linarith
        have hpow := Real.rpow_le_rpow_of_nonpos hbase hEig hqNonpos
        rw [Real.mul_rpow hc.le (by positivity)] at hpow
        simpa [q] using hpow) hmajor
  have hpair : Summable (fun n : ℕ => U.eigenvalue (Nat.unpair n) ^ q) := by
    exact (summable_nat_add_iff
      (f := fun n : ℕ => U.eigenvalue (Nat.unpair n) ^ q) 1).mp (by simpa using hbound)
  let g : ℕ → ℝ := fun n => U.eigenvalue (Nat.unpair n) ^ q
  have hresult : Summable (fun j : ℕ × ℕ => U.eigenvalue j ^ q) := by
    have hcomp : Summable (fun j : ℕ × ℕ => g (Nat.pairEquiv j)) :=
      (Nat.pairEquiv.summable_iff).2 hpair
    change Summable (fun j : ℕ × ℕ =>
      U.eigenvalue (Nat.unpair (Nat.pair j.1 j.2)) ^ q) at hcomp
    simpa only [Nat.unpair_pair] using hcomp
  simpa [q] using hresult

/-- Pair the field difference with every complete sine eigenfunction. If the uniform C¹
coordinate-error estimate gives the mode coefficient bound `ε C_U sqrt(λ_j)`, then its local
`H^{-s}` energy is bounded by `C_U² ε² Σ λ_j^(1-s)`. The series is finite for `s>2`. -/
theorem coordinateChangeRectangleSobolevError_bound (U : CorrectionRectangle)
    (s ε : ℝ) (hs : 2 < s) (_hε : 0 ≤ ε)
    (d : ℕ × ℕ → ℝ)
    (hd : ∀ j, |d j| ≤ ε * coordinateChangeRectangleSineC1Constant U *
      Real.sqrt (U.eigenvalue j)) :
    ∑' j : ℕ × ℕ, (1 + U.eigenvalue j) ^ (-s) * d j ^ 2 ≤
      (ε * coordinateChangeRectangleSineC1Constant U) ^ 2 *
        ∑' j : ℕ × ℕ, U.eigenvalue j ^ (1 - s) := by
  let q : ℝ := 1 - s
  have hEigPos (j : ℕ × ℕ) : 0 < U.eigenvalue j := U.eigenvalue_pos j
  have hweight (j : ℕ × ℕ) : 0 ≤ (1 + U.eigenvalue j) ^ (-s) :=
    Real.rpow_nonneg (by linarith [hEigPos j]) _
  have hpow (j : ℕ × ℕ) :
      (1 + U.eigenvalue j) ^ (-s) * U.eigenvalue j ≤
        U.eigenvalue j ^ q := by
    have hsneg : -s ≤ 0 := by linarith
    have hmono := Real.rpow_le_rpow_of_nonpos (hEigPos j)
      (show U.eigenvalue j ≤ 1 + U.eigenvalue j by linarith) hsneg
    have hqEq : -s + 1 = q := by dsimp [q]; ring
    have hmul : U.eigenvalue j ^ (-s) * U.eigenvalue j = U.eigenvalue j ^ q := by
      calc
        _ = U.eigenvalue j ^ (-s) * U.eigenvalue j ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = U.eigenvalue j ^ (-s + 1) :=
          (Real.rpow_add (hEigPos j) (-s) 1).symm
        _ = U.eigenvalue j ^ q := by rw [hqEq]
    calc
      _ ≤ U.eigenvalue j ^ (-s) * U.eigenvalue j :=
        mul_le_mul_of_nonneg_right hmono (le_of_lt (hEigPos j))
      _ = _ := hmul
  have hC : 0 ≤ coordinateChangeRectangleSineC1Constant U := by
    dsimp [coordinateChangeRectangleSineC1Constant]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (add_nonneg (div_nonneg (sub_nonneg.mpr U.width_pos.le) Real.pi_pos.le) (by norm_num))
  have hterm (j : ℕ × ℕ) :
      (1 + U.eigenvalue j) ^ (-s) * d j ^ 2 ≤
        (ε * coordinateChangeRectangleSineC1Constant U) ^ 2 *
          U.eigenvalue j ^ q := by
    have hmode : d j ^ 2 ≤
        (ε * coordinateChangeRectangleSineC1Constant U) ^ 2 * U.eigenvalue j := by
      have h := pow_le_pow_left₀ (abs_nonneg (d j)) (hd j) 2
      have hsqrt : Real.sqrt (U.eigenvalue j) ^ 2 = U.eigenvalue j :=
        Real.sq_sqrt (le_of_lt (hEigPos j))
      calc
        d j ^ 2 = |d j| ^ 2 := (sq_abs (d j)).symm
        _ ≤ (ε * coordinateChangeRectangleSineC1Constant U *
            Real.sqrt (U.eigenvalue j)) ^ 2 := h
        _ = (ε * coordinateChangeRectangleSineC1Constant U) ^ 2 *
            U.eigenvalue j := by rw [mul_pow, hsqrt]
    calc
      _ ≤ (1 + U.eigenvalue j) ^ (-s) *
          ((ε * coordinateChangeRectangleSineC1Constant U) ^ 2 * U.eigenvalue j) :=
        mul_le_mul_of_nonneg_left hmode (hweight j)
      _ = (ε * coordinateChangeRectangleSineC1Constant U) ^ 2 *
          ((1 + U.eigenvalue j) ^ (-s) * U.eigenvalue j) := by ring
      _ ≤ (ε * coordinateChangeRectangleSineC1Constant U) ^ 2 *
          U.eigenvalue j ^ q :=
        mul_le_mul_of_nonneg_left (hpow j) (sq_nonneg _)
  have hsum : Summable (fun j : ℕ × ℕ =>
      (ε * coordinateChangeRectangleSineC1Constant U) ^ 2 *
        U.eigenvalue j ^ q) :=
    (coordinateChangeRectangle_eigenvalue_power_summable U s hs).mul_left _
  have hleft : Summable (fun j : ℕ × ℕ =>
      (1 + U.eigenvalue j) ^ (-s) * d j ^ 2) := by
    apply Summable.of_nonneg_of_le (fun j => mul_nonneg (hweight j) (sq_nonneg _))
      hterm hsum
  calc
    _ ≤ ∑' j : ℕ × ℕ, (ε * coordinateChangeRectangleSineC1Constant U) ^ 2 *
          U.eigenvalue j ^ q := hleft.tsum_le_tsum hterm hsum
    _ = (ε * coordinateChangeRectangleSineC1Constant U) ^ 2 *
          ∑' j : ℕ × ℕ, U.eigenvalue j ^ (1 - s) := by
      rw [← tsum_mul_left]

/-- The actual sine coefficient is bounded by the uniform size of the field difference
times the C¹ eigenfunction bound and the rectangle area. -/
theorem coordinateChangeRectangleSineCoefficient_abs_le
    (U : CorrectionRectangle) (f : ℝ × ℝ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hf : AEStronglyMeasurable f U.measure)
    (hbound : ∀ᵐ x ∂U.measure, |f x| ≤ ε) (j : ℕ × ℕ) :
    |∫ x, U.sineMode j x * f x ∂U.measure| ≤
      ε * U.measure.real Set.univ * coordinateChangeRectangleSineC1Constant U *
        Real.sqrt (U.eigenvalue j) := by
  let B := ε * coordinateChangeRectangleSineC1Constant U *
    Real.sqrt (U.eigenvalue j)
  have hC : 0 ≤ coordinateChangeRectangleSineC1Constant U := by
    dsimp [coordinateChangeRectangleSineC1Constant]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (add_nonneg (div_nonneg (sub_nonneg.mpr U.width_pos.le) Real.pi_pos.le) (by norm_num))
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hmode (x : ℝ × ℝ) :
      |U.sineMode j x| ≤ coordinateChangeRectangleSineC1Constant U *
        Real.sqrt (U.eigenvalue j) := by
    have hsize := coordinateChangeRectangleSineC1Size_le U j x
    have hrest : 0 ≤
        |deriv (fun y : ℝ => U.sineMode j (y, x.2)) x.1| +
          |deriv (fun y : ℝ => U.sineMode j (x.1, y)) x.2| := by positivity
    unfold coordinateChangeRectangleSineC1Size at hsize
    linarith
  have hprodMeas : AEStronglyMeasurable (fun x => U.sineMode j x * f x) U.measure :=
    (U.continuous_sineMode j).aestronglyMeasurable.mul hf
  have hprodBound : ∀ᵐ x ∂U.measure, ‖U.sineMode j x * f x‖ ≤ B := by
    filter_upwards [hbound] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |U.sineMode j x| * |f x| ≤
          (coordinateChangeRectangleSineC1Constant U *
            Real.sqrt (U.eigenvalue j)) * ε :=
        mul_le_mul (hmode x) hx (abs_nonneg _) (by positivity)
      _ = B := by dsimp [B]; ring
  have hprod : Integrable (fun x => U.sineMode j x * f x) U.measure :=
    Integrable.of_bound hprodMeas B hprodBound
  calc
    |∫ x, U.sineMode j x * f x ∂U.measure| ≤
        ∫ x, |U.sineMode j x * f x| ∂U.measure := abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℝ × ℝ, B ∂U.measure := by
      apply integral_mono_ae hprod.abs (integrable_const B)
      filter_upwards [hprodBound] with x hx
      simpa [Real.norm_eq_abs] using hx
    _ = B * U.measure.real Set.univ := by
      rw [integral_const, smul_eq_mul]
      ring
    _ = ε * U.measure.real Set.univ * coordinateChangeRectangleSineC1Constant U *
        Real.sqrt (U.eigenvalue j) := by
      dsimp [B]
      ring

/-- For a local `L²` field difference with a uniform sup bound, its complete sine
coefficients obey the spectral estimate. The coefficient identification uses the already built
complete sine basis (`CorrectionRectangle.sineBasis_repr`). -/
theorem coordinateChangeRectangleSobolevError_bound_of_uniformSup
    (U : CorrectionRectangle) (s ε : ℝ) (hs : 2 < s) (hε : 0 ≤ ε)
    (f : ℝ × ℝ → ℝ)
    (hLp : MemLp f 2 U.measure)
    (hbound : ∀ᵐ x ∂U.measure, |f x| ≤ ε) :
    ∑' j : ℕ × ℕ, (1 + U.eigenvalue j) ^ (-s) *
        (U.sineBasis.repr (hLp.toLp f) j) ^ 2 ≤
      (ε * U.measure.real Set.univ * coordinateChangeRectangleSineC1Constant U) ^ 2 *
        ∑' j : ℕ × ℕ, U.eigenvalue j ^ (1 - s) := by
  let d : ℕ × ℕ → ℝ := fun j =>
    U.sineBasis.repr (hLp.toLp f) j
  have hcoeff (j : ℕ × ℕ) :
      |d j| ≤ (ε * U.measure.real Set.univ) *
        coordinateChangeRectangleSineC1Constant U * Real.sqrt (U.eigenvalue j) := by
    change |U.sineBasis.repr (hLp.toLp f) j| ≤ _
    rw [CorrectionRectangle.sineBasis_repr]
    have htoLp : hLp.toLp f =ᵐ[U.measure] f := hLp.coeFn_toLp
    have hreplace :
        (∫ x, U.sineMode j x * hLp.toLp f x ∂U.measure) =
          ∫ x, U.sineMode j x * f x ∂U.measure := by
      apply integral_congr_ae
      filter_upwards [htoLp] with x hx
      rw [hx]
    rw [hreplace]
    simpa [mul_assoc] using coordinateChangeRectangleSineCoefficient_abs_le
      U f ε hε hLp.aestronglyMeasurable hbound j
  have hboundEnergy := coordinateChangeRectangleSobolevError_bound U s
    (ε * U.measure.real Set.univ) hs (by positivity) d hcoeff
  simpa [d, mul_assoc] using hboundEnergy

/-- Energy bound directly for a local `L²` field difference. The coefficients are those of
the complete rectangle sine basis, and the uniform error is an almost-everywhere sup bound. -/
theorem coordinateChangeRectangleSobolevEnergy_bound_of_Lp_uniformSup
    (U : CorrectionRectangle) (s ε : ℝ) (hs : 2 < s) (hε : 0 ≤ ε)
    (F : Lp ℝ 2 U.measure)
    (hbound : ∀ᵐ x ∂U.measure, |F x| ≤ ε) :
    ∑' j : ℕ × ℕ, (1 + U.eigenvalue j) ^ (-s) *
        (U.sineBasis.repr F j) ^ 2 ≤
      (ε * U.measure.real Set.univ * coordinateChangeRectangleSineC1Constant U) ^ 2 *
        ∑' j : ℕ × ℕ, U.eigenvalue j ^ (1 - s) := by
  let d : ℕ × ℕ → ℝ := fun j => ∫ x, U.sineMode j x * F x ∂U.measure
  have hcoeff (j : ℕ × ℕ) :
      |d j| ≤ (ε * U.measure.real Set.univ) *
        coordinateChangeRectangleSineC1Constant U * Real.sqrt (U.eigenvalue j) := by
    exact coordinateChangeRectangleSineCoefficient_abs_le U
      (fun x => F x) ε hε (Lp.memLp F).aestronglyMeasurable hbound j
  have hrepresentation (j : ℕ × ℕ) : U.sineBasis.repr F j = d j := by
    change U.sineBasis.repr F j =
      ∫ x, U.sineMode j x * F x ∂U.measure
    rw [CorrectionRectangle.sineBasis_repr]
  have henergy := coordinateChangeRectangleSobolevError_bound U s
    (ε * U.measure.real Set.univ) hs (by positivity) d hcoeff
  simpa [d, hrepresentation, mul_assoc] using henergy

/-- A pathwise spectral bound on events whose failure probability vanishes implies
convergence in probability of the corresponding local negative-Sobolev energy. -/
theorem coordinateChangeSobolevEnergy_tendstoInProbability_of_goodEvent
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Good : ℕ → Set Ω)
    (hGoodFailure : Filter.Tendsto (fun n => μ.real (Good n)ᶜ) atTop (𝓝 0))
    (ε : ℕ → ℝ) (hε : Filter.Tendsto ε atTop (𝓝 0))
    (C : ℝ)
    (energy : ℕ → Ω → ℝ)
    (henergy_good : ∀ n ω, ω ∈ Good n → energy n ω ≤ C * (ε n) ^ 2) :
    ∀ δ : ℝ, 0 < δ →
      Filter.Tendsto (fun n => μ.real {ω | δ ≤ energy n ω}) atTop (𝓝 0) := by
  intro δ hδ
  have hsmall : Filter.Tendsto (fun n => C * (ε n) ^ 2) atTop (𝓝 0) := by
    have hsq := hε.pow 2
    have hmul := hsq.const_mul C
    simpa [mul_comm] using hmul
  have hevent : ∀ᶠ n in atTop, C * (ε n) ^ 2 < δ :=
    hsmall.eventually (Iio_mem_nhds hδ)
  have hsubset : ∀ᶠ n in atTop,
      {ω | δ ≤ energy n ω} ⊆ (Good n)ᶜ := by
    filter_upwards [hevent] with n hn
    intro ω hω hωGood
    change δ ≤ energy n ω at hω
    have hbound := henergy_good n ω hωGood
    linarith
  have hmeasure : ∀ᶠ n in atTop,
      μ.real {ω | δ ≤ energy n ω} ≤ μ.real (Good n)ᶜ := by
    filter_upwards [hsubset] with n hn
    exact measureReal_mono hn (by finiteness)
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
    hmeasure hGoodFailure

/-- A common good event controls the local field difference uniformly in space. The 
coefficient bound then yields convergence in probability of its local `H^{-s}` energy for every
`s>2`. -/
theorem coordinateChangeRectangleSobolevEnergy_tendstoInProbability_of_Lp_uniformSup
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (U : CorrectionRectangle) (s : ℝ) (hs : 2 < s)
    (Good : ℕ → Set Ω) (hGoodFailure : Tendsto
      (fun n => μ.real (Good n)ᶜ) atTop (𝓝 0))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hεnonneg : ∀ n, 0 ≤ ε n)
    (F : ℕ → Ω → Lp ℝ 2 U.measure)
    (hbound : ∀ n ω, ω ∈ Good n →
      ∀ᵐ x ∂U.measure, |F n ω x| ≤ ε n) :
    ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n => μ.real {ω | δ ≤ ∑' j : ℕ × ℕ,
        (1 + U.eigenvalue j) ^ (-s) * (U.sineBasis.repr (F n ω) j) ^ 2})
      atTop (𝓝 0) := by
  let C := (U.measure.real Set.univ * coordinateChangeRectangleSineC1Constant U) ^ 2 *
    ∑' j : ℕ × ℕ, U.eigenvalue j ^ (1 - s)
  have henergy : ∀ n ω, ω ∈ Good n →
      (∑' j : ℕ × ℕ, (1 + U.eigenvalue j) ^ (-s) *
        (U.sineBasis.repr (F n ω) j) ^ 2) ≤ C * (ε n) ^ 2 := by
    intro n ω hω
    have hdet := coordinateChangeRectangleSobolevEnergy_bound_of_Lp_uniformSup
      U s (ε n) hs (hεnonneg n) (F n ω) (hbound n ω hω)
    dsimp [C]
    calc
      _ ≤ (ε n * U.measure.real Set.univ *
          coordinateChangeRectangleSineC1Constant U) ^ 2 *
          ∑' j : ℕ × ℕ, U.eigenvalue j ^ (1 - s) := hdet
      _ = (U.measure.real Set.univ *
          coordinateChangeRectangleSineC1Constant U) ^ 2 * (ε n) ^ 2 *
          ∑' j : ℕ × ℕ, U.eigenvalue j ^ (1 - s) := by ring
      _ = ((U.measure.real Set.univ *
          coordinateChangeRectangleSineC1Constant U) ^ 2 *
          ∑' j : ℕ × ℕ, U.eigenvalue j ^ (1 - s)) * (ε n) ^ 2 := by ring
  intro δ hδ
  exact coordinateChangeSobolevEnergy_tendstoInProbability_of_goodEvent
    Good hGoodFailure ε hε C
    (fun n ω => ∑' j : ℕ × ℕ,
      (1 + U.eigenvalue j) ^ (-s) * (U.sineBasis.repr (F n ω) j) ^ 2)
    henergy δ hδ

/-! ### Statement — `prop:physical-height-transfer#sobolev-extension`

The deterministic estimate `coordinateChangeRectangleSobolevError_bound` states:

```lean
theorem coordinateChangeRectangleSobolevError_bound (U: CorrectionRectangle)
 (s ε : ℝ) (hs: 2 < s) (hε : 0 ≤ ε)
 (d: ℕ × ℕ → ℝ)
 (hd: ∀ j, |d j| ≤ ε * coordinateChangeRectangleSineC1Constant U *
 Real.sqrt (U.eigenvalue j)):
 ∑' j: ℕ × ℕ, (1 + U.eigenvalue j) ^ (-s) * d j ^ 2 ≤
 (ε * coordinateChangeRectangleSineC1Constant U) ^ 2 *
 ∑' j: ℕ × ℕ, U.eigenvalue j ^ (1 - s)
```

- The local rectangle and complete sine basis are `U` and `U.sineBasis`.
- `coordinateChangeRectangleSineC1Size_le` proves the required
 `‖e_j‖_{C¹} ≤ C_U sqrt(λ_j)` estimate from the explicit product-sine formula and its derivative.
- The Sobolev order and threshold are `s` and `hs: 2 < s`.
- The uniform C¹ mode estimate is `ε` and `hd`.
- The conclusion is the spectral `H^{-s}` energy bound; its right-hand Weyl series is finite by
 `coordinateChangeRectangle_eigenvalue_power_summable`.
- The field-level convergence-in-probability conclusion is obtained by applying this deterministic
 estimate on the common uniform-error event from `st_cc_support` and the centering bridge in
 `st_cc_center`.
- `coordinateChangeSobolevEnergy_tendstoInProbability_of_goodEvent` is the probability step:
 its `Good` failure probability vanishes and, on `Good`, the squared local Sobolev error is
 bounded by a constant times `ε²`; hence every positive energy threshold has probability tending
 to zero.
- `coordinateChangeRectangleSineCoefficient_abs_le` applies the actual mode estimate to
 `⟨f,e_j⟩`; `coordinateChangeRectangleSobolevEnergy_bound_of_Lp_uniformSup` then identifies those
 coefficients with `CorrectionRectangle.sineBasis.repr` and applies the Weyl summability bound.
- `coordinateChangeRectangleSobolevEnergy_tendstoInProbability_of_Lp_uniformSup` is the assembled
 field-level probability implication for local `L²` differences on a common good event.
- Source: §6.1 [`sec:quantitative-coordinate-change`].
-/

end TiltedIsing.Impl.Transfer

end
