-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepDatumENNReal
public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveRows
import Mathlib.Tactic

/-! # Engineering factors in the concrete one-step comparison

 The equality below uses the original lattice area factor,
the exact number of covariance pairs, and the even external degree.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The exact scalar identity transporting physical engineering powers
to the dimensionless primitive norm. The total complete input degree
is `2*q + 2*k`, and the output has `2*k` fields. -/
theorem jetKernelOneStep_engineering_factor
    (r q k : ℕ) (ρ s cΓ : ℝ) (ζ : ℂ)
    (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0) :
    ρ ^ (2 * k) * (s / 2) ^ (((2 * k : ℕ) : ℝ) / 2 - 2) *
        ‖ζ⁻¹ ^ k‖ * ‖(r.factorial : ℂ)⁻¹‖ * (cΓ * s) ^ q =
      (4 / (r.factorial : ℝ) *
        (1 / Real.sqrt (2 * ‖ζ‖)) ^ (2 * k) *
          (Real.sqrt cΓ / ρ) ^ (2 * q)) *
        (s ^ 2)⁻¹ * ρ ^ (2 * q + 2 * k) * (Real.sqrt s) ^ (2 * q + 2 * k) := by
  have hz : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hsqrt : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs.le
  have hΓsqrt : (Real.sqrt cΓ) ^ 2 = cΓ := Real.sq_sqrt hcΓ.le
  have hζsqrt : (Real.sqrt (2 * ‖ζ‖)) ^ 2 = 2 * ‖ζ‖ :=
    Real.sq_sqrt (by positivity)
  have he : (((2 * k : ℕ) : ℝ) / 2 - 2) = (k : ℝ) - 2 := by push_cast; ring
  rw [he, Real.rpow_sub (by positivity : 0 < s / 2), Real.rpow_natCast,
    Real.rpow_two]
  simp only [norm_pow, norm_inv, Complex.norm_natCast, pow_add, pow_mul,
    div_pow, one_pow, inv_pow, mul_pow, hsqrt, hΓsqrt, hζsqrt]
  have hfac : (r.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

/-- Pointwise engineering comparison for the actual unit-pairing
transport. The next-scale jet power is bounded with constant one;
all other factors agree exactly. -/
theorem jetKernelOneStep_engineering_jet_le
    (r q k M : ℕ) (ρ s cΓ : ℝ) (ζ z : ℂ)
    (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0) :
    (ρ ^ (2 * k) * (s / 2) ^ (((2 * k : ℕ) : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ k‖ * ‖(r.factorial : ℂ)⁻¹‖) * (s / 2) ^ M * ‖z‖ ≤
      (4 / (r.factorial : ℝ) *
        (1 / Real.sqrt (2 * ‖ζ‖)) ^ (2 * k) *
          (Real.sqrt cΓ / ρ) ^ (2 * q)) * (s ^ 2)⁻¹ *
        ‖((ρ ^ (2 * q + 2 * k) * (Real.sqrt s) ^ (2 * q + 2 * k) : ℝ) : ℂ) *
          (((cΓ * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ M * z‖ := by
  let T := ρ ^ (2 * k) * (s / 2) ^ (((2 * k : ℕ) : ℝ) / 2 - 2) *
    ‖ζ⁻¹ ^ k‖ * ‖(r.factorial : ℂ)⁻¹‖
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have he := jetKernelOneStep_engineering_factor r q k ρ s cΓ ζ hρ hs hcΓ hζ
  change T * (cΓ * s) ^ q = _ at he
  have hn : ‖((ρ ^ (2 * q + 2 * k) * (Real.sqrt s) ^ (2 * q + 2 * k) : ℝ) : ℂ) *
          (((cΓ * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ M * z‖ =
      (ρ ^ (2 * q + 2 * k) * (Real.sqrt s) ^ (2 * q + 2 * k)) *
        ((cΓ * s) ^ q)⁻¹ * s ^ M * ‖z‖ := by
    simp only [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs, abs_of_pos hcΓ, abs_of_pos hρ,
      abs_of_nonneg (Real.sqrt_nonneg s), inv_pow]
  rw [hn]
  have hr : (4 / (r.factorial : ℝ) *
        (1 / Real.sqrt (2 * ‖ζ‖)) ^ (2 * k) *
          (Real.sqrt cΓ / ρ) ^ (2 * q)) * (s ^ 2)⁻¹ *
      ((ρ ^ (2 * q + 2 * k) * (Real.sqrt s) ^ (2 * q + 2 * k)) *
        ((cΓ * s) ^ q)⁻¹ * s ^ M * ‖z‖) = T * s ^ M * ‖z‖ := by
    calc
      _ = ((4 / (r.factorial : ℝ) *
        (1 / Real.sqrt (2 * ‖ζ‖)) ^ (2 * k) *
          (Real.sqrt cΓ / ρ) ^ (2 * q)) * (s ^ 2)⁻¹ *
        ρ ^ (2 * q + 2 * k) * (Real.sqrt s) ^ (2 * q + 2 * k)) *
          ((cΓ * s) ^ q)⁻¹ * s ^ M * ‖z‖ := by ring
      _ = _ := by rw [← he]; field_simp <;> ring
  rw [hr]
  change T * (s / 2) ^ M * ‖z‖ ≤ T * s ^ M * ‖z‖
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg z)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) M) hT

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `jetKernelOneStep_engineering_factor`

```lean
theorem jetKernelOneStep_engineering_factor
 (r q k: ℕ) (ρ s cΓ : ℝ) (ζ : ℂ)
 (hρ : 0 < ρ) (hs: 0 < s) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0):
 ρ ^ (2 * k) * (s / 2) ^ (((2 * k: ℕ): ℝ) / 2 - 2) *
 ‖ζ⁻¹ ^ k‖ * ‖(r.factorial: ℂ)⁻¹‖ * (cΓ * s) ^ q =
 (4 / (r.factorial: ℝ) *
 (1 / Real.sqrt (2 * ‖ζ‖)) ^ (2 * k) *
 (Real.sqrt cΓ / ρ) ^ (2 * q)) *
 (s ^ 2)⁻¹ * ρ ^ (2 * q + 2 * k) * (Real.sqrt s) ^ (2 * q + 2 * k)
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `jetKernelOneStep_engineering_jet_le`

```lean
theorem jetKernelOneStep_engineering_jet_le
 (r q k M: ℕ) (ρ s cΓ : ℝ) (ζ z: ℂ)
 (hρ : 0 < ρ) (hs: 0 < s) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0):
 (ρ ^ (2 * k) * (s / 2) ^ (((2 * k: ℕ): ℝ) / 2 - 2) *
 ‖ζ⁻¹ ^ k‖ * ‖(r.factorial: ℂ)⁻¹‖) * (s / 2) ^ M * ‖z‖ ≤
 (4 / (r.factorial: ℝ) *
 (1 / Real.sqrt (2 * ‖ζ‖)) ^ (2 * k) *
 (Real.sqrt cΓ / ρ) ^ (2 * q)) * (s ^ 2)⁻¹ *
 ‖((ρ ^ (2 * q + 2 * k) * (Real.sqrt s) ^ (2 * q + 2 * k): ℝ): ℂ) *
 (((cΓ * s: ℝ): ℂ)⁻¹) ^ q * (s: ℂ) ^ M * z‖
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.
-/
