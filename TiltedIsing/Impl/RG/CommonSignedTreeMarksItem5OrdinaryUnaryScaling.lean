-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPositiveShell

import TiltedIsing.Impl.RG.JetKernelOneStepEngineering
import TiltedIsing.Impl.RG.JetKernelOneStepNormalizedContraction
import Mathlib.Tactic

/-! # Factorial and field-unit cancellation at the actual canonical unary datum -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The prepared pairing contributes one factor of the common incoming
divisor for each contracted pair. This cancels the corresponding part
of the child normalization, leaving the outgoing field count. -/
theorem item5_unary_normalizer_pairs (ζ : ℂ) (hζ : ζ ≠ 0) (q k : ℕ) (cΓ s : ℝ) :
    (‖ζ‖ * cΓ * s) ^ q * ‖ζ⁻¹ ^ ((2 * q + 2 * k) / 2)‖ =
      (cΓ * s) ^ q * ‖ζ⁻¹ ^ k‖ := by
  have hhalf : (2 * q + 2 * k) / 2 = q + k := by omega
  have hq : ‖ζ‖ ^ q ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hζ)
  rw [hhalf]
  simp only [norm_pow, norm_inv, pow_add, inv_pow, mul_assoc, mul_pow, norm_mul]
  calc
    _ = (‖ζ‖ ^ q * (‖ζ‖ ^ q)⁻¹) * (cΓ ^ q * s ^ q * (‖ζ‖ ^ k)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hq, one_mul]; ring

/-- Exact cancellation of the output factorial, the engineering scale
and the contracted field weights at a canonical unary datum.
The retained power and the contracted power are its two canonical
selection degrees, before summing either of them. -/
theorem item5_unary_datum_engineering (d : JetKernelOneStepCanonicalSelfIndex)
    (ζ : ℂ) (hζ : ζ ≠ 0) {b s cΓ : ℝ} (hb : 0 < b) (hs : 0 < s) (hΓ : 0 < cΓ) :
    let n := d.datum.external
    let q := d.datum.pairs
    let f := d.1
    let c := d.2.1.val
    (b ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) / (n.factorial : ℝ)) *
        (‖jetKernelOneStepDatumNormalization d.datum.family‖ *
          (‖ζ‖ * cΓ * s) ^ q * ‖ζ⁻¹ ^ ((f + 2) / 2)‖) =
      (4 * (1 / Real.sqrt (2 * ‖ζ‖)) ^ (f - c) * (Real.sqrt cΓ / b) ^ (c + 2)) *
        (b ^ (f + 2) * s ^ (((f + 2 : ℕ) : ℝ) / 2 - 2) / ((f + 2).factorial : ℝ)) := by
  intro n q f c
  have htot := d.datum.total_degree
  simp only [Fin.sum_univ_one] at htot
  change f + 2 = q + q + n at htot
  have hr := d.datum.external_eq
  simp only [Fin.sum_univ_one] at hr
  change n = f - c at hr
  have hc := Finset.mem_range.mp d.2.1.property
  change c < f + 1 at hc
  have hnEven : Even n := by
    have hh := d.datum.even 0
    change Even (f + 2) at hh
    obtain ⟨u, hu⟩ := hh
    exact ⟨u - q, by omega⟩
  obtain ⟨k, hk⟩ := hnEven
  have hn : n = 2 * k := by omega
  have hin : f + 2 = 2 * q + 2 * k := by omega
  have hctr : c + 2 = 2 * q := by omega
  have hnorm := jetKernelOneStep_datum_normalization_norm d.datum.family 1
  rw [mul_one, norm_one, Fin.prod_univ_one, d.datum.length] at hnorm
  change ‖jetKernelOneStepDatumNormalization d.datum.family‖ / (n.factorial : ℝ) =
    1 / ((f + 2).factorial : ℝ) at hnorm
  calc
    _ = (b ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) *
      ((‖ζ‖ * cΓ * s) ^ q * ‖ζ⁻¹ ^ ((f + 2) / 2)‖)) *
        (‖jetKernelOneStepDatumNormalization d.datum.family‖ / (n.factorial : ℝ)) := by ring
    _ = (b ^ (2 * k) * (s / 2) ^ (((2 * k : ℕ) : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ k‖ * ‖((1 : ℕ).factorial : ℂ)⁻¹‖ * (cΓ * s) ^ q) *
        (1 / ((f + 2).factorial : ℝ)) := by
      rw [hnorm, hn]
      have hUnits := item5_unary_normalizer_pairs ζ hζ q k cΓ s
      rw [← hin] at hUnits
      rw [hUnits]
      simp only [Nat.factorial_one, Nat.cast_one, inv_one, norm_one, mul_one]
      ring
    _ = _ := by
      rw [jetKernelOneStep_engineering_factor 1 q k b s cΓ ζ hb hs hΓ hζ, ← hin, ← hctr, ← hr, hn]
      have he := jetKernelOneStep_input_engineering (f + 2) (d.datum.even 0) b s hb hs
      simp only [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ b ^ (f + 2) * (Real.sqrt s) ^ (f + 2))] at he
      simp only [Nat.factorial_one, Nat.cast_one, div_one]
      calc
        _ = 4 * (1 / Real.sqrt (2 * ‖ζ‖)) ^ (2 * k) * (Real.sqrt cΓ / b) ^ (c + 2) *
            ((s ^ 2)⁻¹ * (b ^ (f + 2) * (Real.sqrt s) ^ (f + 2))) /
            ((f + 2).factorial : ℝ) := by ring
        _ = _ := by rw [he]; ring

end TiltedIsing.Impl.RG.Packet3
