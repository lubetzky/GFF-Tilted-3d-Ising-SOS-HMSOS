-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLeafSymbol
import Mathlib.Tactic

/-! # Scalar Taylor integrals and the coordinates of the plane pairing

Step (b4-trim). The Taylor remainders of the plane trim are integrals over the
segment of the character `exp (t Φ)`; the three scalar identities used are
`Φ ∫₀¹ exp (t Φ) dt = exp Φ - 1`, `Φ² ∫₀¹ (1 - t) exp (t Φ) dt = exp Φ - 1 - Φ` (the second-order
remainder), and the coordinates of the plane pairing in the unit directions. -/

public section

open Classical MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- The first-order Taylor remainder of the character along the segment. -/
theorem mul_integral_exp_segment (Φ : ℂ) :
    Φ * ∫ t in Ioc (0 : ℝ) 1, (1 - t) ^ 0 • Complex.exp ((t : ℂ) * Φ) = Complex.exp Φ - 1 := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Φ)) (Φ * Complex.exp ((t : ℂ) * Φ)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Φ) Φ t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Φ
    simpa [mul_comm] using h1.cexp
  have hint : IntervalIntegrable (fun t : ℝ => Φ * Complex.exp ((t : ℂ) * Φ)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h
  simp only [pow_zero, one_smul]
  rw [← integral_const_mul]
  exact h

/-- The second-order Taylor remainder of the character along the segment. -/
theorem sq_mul_integral_exp_segment (Φ : ℂ) :
    Φ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, (1 - t) ^ 1 • Complex.exp ((t : ℂ) * Φ) =
      Complex.exp Φ - 1 - Φ := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Φ) * ((1 - (t : ℂ)) * Φ + 1))
        (Φ ^ 2 * ((1 - t) ^ 1 • Complex.exp ((t : ℂ) * Φ))) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Φ) Φ t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Φ
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Φ))
        (Complex.exp ((t : ℂ) * Φ) * Φ) t := h1.cexp
    have h3 : HasDerivAt (fun t : ℝ => (1 - (t : ℂ)) * Φ + 1) (-Φ) t := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_sub 1).mul_const Φ
      simpa using this.add_const 1
    have h4 := h2.mul h3
    convert h4 using 1
    simp only [one_smul, pow_one, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ => Φ ^ 2 * ((1 - t) ^ 1 • Complex.exp ((t : ℂ) * Φ))) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    simp only [pow_one, Complex.real_smul]
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  simp only [Complex.ofReal_one, sub_self, zero_mul, zero_add, one_mul, Complex.ofReal_zero,
    Complex.exp_zero, mul_one] at h
  rw [← integral_const_mul, h]
  ring

section pairing

variable (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)

theorem planeLinePairing_smul (μ : ReferenceSamplingPlane) (t : ℝ) (y : ℝ × ℝ) :
    planeLinePairing P hs μ (t • y) = (t : ℂ) * planeLinePairing P hs μ y := by
  simp only [planeLinePairing_apply, map_smul, inner_smul_right, Complex.ofReal_mul]
  push_cast
  ring

/-- The plane pairing in the coordinates of the unit directions. -/
theorem planeLinePairing_coords (μ : ReferenceSamplingPlane) (y : ℝ × ℝ) :
    planeLinePairing P hs μ y = (y.1 : ℂ) * planeLinePairing P hs μ (planeUnit 0) +
      (y.2 : ℂ) * planeLinePairing P hs μ (planeUnit 1) := by
  have hy : y = y.1 • planeUnit 0 + y.2 • planeUnit 1 := by
    ext <;> simp [planeUnit]
  conv_lhs => rw [hy]
  rw [map_add, planeLinePairing_smul, planeLinePairing_smul]

theorem planeLinePairing_coords_sum (μ : ReferenceSamplingPlane) (y : ℝ × ℝ) :
    ∑ a : Fin 2, planeLinePairing P hs μ (planeUnit a) *
        ((![y.1, y.2] : Fin 2 → ℝ) a : ℂ) = planeLinePairing P hs μ y := by
  rw [planeLinePairing_coords, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem planeLinePairing_coords_sum_sq (μ : ReferenceSamplingPlane) (y : ℝ × ℝ) :
    ∑ a : Fin 2, ∑ b : Fin 2, (planeLinePairing P hs μ (planeUnit a) *
        planeLinePairing P hs μ (planeUnit b)) *
        (((![y.1, y.2] : Fin 2 → ℝ) a * (![y.1, y.2] : Fin 2 → ℝ) b : ℝ) : ℂ) =
      planeLinePairing P hs μ y ^ 2 := by
  rw [planeLinePairing_coords, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_mul]
  ring

end pairing

end TiltedIsing.Impl.Reference.Packet7R1
end
