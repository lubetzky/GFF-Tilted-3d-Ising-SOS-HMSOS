-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTaylorSamplingIdentity
public import TiltedIsing.Impl.RG.JetKernelTaylorSampling
import Mathlib.Tactic

/-! # Exact Fourier remainders of the integrated sampling rows
 These identities calculate the genuine Taylor rows on
plane waves, before summing kernel coefficients or antisymmetrizing.
They are constituents of general-output subtraction, not that assembly.
-/

public section
open Classical MeasureTheory
namespace TiltedIsing.Impl.RG

/-- A directional jet of an actual plane wave has its exact Fourier
multiplier; the first and second derivatives use the same atomic measure. -/
theorem JetLowFunction.planeWave_directional_value (R : ℝ) (α : Fin 4)
    (q : ℂ) (hq : ‖q‖ ≤ R) (u x : ℂ) :
    ((planeWave R α q hq).directional u).value x =
      jetDirectionalMultiplier α u q * (planeWave R α q hq).value x := by
  rw [JetLowFunction.value_eq_integral_phase, JetLowFunction.value_eq_integral_phase]
  simp [JetLowFunction.directional, JetLowFunction.planeWave, mul_comm]

/-- The second directional jet has the square of the same multiplier. -/
theorem JetLowFunction.planeWave_directional_twice_value (R : ℝ) (α : Fin 4)
    (q : ℂ) (hq : ‖q‖ ≤ R) (u x : ℂ) :
    (((planeWave R α q hq).directional u).directional u).value x =
      jetDirectionalMultiplier α u q ^ 2 * (planeWave R α q hq).value x := by
  rw [JetLowFunction.value_eq_integral_phase, JetLowFunction.value_eq_integral_phase]
  simp [JetLowFunction.directional, JetLowFunction.planeWave, pow_two, mul_comm, mul_left_comm]

/-- The Fourier transform of the first sampled Taylor row, after its
directional multiplier is inserted, is exactly exp(i q z) minus one. -/
theorem jetTaylorSampling_first_planeWave
    {R : ℝ} (D : InfraredShellData) (k : ℕ)
    (hd : 2 * infraredScale D k ≤ 1) (hR : R ≤ 2 * infraredScale D k)
    (hchart : R ≤ Real.pi) (α : Fin 4) (q : ℂ) (hq : ‖q‖ ≤ R)
    (z : ℤ × ℤ) :
    jetDirectionalMultiplier α (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ) q *
      (∑' y : ℤ × ℤ, jetTaylorSampling D k 1 z y *
        (JetLowFunction.planeWave R α q hq).latticeValue y) =
    (JetLowFunction.planeWave R α q hq).value (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ) -
      (JetLowFunction.planeWave R α q hq).value 0 := by
  let φ := JetLowFunction.planeWave R α q hq
  let u : ℂ := ⟨(z.1 : ℝ), (z.2 : ℝ)⟩
  have hh := φ.taylor_first 0 u
  dsimp only [φ] at hh
  simp only [zero_add, JetLowFunction.planeWave_directional_value] at hh
  rw [intervalIntegral.integral_const_mul] at hh
  rw [φ.taylorSampling_pairing D k hd hR hchart 1 z]
  simpa only [Nat.sub_self, pow_zero, one_smul] using hh.symm

/-- The second sampled Taylor row, including its two directional
multipliers, is exactly exp(i q z) minus its affine Taylor polynomial. -/
theorem jetTaylorSampling_second_planeWave
    {R : ℝ} (D : InfraredShellData) (k : ℕ)
    (hd : 2 * infraredScale D k ≤ 1) (hR : R ≤ 2 * infraredScale D k)
    (hchart : R ≤ Real.pi) (α : Fin 4) (q : ℂ) (hq : ‖q‖ ≤ R)
    (z : ℤ × ℤ) :
    jetDirectionalMultiplier α (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ) q ^ 2 *
      (∑' y : ℤ × ℤ, jetTaylorSampling D k 2 z y *
        (JetLowFunction.planeWave R α q hq).latticeValue y) =
    (JetLowFunction.planeWave R α q hq).value (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ) -
      (JetLowFunction.planeWave R α q hq).value 0 -
      jetDirectionalMultiplier α (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ) q *
        (JetLowFunction.planeWave R α q hq).value 0 := by
  let φ := JetLowFunction.planeWave R α q hq
  let u : ℂ := ⟨(z.1 : ℝ), (z.2 : ℝ)⟩
  have hh := φ.taylor_second 0 u
  dsimp only [φ] at hh
  simp only [zero_add, JetLowFunction.planeWave_directional_value,
    JetLowFunction.planeWave_directional_twice_value] at hh
  have he (t : ℝ) : (1 - t) •
      (jetDirectionalMultiplier α u q ^ 2 * φ.value (t • u)) =
      jetDirectionalMultiplier α u q ^ 2 * ((1 - t) • φ.value (t • u)) := by
    simp only [Complex.real_smul]
    ring
  dsimp only [φ] at he
  simp_rw [he] at hh
  rw [intervalIntegral.integral_const_mul] at hh
  rw [φ.taylorSampling_pairing D k hd hR hchart 2 z]
  simpa only [show 2 - 1 = (1 : ℕ) from rfl, pow_one] using hh.symm

end TiltedIsing.Impl.RG
