-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeHarmonicSeries
import Mathlib.Tactic

/-! # Parity of harmonic logarithmic coefficients -/

public section

open Classical

namespace TiltedIsing.Impl.RG

/-- A normalized even series has an even formal inverse. -/
theorem referenceLattice_normalizedSeries_inv_odd_coeff
    (F : PowerSeries ℂ) (h0 : PowerSeries.constantCoeff F = 1)
    (hodd : ∀ m, Odd m → PowerSeries.coeff m F = 0)
    (m : ℕ) (hm : Odd m) : PowerSeries.coeff m F⁻¹ = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm0 : m ≠ 0 := by obtain ⟨k, hk⟩ := hm; omega
    rw [PowerSeries.coeff_inv, if_neg hm0, h0]
    simp only [inv_one]
    apply mul_eq_zero.mpr
    right
    apply Finset.sum_eq_zero
    intro x hx
    have hxsum : x.1 + x.2 = m := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
    by_cases hodd2 : Odd x.2
    · by_cases hlt : x.2 < m
      · simp [hlt, ih x.2 hlt hodd2]
      · simp [hlt]
    · have hodd1 : Odd x.1 := by
        rw [Nat.odd_iff] at hm hodd2 ⊢
        omega
      simp [hodd x.1 hodd1]

/-- The logarithmic derivative of a normalized even series has no even
coefficients. -/
theorem referenceLattice_normalizedSeries_logDerivative_even_coeff
    (F : PowerSeries ℂ) (h0 : PowerSeries.constantCoeff F = 1)
    (hodd : ∀ m, Odd m → PowerSeries.coeff m F = 0)
    (m : ℕ) (hm : Even m) :
    PowerSeries.coeff m (PowerSeries.derivative (R := ℂ) F * F⁻¹) = 0 := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hxsum : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [PowerSeries.coeff_derivative]
  by_cases hodd2 : Odd x.2
  · rw [referenceLattice_normalizedSeries_inv_odd_coeff F h0 hodd x.2 hodd2]
    simp
  · have hodd1 : Odd (x.1 + 1) := by
      rw [Nat.even_iff] at hm
      rw [Nat.odd_iff] at hodd2 ⊢
      omega
    rw [hodd (x.1 + 1) hodd1]
    simp

/-- Central inversion forces all even orders of the finite harmonic
logarithmic derivative to vanish. -/
theorem referenceLatticeHarmonicSeries_logDerivative_even_coeff
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (Δ : ℂ) (m : ℕ) (hm : Even m) :
    PowerSeries.coeff m
      (PowerSeries.derivative (R := ℂ)
        (referenceLatticeHarmonicSeries (referenceLatticeDatum χ B hB N) Δ) *
        (referenceLatticeHarmonicSeries (referenceLatticeDatum χ B hB N) Δ)⁻¹) = 0 := by
  apply referenceLattice_normalizedSeries_logDerivative_even_coeff
  · exact referenceLatticeHarmonicSeries_constantCoeff _ _
  · exact referenceLatticeHarmonicSeries_odd_coeff χ B hB N Δ
  · exact hm

end TiltedIsing.Impl.RG
