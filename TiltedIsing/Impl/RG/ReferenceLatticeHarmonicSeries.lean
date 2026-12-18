-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceSymmetry
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

/-! # Formal harmonic partition series

The finite diagonal moment series retains the factorial from the pairing of
opposite chiral coefficients. -/

public section

open Classical Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- Diagonal factorial pairing of the two finite constant-source determinants. -/
@[expose] noncomputable def referenceLatticeHarmonicSeries
    (D : ReferenceLatticeCarrierDatum) (Δ : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun m => (m.factorial : ℂ) *
    (referenceLatticeConstantSourcePolynomial D true).coeff m *
    (referenceLatticeConstantSourcePolynomial D false).coeff m / Δ ^ m

/-- The diagonal pairing has precisely the prescribed factorial coefficients. -/
theorem referenceLatticeHarmonicSeries_coeff
    (D : ReferenceLatticeCarrierDatum) (Δ : ℂ) (m : ℕ) :
    PowerSeries.coeff m (referenceLatticeHarmonicSeries D Δ) =
      (m.factorial : ℂ) * (referenceLatticeConstantSourcePolynomial D true).coeff m *
        (referenceLatticeConstantSourcePolynomial D false).coeff m / Δ ^ m := by
  simp [referenceLatticeHarmonicSeries]

/-- Each finite constant-source determinant has constant coefficient one. -/
theorem referenceLatticeConstantSourcePolynomial_coeff_zero
    (D : ReferenceLatticeCarrierDatum) (ω : Bool) :
    (referenceLatticeConstantSourcePolynomial D ω).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, referenceLatticeConstantSourcePolynomial_eval,
    referenceLatticeCarrierChiralPartition_constantSource]
  simp [referenceLatticeConstantSourceFactor]

/-- The harmonic series is normalized at zero, including when the scale is zero. -/
theorem referenceLatticeHarmonicSeries_constantCoeff
    (D : ReferenceLatticeCarrierDatum) (Δ : ℂ) :
    PowerSeries.constantCoeff (referenceLatticeHarmonicSeries D Δ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, referenceLatticeHarmonicSeries_coeff]
  simp [referenceLatticeConstantSourcePolynomial_coeff_zero]

/-- Normalization gives the formal inverse needed for the logarithmic derivative. -/
theorem referenceLatticeHarmonicSeries_isUnit
    (D : ReferenceLatticeCarrierDatum) (Δ : ℂ) :
    IsUnit (referenceLatticeHarmonicSeries D Δ) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [referenceLatticeHarmonicSeries_constantCoeff]
  exact isUnit_one

/-- Formal diagonal series associated with a family of limiting chiral coefficients. -/
@[expose] noncomputable def referenceLatticeHarmonicLimitSeries
    (a : Bool → ℕ → ℂ) (Δ : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun m => (m.factorial : ℂ) * a true m * a false m / Δ ^ m

/-- Coefficientwise convergence of the chiral factors passes to their factorial
pairing. The existence of the chiral limits remains a separate analytic input. -/
theorem referenceLatticeHarmonicSeries_coeff_tendsto_of_chiral
    (D : ℕ → ReferenceLatticeCarrierDatum) (a : Bool → ℕ → ℂ) (Δ : ℂ)
    (m : ℕ)
    (h : ∀ ω, Tendsto (fun N =>
      (referenceLatticeConstantSourcePolynomial (D N) ω).coeff m) atTop (𝓝 (a ω m))) :
    Tendsto (fun N => PowerSeries.coeff m (referenceLatticeHarmonicSeries (D N) Δ))
      atTop (𝓝 (PowerSeries.coeff m (referenceLatticeHarmonicLimitSeries a Δ))) := by
  simpa [referenceLatticeHarmonicSeries_coeff, referenceLatticeHarmonicLimitSeries] using
    ((tendsto_const_nhds.mul (h true)).mul (h false)).div_const (Δ ^ m)

/-- Coefficientwise convergence of normalized formal series also passes to
inverses, by the triangular recursion for inverse coefficients. -/
theorem referenceLattice_normalizedSeries_inv_coeff_tendsto
    (F : ℕ → PowerSeries ℂ) (G : PowerSeries ℂ)
    (hF : ∀ N, PowerSeries.constantCoeff (F N) = 1)
    (hG : PowerSeries.constantCoeff G = 1)
    (h : ∀ m, Tendsto (fun N => PowerSeries.coeff m (F N)) atTop
      (𝓝 (PowerSeries.coeff m G))) (m : ℕ) :
    Tendsto (fun N => PowerSeries.coeff m (F N)⁻¹) atTop
      (𝓝 (PowerSeries.coeff m G⁻¹)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
        hF, hG, inv_one]
      exact tendsto_const_nhds
    · simp only [PowerSeries.coeff_inv m, hm, if_false, hF, hG, inv_one, neg_mul, one_mul]
      apply Tendsto.neg
      apply tendsto_finset_sum
      intro x hx
      by_cases hxlt : x.2 < m
      · simp only [hxlt, if_true]
        exact (h x.1).mul (ih x.2 hxlt)
      · simp only [hxlt, if_false]
        exact tendsto_const_nhds

/-- The formal logarithmic derivative is continuous coefficient by coefficient
on series normalized to one. -/
theorem referenceLattice_normalizedSeries_logDerivative_coeff_tendsto
    (F : ℕ → PowerSeries ℂ) (G : PowerSeries ℂ)
    (hF : ∀ N, PowerSeries.constantCoeff (F N) = 1)
    (hG : PowerSeries.constantCoeff G = 1)
    (h : ∀ m, Tendsto (fun N => PowerSeries.coeff m (F N)) atTop
      (𝓝 (PowerSeries.coeff m G))) (m : ℕ) :
    Tendsto (fun N => PowerSeries.coeff m
      (PowerSeries.derivative (R := ℂ) (F N) * (F N)⁻¹)) atTop
      (𝓝 (PowerSeries.coeff m (PowerSeries.derivative (R := ℂ) G * G⁻¹))) := by
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_derivative]
  apply tendsto_finset_sum
  intro x hx
  exact ((h (x.1 + 1)).mul_const (x.1 + 1 : ℂ)).mul
    (referenceLattice_normalizedSeries_inv_coeff_tendsto F G hF hG h x.2)

/-- Chiral coefficient convergence implies convergence of the
factorial-paired logarithmic derivative at every fixed order. -/
theorem referenceLatticeHarmonicSeries_logDerivative_tendsto_of_chiral
    (D : ℕ → ReferenceLatticeCarrierDatum) (a : Bool → ℕ → ℂ) (Δ : ℂ)
    (h : ∀ ω m, Tendsto (fun N =>
      (referenceLatticeConstantSourcePolynomial (D N) ω).coeff m) atTop (𝓝 (a ω m)))
    (m : ℕ) :
    Tendsto (fun N => PowerSeries.coeff m
      (PowerSeries.derivative (R := ℂ) (referenceLatticeHarmonicSeries (D N) Δ) *
        (referenceLatticeHarmonicSeries (D N) Δ)⁻¹)) atTop
      (𝓝 (PowerSeries.coeff m
        (PowerSeries.derivative (R := ℂ) (referenceLatticeHarmonicLimitSeries a Δ) *
          (referenceLatticeHarmonicLimitSeries a Δ)⁻¹))) := by
  have h0 : PowerSeries.constantCoeff (referenceLatticeHarmonicLimitSeries a Δ) = 1 := by
    have ht := referenceLatticeHarmonicSeries_coeff_tendsto_of_chiral D a Δ 0 (fun ω => h ω 0)
    have hone : Tendsto (fun N => PowerSeries.coeff 0 (referenceLatticeHarmonicSeries (D N) Δ))
        atTop (𝓝 (1 : ℂ)) := by
      simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        referenceLatticeHarmonicSeries_constantCoeff] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1))
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using tendsto_nhds_unique ht hone
  apply referenceLattice_normalizedSeries_logDerivative_coeff_tendsto _ _
    (fun N => referenceLatticeHarmonicSeries_constantCoeff (D N) Δ) h0
  intro j
  exact referenceLatticeHarmonicSeries_coeff_tendsto_of_chiral D a Δ j (fun ω => h ω j)

/-- Central inversion eliminates all odd orders in the finite harmonic series. -/
theorem referenceLatticeHarmonicSeries_odd_coeff (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (Δ : ℂ) (m : ℕ) (hm : Odd m) :
    PowerSeries.coeff m (referenceLatticeHarmonicSeries (referenceLatticeDatum χ B hB N) Δ) = 0 := by
  rw [referenceLatticeHarmonicSeries_coeff,
    referenceLatticeConstantSourcePolynomial_odd_coeff χ B hB N true m hm]
  simp

end TiltedIsing.Impl.RG
