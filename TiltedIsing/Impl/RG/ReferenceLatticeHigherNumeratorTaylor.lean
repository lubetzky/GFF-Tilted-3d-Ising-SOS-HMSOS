-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeHigherCarrierTaylor
public import TiltedIsing.Impl.RG.ReferenceLatticeHigherTaylorVacuum
import Mathlib.Tactic

/-! # Taylor coefficients after the higher-source denominator is cleared -/

public section

open Classical PowerSeries TiltedIsing.Impl.Grassmann
open scoped BigOperators Polynomial

namespace TiltedIsing.Impl.RG

/-- The ordered-block polynomial clears the inverse vacuum in a formal
coupling series as well as in the scalar evaluation. -/
theorem referenceLatticeHigherTaylor_clear_vacuum {m : ℕ}
    (w : Finset (Fin m) → ℂ⟦X⟧) (hw : constantCoeff (w ∅) = 1) :
    let w' A := w A * (w ∅)⁻¹
    referenceLatticeSourceMomentNumerator w =
      (w ∅) ^ m * (firstSourceExternalLogMomentPolynomial w').coeff
        (firstSourceLabelDegree (Finset.univ : Finset (Fin m))) := by
  intro w'
  have hunit : w ∅ * (w ∅)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hw])
  have hw' : w' ∅ = 1 := hunit
  rw [firstSourceExternalLogMomentPolynomial_coefficient w' hw', Fintype.card_fin,
    referenceLatticeSourceMomentNumerator, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_smul_comm]
  congr 1
  have hkm := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr (by ext f; simp) fun f _ => ?_
  by_cases hf : Function.Surjective f
  · simp only [ite_eq_left hf, List.prod_ofFn, firstSourceLabelFibers, w',
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    let t : ℂ⟦X⟧ := ∏ j : Fin k, w (Finset.univ.filter fun i => f i = j)
    have hp : w ∅ ^ m = w ∅ ^ (m - k) * w ∅ ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    calc
      _ = w ∅ ^ (m - k) * t := by
        apply congrArg (w ∅ ^ (m - k) * ·)
        apply Finset.prod_congr (by ext j; simp)
        intro j _
        apply congrArg w
        ext i
        simp
      _ = w ∅ ^ (m - k) * (t * (w ∅ * (w ∅)⁻¹) ^ k) := by
        rw [hunit, one_pow, mul_one]
      _ = w ∅ ^ m * (t * (w ∅)⁻¹ ^ k) := by
        rw [mul_pow, hp]
        ring
      _ = _ := by
        apply congrArg (w ∅ ^ m * ·)
        apply congrArg (· * (w ∅)⁻¹ ^ k)
        apply Finset.prod_congr (by ext j; simp)
        intro j _
        apply congrArg w
        ext i
        simp
  · simp [hf]

/-- At finite cutoff the numerator coefficients are the convolution of the
vacuum power with the polarized connected coefficients. -/
theorem referenceLatticeCarrierHigherNumerator_coeff
    (D : ReferenceLatticeCarrierDatum) (v : (ℤ × ℤ) → ℂ)
    {m : ℕ} (hm : 0 < m) (J : Fin m → ReferenceDensityTorusSource) (r : ℕ) :
    let W A := referenceLatticeCarrierInsertionPolynomial D v
      (referenceLatticeCarrierHigherSourceProduct D J A)
    (referenceLatticeSourceMomentNumerator W).coeff r =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal r, (W ∅ ^ m).coeff ij.1 *
        referenceLatticeCarrierPolarizedCoefficient D v J ij.2 := by
  intro W
  let w (A : Finset (Fin m)) : ℂ⟦X⟧ := W A
  have hw : constantCoeff (w ∅) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      referenceLatticeCarrierInsertionPolynomial_coeff]
    simp [referenceLatticeCarrierHigherSourceProduct,
      gaussianExpectationLinearMap_apply, Grassmann.gaussianExpectation_one]
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let f := (firstSourceExternalLogMomentPolynomial (fun A => w A * (w ∅)⁻¹)).coeff
    (firstSourceLabelDegree (Finset.univ : Finset (Fin m)))
  have hf (k : ℕ) : coeff k f = referenceLatticeCarrierPolarizedCoefficient D v J k := by
    rw [referenceLatticeCarrierPolarizedCoefficient_eq_higherTaylor]
    simpa only [Fintype.card_fin] using (referenceLatticeHigherTaylor_remove_vacuum w hw k).symm
  have hmap : ((referenceLatticeSourceMomentNumerator W : ℂ[X]) : ℂ⟦X⟧) =
      referenceLatticeSourceMomentNumerator w := by
    simpa only [Polynomial.coeToPowerSeries.algHom_apply, Algebra.algebraMap_self,
      PowerSeries.map_id, id_eq, w] using referenceLatticeSourceMomentNumerator_map W
        (Polynomial.coeToPowerSeries.algHom ℂ)
  rw [← Polynomial.coeff_coe, hmap, referenceLatticeHigherTaylor_clear_vacuum _ hw]
  change coeff r (w ∅ ^ m * f) = _
  rw [PowerSeries.coeff_mul]
  simp only [hf, w, ← Polynomial.coe_pow, Polynomial.coeff_coe]

end TiltedIsing.Impl.RG
