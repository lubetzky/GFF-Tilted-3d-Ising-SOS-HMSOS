-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardGaussianProduct
import Mathlib.Tactic

/-! # Gaussian integration of exponentials of nilpotent source coefficients -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem referenceLattice_exp_finset_sum {ι R : Type*} [CommRing R] [Algebra ℂ R] [Module ℚ R]
    (s : Finset ι) (a : ι → R) (ha : ∀ i ∈ s, IsNilpotent (a i)) :
    IsNilpotent.exp (∑ i ∈ s, a i) = ∏ i ∈ s, IsNilpotent.exp (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsNilpotent.exp_eq_sum (k := 1) (pow_one (0 : R))]
  | @insert i s hi ih =>
      have hai := ha i (Finset.mem_insert_self _ _)
      have has : ∀ j ∈ s, IsNilpotent (a j) := fun j hj => ha j (Finset.mem_insert_of_mem hj)
      have hsum : IsNilpotent (∑ j ∈ s, a j) := isNilpotent_sum fun j hj => has j hj
      rw [Finset.sum_insert hi, Finset.prod_insert hi,
        IsNilpotent.exp_add_of_commute (Commute.all _ _) hai hsum, ih has]

private theorem referenceLattice_gaussianMoment_odd_cast (k : ℕ) :
    (referenceDensityGaussianMoment (2 * k + 1) : ℂ) = 0 := by
  have h : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
  simp [referenceDensityGaussianMoment, h]

private theorem referenceLattice_gaussianMoment_expansion {R : Type*} [CommRing R] [Algebra ℂ R] [Module ℚ R]
    (a : R) (b : ℕ) :
    (∑ j ∈ Finset.range (2 * b),
        ((referenceDensityGaussianMoment j : ℂ) * (j.factorial : ℂ)⁻¹) • a ^ j) =
      ∑ k ∈ Finset.range b, referenceDensityGaussianMomentWeight k • a ^ (2 * k) := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [show 2 * (b + 1) = 2 * b + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ (n := b), ih]
      rw [referenceLattice_gaussianMoment_odd_cast, zero_mul, zero_smul, add_zero]
      congr 1
      rw [referenceDensityGaussianMomentWeight_eq_moment_ratio, ← Rat.cast_smul_eq_qsmul ℂ,
        Rat.cast_div, Rat.cast_natCast, div_eq_mul_inv]

/-- Integrating a finite product of nilpotent exponential factors replaces each factor
by its finite even Gaussian moment sum. The same assertion includes integrability. -/
theorem referenceLatticeWardGaussian_integral_exp
    {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℂ R] [Module ℚ R]
    (L : R →ₗ[ℂ] ℂ) (a : ι → R) (b : ℕ) (ha : ∀ i, a i ^ (2 * b) = 0) :
    let f := fun x : ι → ℝ => L (IsNilpotent.exp (∑ i, (x i : ℂ) • a i))
    Integrable f (referenceLatticeWardGaussianMeasure ι) ∧
      (∫ x, f x ∂referenceLatticeWardGaussianMeasure ι) =
        L (∏ i, ∑ k ∈ Finset.range b, referenceDensityGaussianMomentWeight k • a i ^ (2 * k)) := by
  classical
  intro f
  let c := fun (i : ι) (j : Fin (2 * b)) => ((j.val.factorial : ℂ)⁻¹) • a i ^ j.val
  have hf (x : ι → ℝ) : f x = L (∏ i, ∑ j : Fin (2 * b), ((x i : ℂ) ^ j.val) • c i j) := by
    change L (IsNilpotent.exp _) = _
    rw [referenceLattice_exp_finset_sum _ _ (fun i _ => ⟨2 * b, by rw [smul_pow, ha, smul_zero]⟩)]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [IsNilpotent.exp_eq_sum (k := 2 * b) (by rw [smul_pow, ha, smul_zero]),
      ← Fin.sum_univ_eq_sum_range]
    congr 1
    funext j
    rw [smul_pow, ← Rat.cast_smul_eq_qsmul ℂ, Rat.cast_inv, Rat.cast_natCast, smul_comm]
  have h := referenceLatticeWardGaussian_integral_prod_polynomial L (2 * b) c
  change Integrable (fun x : ι → ℝ =>
      L (∏ i, ∑ j : Fin (2 * b), ((x i : ℂ) ^ j.val) • c i j)) _ ∧ _ at h
  simp_rw [← hf] at h
  refine ⟨h.1, h.2.trans ?_⟩
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [c, smul_smul]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    ((referenceDensityGaussianMoment j : ℂ) * (j.factorial : ℂ)⁻¹) • a i ^ j)]
  exact referenceLattice_gaussianMoment_expansion (a i) b

end TiltedIsing.Impl.RG
