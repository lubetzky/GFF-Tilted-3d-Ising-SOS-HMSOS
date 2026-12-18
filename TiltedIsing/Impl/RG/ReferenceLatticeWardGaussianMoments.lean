-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityGrassmannHS
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-! # Ordinary Gaussian moments for the finite Ward auxiliary field -/

public section

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace TiltedIsing.Impl.RG

private theorem referenceLattice_iteratedDeriv_id_mul_zero (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv (n + 1) (fun x => x * f x) 0 =
      (n + 1 : ℕ) * iteratedDeriv n f 0 := by
  change iteratedDeriv (n + 1) (id * f) 0 = _
  rw [iteratedDeriv_mul (show ContDiffAt ℝ (n + 1 : ℕ) id 0 by fun_prop)
    (hf.contDiffAt.of_le (by simp))]
  rw [Finset.sum_eq_single 1]
  · simp [iteratedDeriv_id]
  · intro i hi hne
    simp [iteratedDeriv_id, hne]
  · simp

/-- The ordinary moment of a standard real Gaussian is the rational moment used
in the finite Grassmann Hubbard–Stratonovich identity. -/
theorem referenceLattice_integral_gaussianReal_pow (n : ℕ) :
    (∫ x : ℝ, x ^ n ∂gaussianReal 0 1) = (referenceDensityGaussianMoment n : ℝ) := by
  let f : ℝ → ℝ := fun t => Real.exp (t ^ 2 / 2)
  have hmgf : mgf (fun x : ℝ => x) (gaussianReal 0 1) = f := by
    ext t
    rw [mgf_fun_id_gaussianReal]
    simp [f]
  have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have hderiv : deriv f = fun x => x * f x := by
    funext x
    have hx : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      have h := ((hasDerivAt_id x).pow 2).div_const 2
      convert h using 1
      · rfl
      · simp [id]
    simpa [f, mul_comm] using hx.exp.deriv
  have hrec (k : ℕ) : iteratedDeriv (k + 2) f 0 =
      (k + 1 : ℕ) * iteratedDeriv k f 0 := by
    rw [show k + 2 = (k + 1) + 1 by omega, iteratedDeriv_succ', hderiv]
    exact referenceLattice_iteratedDeriv_id_mul_zero f hf k
  have hcoeff (k : ℕ) : iteratedDeriv k f 0 = (referenceDensityGaussianMoment k : ℝ) := by
    induction k using Nat.twoStepInduction with
    | zero => norm_num [f, referenceDensityGaussianMoment, Even]
    | one =>
        rw [iteratedDeriv_one, hderiv]
        norm_num [referenceDensityGaussianMoment, Even]
    | more k ih _ =>
        rw [hrec k, ih]
        have he : Even (k + 2) ↔ Even k := by rw [show k + 2 = k + 1 + 1 by omega, Nat.even_add_one, Nat.even_add_one, not_not]
        by_cases hk : Even k <;>
          simp [referenceDensityGaussianMoment, he, hk, Nat.doubleFactorial_add_one]
  have hzero : (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ => x) (gaussianReal 0 1)) := by
    rw [integrableExpSet_fun_id_gaussianReal]
    simp
  rw [← hcoeff n, ← hmgf, iteratedDeriv_mgf_zero hzero]
  rfl

/-- Every monomial is integrable against a standard Gaussian. -/
theorem referenceLattice_integrable_gaussianReal_pow (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  exact integrable_pow_of_mem_interior_integrableExpSet
    (X := fun x : ℝ => x) (by rw [integrableExpSet_fun_id_gaussianReal]; simp) n

end TiltedIsing.Impl.RG
