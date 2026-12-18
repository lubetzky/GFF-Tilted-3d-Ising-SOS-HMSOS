-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardGaussianMoments
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Gaussian integration of finite products of coordinate polynomials -/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Independent standard real Gaussian coordinates. Two coordinates per momentum give
the real and imaginary parts of a circular complex Gaussian after scaling by (1/\sqrt2). -/
@[expose] noncomputable def referenceLatticeWardGaussianMeasure (ι : Type*) [Fintype ι] :
    Measure (ι → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

/-- A finite product of coordinate polynomials, observed through a complex linear functional,
is integrable under the product Gaussian, and each monomial is integrated by its exact moment. -/
theorem referenceLatticeWardGaussian_integral_prod_polynomial
    {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℂ R]
    (L : R →ₗ[ℂ] ℂ) (b : ℕ) (c : ι → Fin b → R) :
    let f := fun x : ι → ℝ => L (∏ i, ∑ j : Fin b, ((x i : ℂ) ^ (j : ℕ)) • c i j)
    Integrable f (referenceLatticeWardGaussianMeasure ι) ∧
      (∫ x, f x ∂referenceLatticeWardGaussianMeasure ι) =
        L (∏ i, ∑ j : Fin b, (referenceDensityGaussianMoment j : ℂ) • c i j) := by
  classical
  intro f
  let a := fun (j : ι → Fin b) => L (∏ i, c i (j i))
  let m := fun (j : ι → Fin b) (x : ι → ℝ) => ∏ i, (x i : ℂ) ^ (j i : ℕ)
  have hf (x : ι → ℝ) : f x = ∑ j, a j * m j x := by
    simp only [f, a, m, Fintype.prod_sum, Finset.prod_smul, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hm (j : ι → Fin b) : Integrable (m j) (referenceLatticeWardGaussianMeasure ι) := by
    exact Integrable.fintype_prod (f := fun i (x : ℝ) => (x : ℂ) ^ (j i : ℕ)) fun i => by
      rw [show (fun x : ℝ => (x : ℂ) ^ (j i : ℕ)) =
          fun x => Complex.ofRealCLM (x ^ (j i : ℕ)) by
        funext x
        exact (Complex.ofReal_pow x _).symm]
      exact Complex.ofRealCLM.integrable_comp (referenceLattice_integrable_gaussianReal_pow (j i))
  have hmi (j : ι → Fin b) :
      (∫ x, m j x ∂referenceLatticeWardGaussianMeasure ι) =
        ∏ i, (referenceDensityGaussianMoment (j i) : ℂ) := by
    change (∫ x : ι → ℝ, ∏ i, (x i : ℂ) ^ (j i : ℕ) ∂Measure.pi
      (fun _ => gaussianReal 0 1)) = _
    rw [integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ)
      (fun i x => (x : ℂ) ^ (j i : ℕ))]
    simp only [← Complex.ofReal_pow, integral_complex_ofReal,
      referenceLattice_integral_gaussianReal_pow, Complex.ofReal_ratCast]
  have hfun : f = fun x => ∑ j, a j * m j x := funext hf
  rw [hfun]
  refine ⟨integrable_finsetSum _ (fun j _ => (hm j).const_mul (a j)), ?_⟩
  rw [integral_finsetSum _ (fun j _ => (hm j).const_mul (a j))]
  simp only [integral_const_mul, hmi, a, Fintype.prod_sum, Finset.prod_smul, map_sum,
    map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end TiltedIsing.Impl.RG
