-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
public import TiltedIsing.Impl.RG.FirstSourcesAnalyticResummation
public import TiltedIsing.Impl.RG.TruncatedExpectationOccurrence
import Mathlib.Tactic

/-! # Actual external Grassmann coefficients as Banach-algebra values

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. Scoped instances use the original exterior product,
with the faithful regular-matrix norm. The actual normalized Berezin
functional is continuous because its domain is finite dimensional.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

namespace FirstSourceGaussianBanach

scoped instance externalFinite (d : ℕ) : FiniteDimensional ℂ (Algebra d) :=
  Module.Finite.of_basis (monomialBasis d)

scoped instance jointFinite (n d : ℕ) : FiniteDimensional ℂ (GaussianExternalAlgebra n d) :=
  Module.Finite.of_basis (Module.Basis.ExteriorAlgebra
    (((Pi.basisFun ℂ (Fin (2*n))).prod (Pi.basisFun ℂ (Fin (2*d)))).reindex finSumFinEquiv))

open scoped FirstSourceGaussianBanach

noncomputable scoped instance externalRing (d : ℕ) : NormedRing (Algebra d) :=
  firstSourceFiniteAlgebraNormedRing (Algebra d)

noncomputable scoped instance jointRing (n d : ℕ) : NormedRing (GaussianExternalAlgebra n d) :=
  firstSourceFiniteAlgebraNormedRing (GaussianExternalAlgebra n d)

noncomputable scoped instance externalAlgebra (d : ℕ) : NormedAlgebra ℂ (Algebra d) :=
  firstSourceFiniteAlgebraNormedAlgebra (Algebra d)

noncomputable scoped instance jointAlgebra (n d : ℕ) : NormedAlgebra ℂ (GaussianExternalAlgebra n d) :=
  firstSourceFiniteAlgebraNormedAlgebra (GaussianExternalAlgebra n d)

scoped instance externalOne (d : ℕ) : NormOneClass (Algebra d) :=
  firstSourceFiniteAlgebra_normOne (Algebra d)

scoped instance externalComplete (d : ℕ) : CompleteSpace (Algebra d) :=
  firstSourceFiniteAlgebra_complete (Algebra d)

scoped instance jointComplete (n d : ℕ) : CompleteSpace (GaussianExternalAlgebra n d) :=
  firstSourceFiniteAlgebra_complete (GaussianExternalAlgebra n d)

end FirstSourceGaussianBanach
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The original normalized covariance functional as a continuous map.
No covariance inverse is used; singular covariance is included. -/
noncomputable def firstSourceGaussianContinuous {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) : GaussianExternalAlgebra n d →L[ℂ] Algebra d :=
  (externalCovarianceFunctional C).toContinuousLinearMap

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem firstSourceGaussianContinuous_apply {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (X : GaussianExternalAlgebra n d) :
    firstSourceGaussianContinuous (d := d) C X = externalCovarianceFunctional C X := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Absolute convergence in each original external monomial implies
absolute convergence in the full exterior-algebra Banach norm. -/
theorem firstSourceExternal_norm_summable_of_coordinates {I : Type*} {d : ℕ}
    (f : I → Algebra d)
    (hf : ∀ U, Summable (fun i => ‖(monomialBasis d).coord U (f i)‖)) :
    Summable (fun i => ‖f i‖) := by
  have hs : Summable (fun i => ∑ U : Finset (Fin (2*d)),
      ‖(monomialBasis d).coord U (f i)‖ * ‖monomialBasis d U‖) :=
    summable_sum (fun U hU => (hf U).mul_right _)
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro i
  have he : (∑ U, (monomialBasis d).coord U (f i) • monomialBasis d U) = f i := by
    exact (monomialBasis d).sum_repr (f i)
  calc
    _ = ‖∑ U, (monomialBasis d).coord U (f i) • monomialBasis d U‖ := congrArg norm he.symm
    _ ≤ ∑ U, ‖(monomialBasis d).coord U (f i) • monomialBasis d U‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The full external-valued analytic Gaussian exp/log identity, for the
actual normalized Berezin functional. The explicitly named summability
premise is discharged by the canonical tree estimates in applications. -/
theorem firstSourceGaussian_exp_log_of_coordinates {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (X : GaussianExternalAlgebra n d)
    (hlog : ∀ U, Summable (fun m => ‖(monomialBasis d).coord U
      (firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (externalCovarianceFunctional C) X) m)‖)) :
    NormedSpace.exp (∑' m, firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (externalCovarianceFunctional C) X) m) =
      externalCovarianceFunctional C (NormedSpace.exp X) := by
  have hE : (firstSourceGaussianContinuous (d := d) C).toLinearMap =
      externalCovarianceFunctional C := rfl
  have hs := firstSourceExternal_norm_summable_of_coordinates _ hlog
  have hh := firstSourceFunctional_exp_log_of_summable (firstSourceGaussianContinuous C)
    (by rw [firstSourceGaussianContinuous_apply]; simp [← externalCovarianceFunctional_doubled]) X
    (by simpa only [hE] using hs)
  simpa only [hE,firstSourceGaussianContinuous_apply] using hh

end TiltedIsing.Impl.RG
