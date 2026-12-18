-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityNormalizationDictionary
public import TiltedIsing.Impl.RG.TruncatedExpectationExternalBlocks
import Mathlib.Tactic

/-! # Coupling differentiation before taking the logarithm

A list of density modes represents labeled source
derivatives at zero source. The coefficient of (g^r) includes
(1/r!), and retaining a list allows repeated derivatives at the
same mode. The upper index of the Gaussian band and that of the test
carrier are independent, so the test modes can extend above the
integrated band.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

open Grassmann

/-- Substitute `ζ + ψ` on the retained Fourier generators. The linear
map `P` specifies the external values of the generators, with no
restriction to the support of the integrated covariance. -/
@[expose] noncomputable def referenceUV_externalSubstitution {n d : ℕ}
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) :
    Algebra n →ₐ[ℂ] GaussianExternalAlgebra n d :=
  ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d) +
    (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)).comp P)

/-- Coefficient of (g^r) of the unlogged Gaussian integral with the
listed source derivatives at zero source, evaluated with external
Fourier generators retained. The pair-order covariance has a minus
because the density is ordered (+,-) and (4.3) is ordered (-,+). -/
@[expose] noncomputable def referenceUV_torusMoment (L : ℝ) (hL : 0 < L) (h N : ℤ)
    (M : ℕ) {d : ℕ}
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (vHat : (ℤ × ℤ) → ℂ) (r : ℕ) (directions : List (Bool × (ℤ × ℤ))) :
    Algebra d :=
  (r.factorial : ℂ)⁻¹ •
    externalCovarianceFunctional (-referenceUV_bandCovariance L hL h N M)
      (referenceUV_externalSubstitution P
        (referenceDensityTorusInteraction L hL M 1 vHat ^ r *
          (directions.map (fun a => referenceDensityTorusDensityFourier L hL M a.1 a.2)).prod))

/-- Coefficient form of `∂g Z = Δv Z`, with labeled
Fourier source derivatives. The two new labels are precisely the
opposite-chirality density modes of the differentiated interaction. -/
theorem referenceUV_torusMoment_coupling_derivative (L : ℝ) (hL : 0 < L) (h N : ℤ)
    (M : ℕ) {d : ℕ}
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (vHat : (ℤ × ℤ) → ℂ) (r : ℕ) (directions : List (Bool × (ℤ × ℤ))) :
    (r + 1 : ℂ) • referenceUV_torusMoment L hL h N M P vHat (r + 1) directions =
      ∑ p ∈ referenceDensityTorusDifferenceSet L hL M,
        ((L : ℂ)^2 * vHat p) •
          referenceUV_torusMoment L hL h N M P vHat r
            ((true, p) :: (false, -p) :: directions) := by
  have hr : (r + 1 : ℂ) * ((r + 1).factorial : ℂ)⁻¹ = (r.factorial : ℂ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hp : (r + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero r)
    field_simp
  simp only [referenceUV_torusMoment, smul_smul, hr, List.map_cons, List.prod_cons]
  simp only [mul_comm (_ * vHat _) ((r.factorial : ℂ)⁻¹), ← smul_smul]
  rw [← Finset.smul_sum]
  congr 1
  let E := (externalCovarianceFunctional (-referenceUV_bandCovariance L hL h N M)
    (d := d)).comp (referenceUV_externalSubstitution P).toLinearMap
  let F := referenceDensityTorusInteraction L hL M 1 vHat ^ r
  let D := (directions.map (fun a => referenceDensityTorusDensityFourier L hL M a.1 a.2)).prod
  let ρ := referenceDensityTorusDensityFourier L hL M
  let S := referenceDensityTorusDifferenceSet L hL M
  change E (_ ^ (r + 1) * D) = ∑ p ∈ S, (L : ℂ)^2 • vHat p •
    E (F * (ρ true p * (ρ false (-p) * D)))
  rw [pow_succ]
  change E (F * (∑ p ∈ S, (1 * (L : ℂ)^2 * vHat p) •
    (ρ true p * ρ false (-p))) * D) = _
  simp only [one_mul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, mul_assoc, smul_smul]

end TiltedIsing.Impl.RG
