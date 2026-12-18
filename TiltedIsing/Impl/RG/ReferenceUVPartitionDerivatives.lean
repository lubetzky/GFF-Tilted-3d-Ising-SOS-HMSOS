-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVCouplingLog
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Formal partition derivatives for independent insertion labels

The insertion can be an interaction or a source polynomial
in the even algebra. Differentiation inserts it before applying the
normalized expectation, including when two source labels coincide.
-/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- An exponential partition series with independently labeled even
insertions. The linear expectation acts coefficientwise. -/
@[expose] noncomputable def referenceUV_exponentialPartition
    {V R A : Type*} [Fintype V] [CommRing R] [CommRing A]
    [Algebra ℂ R] [Algebra ℂ A] (E : R →ₗ[ℂ] A) (X : V → R) :
    MvPowerSeries V A :=
  fun a => E (∏ i, (((a i).factorial : ℂ)⁻¹) • X i ^ (a i))

private theorem exponentialPartition_insert_factor
    {V R : Type*} [Fintype V] [CommRing R] [Algebra ℂ R]
    (X : V → R) (a : V →₀ ℕ) (j : V) :
    ((a j + 1 : ℕ) : ℂ) •
      (∏ i, (((((a + Finsupp.single j 1 : V →₀ ℕ) i).factorial : ℂ)⁻¹)) •
        X i ^ ((a + Finsupp.single j 1 : V →₀ ℕ) i)) =
      X j * ∏ i, (((a i).factorial : ℂ)⁻¹) • X i ^ (a i) := by
  classical
  let F (b : V →₀ ℕ) (i : V) : R := (((b i).factorial : ℂ)⁻¹) • X i ^ (b i)
  change ((a j + 1 : ℕ) : ℂ) • (∏ i, F (a + Finsupp.single j 1 : V →₀ ℕ) i) =
    X j * ∏ i, F a i
  rw [← Finset.mul_prod_erase Finset.univ (F (a + Finsupp.single j 1)) (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (F a) (Finset.mem_univ j), ← mul_assoc]
  have htail : (∏ i ∈ Finset.univ.erase j, F (a + Finsupp.single j 1 : V →₀ ℕ) i) =
      ∏ i ∈ Finset.univ.erase j, F a i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [F, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hi).1]
  have hhead :
      ((a j + 1 : ℕ) : ℂ) • F (a + Finsupp.single j 1) j = X j * F a j := by
    simp only [F, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Nat.factorial_succ,
      Nat.cast_mul, smul_smul, pow_succ', mul_smul_comm]
    congr 1
    have hn : ((a j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    field_simp
  rw [htail]
  calc
    _ = (((a j + 1 : ℕ) : ℂ) • F (a + Finsupp.single j 1) j) *
        ∏ i ∈ Finset.univ.erase j, F a i := (smul_mul_assoc _ _ _).symm
    _ = _ := by rw [hhead]

/-- The coefficientwise partition derivative inserts the indicated
polynomial before the expectation. This identity holds for all orders. -/
theorem referenceUV_exponentialPartition_pderiv
    {V R A : Type*} [Fintype V] [CommRing R] [CommRing A]
    [Algebra ℂ R] [Algebra ℂ A] (E : R →ₗ[ℂ] A) (X : V → R) (j : V) :
    pderiv j (referenceUV_exponentialPartition E X) =
      referenceUV_exponentialPartition (E.comp (LinearMap.mulLeft ℂ (X j))) X := by
  ext a
  rw [coeff_pderiv]
  simp only [referenceUV_exponentialPartition, coeff_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply]
  rw [← exponentialPartition_insert_factor X a j, map_smul, Algebra.smul_def,
    map_natCast, Nat.cast_add, Nat.cast_one, mul_comm]

/-- At arbitrary insertion labels, an interaction equal to a sum of
products of paired source insertions differentiates the partition
series as a sum of mixed source derivatives. -/
theorem referenceUV_exponentialPartition_interactionDerivative
    {V R A P : Type*} [Fintype V] [CommRing R] [CommRing A]
    [Algebra ℂ R] [Algebra ℂ A] (E : R →ₗ[ℂ] A) (X : V → R)
    (j : V) (s : Finset P) (plus minus : P → V) (v : P → ℂ)
    (hX : X j = ∑ p ∈ s, v p • (X (plus p) * X (minus p))) :
    pderiv j (referenceUV_exponentialPartition E X) =
      ∑ p ∈ s, v p • pderiv (plus p) (pderiv (minus p) (referenceUV_exponentialPartition E X)) := by
  simp_rw [referenceUV_exponentialPartition_pderiv]
  ext a
  simp only [map_sum, LinearMap.map_smul_of_tower, referenceUV_exponentialPartition,
    coeff_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [hX, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_mul_assoc, map_smul]
  congr 2
  ac_rfl

end TiltedIsing.Impl.RG
