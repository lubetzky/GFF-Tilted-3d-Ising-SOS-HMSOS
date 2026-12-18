-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVGaussianPartitionSeries
public import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! # Exact derivative of the finite logarithm

The geometric remainder records the precise truncation error. It
vanishes for a nilpotent increment and begins in degree m for an
increment of strictly positive formal order.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Differentiating the order-m logarithm gives the first m terms of
the inverse geometric series times the derivative of its increment. -/
theorem referenceUV_derivation_finiteLog {A : Type*} [CommRing A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (m : ℕ) (x : A) :
    D (referenceUV_finiteLog m x) =
      (∑ k ∈ Finset.range m, (-x) ^ k) * D x := by
  classical
  have hindex : (Finset.range (m + 1)).erase 0 =
      (Finset.range m).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hk, hm⟩
      exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [referenceUV_finiteLog, hindex, Finset.sum_map, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Function.Embedding.coeFn_mk, Nat.succ_sub_one, Derivation.map_smul,
    Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  have hk : ((k.succ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hc : (((-1 : ℂ) ^ k / (k.succ : ℂ)) * (k.succ : ℂ)) = (-1 : ℂ) ^ k :=
    div_mul_cancel₀ _ hk
  rw [Algebra.smul_def, ← map_natCast (algebraMap ℂ A) k.succ, ← mul_assoc, ← map_mul, hc,
    map_pow, map_neg, map_one, neg_pow]
  ring

/-- Multiplying the logarithmic derivative by the partition element
eliminates the finite geometric sum and displays its remainder. -/
theorem referenceUV_finiteLog_mul_derivation {A : Type*} [CommRing A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (m : ℕ) (x : A) :
    (1 + x) * D (referenceUV_finiteLog m x) = (1 - (-x) ^ m) * D x := by
  rw [referenceUV_derivation_finiteLog, ← mul_assoc, mul_comm (1 + x)]
  simpa using congrArg (fun y => y * D x) (geom_sum_mul_neg (-x) m)

/-- With nilpotent increment the finite log satisfies the exact
logarithmic derivative identity. -/
theorem referenceUV_finiteLog_mul_derivation_of_pow_zero {A : Type*} [CommRing A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (m : ℕ) (x : A) (hx : x ^ m = 0) :
    (1 + x) * D (referenceUV_finiteLog m x) = D x := by
  rw [referenceUV_finiteLog_mul_derivation, neg_pow, hx, mul_zero, sub_zero, one_mul]

/-- In formal coupling or source variables the identity applies directly
to the coefficient-valued Gaussian partition series. -/
theorem referenceUV_finiteLog_mul_pderiv {V A : Type*} [CommRing A] [Algebra ℂ A]
    (i : V) (m : ℕ) (Z : MvPowerSeries V A) :
    Z * MvPowerSeries.pderiv i (referenceUV_finiteLog m (Z - 1)) =
      (1 - (1 - Z) ^ m) * MvPowerSeries.pderiv i Z := by
  have h := referenceUV_finiteLog_mul_derivation
    ((MvPowerSeries.pderiv (R := A) i).restrictScalars ℂ) m (Z - 1)
  have he : 1 + (Z - 1) = Z := by ring
  simpa only [he, Derivation.restrictScalars_apply, neg_sub, map_sub,
    MvPowerSeries.pderiv_one, sub_zero] using h

/-- At every fixed formal coefficient, a truncation above its total
degree already satisfies the logarithmic derivative identity exactly. -/
theorem referenceUV_finiteLog_mul_pderiv_coeff
    {V A : Type*} [CommRing A] [Algebra ℂ A]
    (i : V) (m : ℕ) (Z : MvPowerSeries V A) (hZ : MvPowerSeries.constantCoeff Z = 1)
    (α : V →₀ ℕ) (hm : Finsupp.degree α < m) :
    MvPowerSeries.coeff α (Z * MvPowerSeries.pderiv i (referenceUV_finiteLog m (Z - 1))) =
      MvPowerSeries.coeff α (MvPowerSeries.pderiv i Z) := by
  classical
  rw [referenceUV_finiteLog_mul_pderiv, sub_mul, one_mul, map_sub]
  have H : MvPowerSeries.coeff α ((1 - Z) ^ m * MvPowerSeries.pderiv i Z) = 0 := by
    rw [MvPowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have he := Finset.mem_antidiagonal.mp hp
    have hle : Finsupp.degree p.1 ≤ Finsupp.degree α :=
      Finsupp.degree_mono (he ▸ le_add_right (le_refl p.1))
    have hn : 1 + Finsupp.degree p.1 ≤ m := by omega
    rw [MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent
      (m := 1) (by simp [hZ]) hn, zero_mul]
  rw [H, sub_zero]

/-- The actual finite-probe partition series has unit constant
coefficient. Its scalar interaction contributions occur at positive
formal degree. -/
theorem referenceUV_gaussianPartitionSeries_constantCoeff
    {n d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (C : Matrix (Fin n) (Fin n) ℂ)
    (X : V → GaussianExternalAlgebra n d)
    (hX : ∀ i, Grassmann.parityMap _ (X i) = X i) :
    MvPowerSeries.constantCoeff (referenceUV_gaussianPartitionSeries C X hX) = 1 := by
  have he : referenceUV_labelIndex (∅ : Finset V) = 0 := by
    ext i
    simp
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← he,
    referenceUV_gaussianPartitionSeries_squarefree]
  apply Subtype.ext
  change externalCovarianceFunctional C (((∅ : Finset V).sort (· ≤ ·)).map X).prod = 1
  rw [← gaussianOccurrenceLift_jointMoment, gaussianJointMoment_empty]

end TiltedIsing.Impl.RG
