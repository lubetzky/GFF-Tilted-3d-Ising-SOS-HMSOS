-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVFormalSourceShellFlow
public import TiltedIsing.Impl.RG.ReferenceUVTorusPartitionDerivatives
import TiltedIsing.Impl.RG.ReferenceUVFiniteLogDerivative
import Mathlib.Tactic

/-! # Formal and finite logarithms at a given coefficient

The formal shell-step series uses the full logarithm. At the
square-free coefficient the finite logarithm in the spatial Wick
readout gives exactly the same value.
-/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The full logarithm agrees with the finite Taylor polynomial at
every coefficient of degree at most the truncation. -/
theorem referenceUV_formalSourceLog_coeff_eq_finiteLog {V A : Type*}
    [CommRing A] [Algebra ℂ A] [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    (Z : MvPowerSeries V A) (hZ : Z.constantCoeff = 1)
    (d : V →₀ ℕ) (m : ℕ) (hm : d.degree ≤ m) :
    coeff d (referenceUV_formalSourceLog Z) =
      coeff d (referenceUV_finiteLog m (Z-1)) := by
  classical
  let Y := Z-1
  have hY : Y.constantCoeff = 0 := by simp [Y, hZ]
  unfold referenceUV_formalSourceLog
  change coeff d ((PowerSeries.log A).subst Y) = _
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hY)]
  rw [finsum_eq_sum_of_support_subset (s := (Finset.range (m+1)).erase 0)]
  · simp only [referenceUV_finiteLog, map_sum, LinearMap.map_smul_of_tower]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk₀ : k ≠ 0 := (Finset.mem_erase.mp hk).1
    rw [PowerSeries.coeff_log, ite_eq_right hk₀,
      IsScalarTower.algebraMap_apply ℚ ℂ A, smul_eq_mul, ← Algebra.smul_def (R := ℂ)]
    congr 1
    push_cast
    rw [show k+1 = (k-1)+2 by omega, pow_add]
    norm_num
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_range]
    have hk₀ : k ≠ 0 := by
      intro hz
      subst k
      exact hk (by simp)
    refine ⟨hk₀, ?_⟩
    by_contra! hn
    have hz : coeff d (Y^k) = 0 :=
      coeff_eq_zero_of_constantCoeff_nilpotent (m := 1)
        (by rw [pow_one, hY]) (by omega)
    exact hk (by dsimp only; rw [hz, smul_zero])

/-- The formal logarithm differentiates to the normalized partition
derivative at every joint coupling/source coefficient. -/
theorem referenceUV_pderiv_formalSourceLog {V A : Type*}
    [CommRing A] [Algebra ℂ A] [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    (Z : (MvPowerSeries V A)ˣ) (hZ : (Z : MvPowerSeries V A).constantCoeff = 1) (i : V) :
    pderiv i (referenceUV_formalSourceLog (Z : MvPowerSeries V A)) =
      referenceUV_logDerivative Z i := by
  classical
  have hm : (Z : MvPowerSeries V A) * pderiv i (referenceUV_formalSourceLog Z) = pderiv i Z := by
    apply MvPowerSeries.ext
    intro a
    let m := a.degree+1
    refine Eq.trans ?_ (referenceUV_finiteLog_mul_pderiv_coeff i m _ hZ a (by omega))
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    congr 1
    rw [coeff_pderiv, coeff_pderiv]
    have hpa : p.1 + p.2 = a := by simpa using hp
    have hdeg : p.2.degree ≤ a.degree := Finsupp.degree_mono
      (hpa ▸ le_add_left (le_refl p.2))
    rw [referenceUV_formalSourceLog_coeff_eq_finiteLog _ hZ _ m]
    rw [map_add, Finsupp.degree_single]
    omega
  rw [referenceUV_logDerivative, ← hm, ← mul_assoc, Units.inv_mul, one_mul]

open Grassmann

/-- The full-label coefficient of the formal torus log is the same
normalized Gaussian cumulant as in the existing labeled-log readout. -/
theorem referenceUV_torusFormalSourceLog_fullLabel_eq_cumulant
    (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ)
    {d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i)) :
    ((coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (referenceUV_formalSourceLog (referenceUV_torusPartitionSeries L hL h N M P X heven)) :
      Algebra.even d) : Algebra d) =
      gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h N M)
        (fun i => referenceUV_externalSubstitution P (X i)) := by
  rw [referenceUV_formalSourceLog_coeff_eq_finiteLog _
    (referenceUV_torusPartitionSeries_constantCoeff L hL h N M P X heven)
    _ (Fintype.card V)]
  · exact referenceUV_torusLabeledLog_eq_cumulant L hL h N M P X heven
  · rw [Finsupp.degree_eq_sum]
    simp [referenceUV_labelIndex_apply]

/-- The Fourier coupling derivative of the same formal action used by the
shell step, written in the paired source directions of the potential. -/
theorem referenceUV_torusFormalSourceLog_couplingDerivative
    (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ)
    {d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i))
    (g : V) (plus minus : (ℤ × ℤ) → V) (vHat : (ℤ × ℤ) → ℂ)
    (hX : X g = referenceDensityTorusInteraction L hL M 1 vHat)
    (hp : ∀ p ∈ referenceDensityTorusDifferenceSet L hL M,
       X (plus p) = referenceDensityTorusDensityFourier L hL M true p)
    (hm : ∀ p ∈ referenceDensityTorusDifferenceSet L hL M,
       X (minus p) = referenceDensityTorusDensityFourier L hL M false (-p)) :
    let W := referenceUV_formalSourceLog (referenceUV_torusPartitionSeries L hL h N M P X heven)
    pderiv g W =
      ∑ p ∈ referenceDensityTorusDifferenceSet L hL M,
        (algebraMap ℂ (Algebra.even d) ((L : ℂ)^2 * vHat p)) •
          (pderiv (plus p) (pderiv (minus p) W) + pderiv (plus p) W * pderiv (minus p) W) := by
  let Z := referenceUV_torusPartitionUnit L hL h N M P X heven
  have hZ : (Z : MvPowerSeries V (Algebra.even d)) = referenceUV_torusPartitionSeries L hL h N M P X heven := by
    unfold Z referenceUV_torusPartitionUnit
    exact IsUnit.unit_spec _
  have hc : (Z : MvPowerSeries V (Algebra.even d)).constantCoeff = 1 :=
    hZ.symm ▸ referenceUV_torusPartitionSeries_constantCoeff L hL h N M P X heven
  have hd (i : V) :
      referenceUV_logDerivative Z i =
        pderiv i (referenceUV_formalSourceLog (referenceUV_torusPartitionSeries L hL h N M P X heven)) := by
    rw [← referenceUV_pderiv_formalSourceLog Z hc, hZ]
  dsimp [Z] at hd
  simpa only [hd] using referenceUV_torusPartitionUnit_couplingLog L hL h N M P X heven
    g plus minus vHat hX hp hm

end TiltedIsing.Impl.RG
