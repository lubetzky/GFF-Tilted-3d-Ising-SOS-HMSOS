-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVFormalLogReadout
import Mathlib.Tactic

/-! # Joint trace and product coefficients of the coupling derivative

The two source derivatives open marked slots on a single incoming
coefficient or on two independent coefficients. Their exact repeated
source multiplicities are supplied by formal differentiation.
-/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The formal readout of a trace and a product at the same joint
multi-index. Both shifted indices carry the derivative multiplicities,
including when the two directions coincide. -/
theorem referenceUV_coeff_formalTraceProduct {V A : Type*} [DecidableEq V] [CommRing A]
    (W : MvPowerSeries V A) (a : V →₀ ℕ) (p m : V) :
    coeff a (pderiv p (pderiv m W) + pderiv p W * pderiv m W) =
      coeff (a + Finsupp.single p 1 + Finsupp.single m 1) W *
        (((a + Finsupp.single p 1 : V →₀ ℕ) m + 1 : ℕ) : A) * ((a p + 1 : ℕ) : A) +
      ∑ b ∈ Finset.HasAntidiagonal.antidiagonal a,
        coeff (b.1 + Finsupp.single p 1) W * ((b.1 p + 1 : ℕ) : A) *
        (coeff (b.2 + Finsupp.single m 1) W * ((b.2 m + 1 : ℕ) : A)) := by
  rw [map_add, coeff_pderiv, coeff_pderiv, coeff_mul]
  simp only [coeff_pderiv, Nat.cast_add, Nat.cast_one]

open Grassmann

/-- Opening the product at a single coupling label gives the mixed
logarithmic derivative and the product of the two marked derivatives.
The two factors may be individual density insertions at fixed positions. -/
theorem referenceUV_torusFormalSourceLog_pderiv_of_product
    (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ)
    {d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i)) (g p m : V)
    (hproduct : X g = X p * X m) :
    let W := referenceUV_formalSourceLog (referenceUV_torusPartitionSeries L hL h N M P X heven)
    pderiv g W = pderiv p (pderiv m W) + pderiv p W * pderiv m W := by
  intro W
  let Z := referenceUV_torusPartitionUnit L hL h N M P X heven
  have hZ : (Z : MvPowerSeries V (Algebra.even d)) =
      referenceUV_torusPartitionSeries L hL h N M P X heven := by
    unfold Z referenceUV_torusPartitionUnit
    exact IsUnit.unit_spec _
  have h0 : (Z : MvPowerSeries V (Algebra.even d)).constantCoeff = 1 := by
    rw [hZ, referenceUV_torusPartitionSeries_constantCoeff]
  have hlog (i : V) : pderiv i W = referenceUV_logDerivative Z i := by
    unfold W
    rw [← hZ]
    exact referenceUV_pderiv_formalSourceLog Z h0 i
  have hd := referenceUV_torusPartitionSeries_pderiv_of_product L hL h N M P X heven g p m hproduct
  rw [← hZ] at hd
  rw [hlog g, hlog m, hlog p, ← referenceUV_mixed_logDerivative, referenceUV_logDerivative, hd]

/-- The contribution obtained by opening a bare coupling label has
exactly the mixed trace and product multiplicities at every joint
order, including repeated source directions. -/
theorem referenceUV_torusFormalSourceLog_coeff_productSlot
    (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ)
    {d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i)) (g p m : V)
    (hproduct : X g = X p * X m) (a : V →₀ ℕ) :
    let W := referenceUV_formalSourceLog (referenceUV_torusPartitionSeries L hL h N M P X heven)
    coeff (a + Finsupp.single g 1) W * ((a g + 1 : ℕ) : Algebra.even d) =
      coeff (a + Finsupp.single p 1 + Finsupp.single m 1) W *
        (((a + Finsupp.single p 1 : V →₀ ℕ) m + 1 : ℕ) : Algebra.even d) *
        ((a p + 1 : ℕ) : Algebra.even d) +
      ∑ b ∈ Finset.HasAntidiagonal.antidiagonal a,
        coeff (b.1 + Finsupp.single p 1) W * ((b.1 p + 1 : ℕ) : Algebra.even d) *
          (coeff (b.2 + Finsupp.single m 1) W * ((b.2 m + 1 : ℕ) : Algebra.even d)) := by
  intro W
  have h := referenceUV_torusFormalSourceLog_pderiv_of_product L hL h N M P X heven g p m hproduct
  change pderiv g W = _ at h
  have hcoeff := congrArg (coeff a) h
  simpa only [coeff_pderiv, referenceUV_coeff_formalTraceProduct, Nat.cast_add, Nat.cast_one] using hcoeff

/-- On one ambient carrier the coefficient of the actual formal
coupling derivative is the sum of the opposite-source traces and
products at their shifted indices. -/
theorem referenceUV_torusFormalSourceLog_couplingDerivative_coeff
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
       X (minus p) = referenceDensityTorusDensityFourier L hL M false (-p))
    (a : V →₀ ℕ) :
    let W := referenceUV_formalSourceLog (referenceUV_torusPartitionSeries L hL h N M P X heven)
    coeff (a + Finsupp.single g 1) W * ((a g + 1 : ℕ) : Algebra.even d) =
      ∑ k ∈ referenceDensityTorusDifferenceSet L hL M,
        let p := plus k
        let m := minus k
        (algebraMap ℂ (Algebra.even d) ((L : ℂ)^2 * vHat k)) •
          (coeff (a + Finsupp.single p 1 + Finsupp.single m 1) W *
            (((a + Finsupp.single p 1 : V →₀ ℕ) m + 1 : ℕ) : Algebra.even d) *
            ((a p + 1 : ℕ) : Algebra.even d) +
            ∑ b ∈ Finset.HasAntidiagonal.antidiagonal a,
              coeff (b.1 + Finsupp.single p 1) W * ((b.1 p + 1 : ℕ) : Algebra.even d) *
              (coeff (b.2 + Finsupp.single m 1) W * ((b.2 m + 1 : ℕ) : Algebra.even d))) := by
  intro W
  have hderiv := referenceUV_torusFormalSourceLog_couplingDerivative L hL h N M P X heven
    g plus minus vHat hX hp hm
  change pderiv g W = _ at hderiv
  have hc := congrArg (coeff a) hderiv
  simpa only [map_sum, map_smul, referenceUV_coeff_formalTraceProduct, coeff_pderiv, Nat.cast_add,
    Nat.cast_one] using hc

end TiltedIsing.Impl.RG
