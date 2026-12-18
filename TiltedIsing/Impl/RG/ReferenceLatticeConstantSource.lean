-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeCarrier
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

open scoped BigOperators
open Classical

namespace TiltedIsing.Impl.RG

/-- Fourier coefficients of a constant source on the carrier. -/
noncomputable def referenceLatticeConstantSource (D : ReferenceLatticeCarrierDatum)
    (z : ℂ) (p : ℤ × ℤ) : ℂ :=
  if p = 0 then D.volume * z else 0

/-- The finite constant-source chiral factor, written as a product over retained modes. -/
noncomputable def referenceLatticeConstantSourceFactor (D : ReferenceLatticeCarrierDatum)
    (ω : Bool) (z : ℂ) : ℂ :=
  ∏ k : ReferenceLatticeCarrierMode D, (1 - z * D.multiplier ω k)

/-- A constant source reduces the carrier chiral determinant to its diagonal product. -/
theorem referenceLatticeCarrierChiralPartition_constantSource
    (D : ReferenceLatticeCarrierDatum) (ω : Bool) (z : ℂ) :
    referenceLatticeCarrierChiralPartition D ω (referenceLatticeConstantSource D z) =
      referenceLatticeConstantSourceFactor D ω z := by
  rw [referenceLatticeCarrierChiralPartition_eq_det]
  have hmat : 1 - referenceLatticeCarrierCovarianceMatrix D ω *
      referenceLatticeCarrierMultiplicationMatrix D (referenceLatticeConstantSource D z) =
      Matrix.diagonal (fun i => 1 - z * D.multiplier ω (referenceLatticeCarrierEnumeration D i)) := by
    ext i j
    rw [Matrix.sub_apply, referenceLatticeCarrierCovarianceMatrix, Matrix.diagonal_mul]
    by_cases hij : i = j
    · subst j
      simp [referenceLatticeCarrierMultiplicationMatrix, referenceLatticeConstantSource,
        D.densityNorm_eq, pow_two, D.volume_ne_zero]
      field_simp [D.volume_ne_zero]
      <;> ring
    · have hne : (referenceLatticeCarrierEnumeration D i).1 ≠
          (referenceLatticeCarrierEnumeration D j).1 := by
        intro he
        apply hij
        apply (referenceLatticeCarrierEnumeration D).injective
        exact Subtype.ext he
      simp [referenceLatticeCarrierMultiplicationMatrix, referenceLatticeConstantSource,
        hij, sub_ne_zero.mpr hne]
  rw [hmat, Matrix.det_diagonal]
  unfold referenceLatticeConstantSourceFactor
  exact (Fintype.prod_equiv (referenceLatticeCarrierEnumeration D) _ _ (fun _ => rfl))

/-- The constant-source determinant as a finite polynomial in the source. -/
noncomputable def referenceLatticeConstantSourcePolynomial (D : ReferenceLatticeCarrierDatum)
    (ω : Bool) : Polynomial ℂ :=
  ∏ k : ReferenceLatticeCarrierMode D, (1 - Polynomial.C (D.multiplier ω k) * Polynomial.X)

/-- Evaluating the finite polynomial gives the carrier's constant-source partition. -/
theorem referenceLatticeConstantSourcePolynomial_eval
    (D : ReferenceLatticeCarrierDatum) (ω : Bool) (z : ℂ) :
    (referenceLatticeConstantSourcePolynomial D ω).eval z =
      referenceLatticeCarrierChiralPartition D ω (referenceLatticeConstantSource D z) := by
  rw [referenceLatticeCarrierChiralPartition_constantSource]
  simp only [referenceLatticeConstantSourcePolynomial, referenceLatticeConstantSourceFactor,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, mul_comm]

end TiltedIsing.Impl.RG
