-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Grassmann.Even
public import TiltedIsing.Impl.RG.ReferenceUVFormalLog
import Mathlib.Tactic

/-! # The nilpotent logarithm of a scalar-normalized partition element -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The scalar coefficient of the unit monomial. -/
theorem referenceUV_scalarPart_one (n : ℕ) : grassmannScalarPart n 1 = 1 := by
  rw [← monomialBasis_empty n]
  simp [grassmannScalarPart]

/-- Divide out the scalar part and remove the unit term. -/
@[expose] noncomputable def referenceUV_normalizedIncrement {n : ℕ} (Z : Algebra.even n) :
    Algebra.even n :=
  (grassmannScalarPart n (Z : Algebra n))⁻¹ • Z - 1

/-- On the nonzero-scalar domain the normalized increment has vanishing
scalar part, regardless of how the original scalar term was produced. -/
theorem referenceUV_normalizedIncrement_zeroScalar {n : ℕ} (Z : Algebra.even n)
    (hZ : grassmannScalarPart n (Z : Algebra n) ≠ 0) :
    grassmannScalarPart n (referenceUV_normalizedIncrement Z : Algebra n) = 0 := by
  rw [referenceUV_normalizedIncrement, Subalgebra.coe_sub, Subalgebra.coe_smul,
    Subalgebra.coe_one, map_sub, map_smul, referenceUV_scalarPart_one, smul_eq_mul,
    inv_mul_cancel₀ hZ, sub_self]

/-- The scalar-normalized increment is nilpotent in the commutative
coefficient ring. The bound counts the positive even basis monomials. -/
theorem referenceUV_normalizedIncrement_pow_eq_zero {n : ℕ} (Z : Algebra.even n)
    (hZ : grassmannScalarPart n (Z : Algebra n) ≠ 0) :
    referenceUV_normalizedIncrement Z ^ ((grassmannEvenPositiveSupports n).card + 1) = 0 := by
  apply Subtype.ext
  rw [Subalgebra.coe_pow, Subalgebra.coe_zero]
  exact grassmannEven_zeroScalar_pow _
    (referenceUV_normalizedIncrement Z).property (referenceUV_normalizedIncrement_zeroScalar Z hZ)

/-- The Grassmann part of the log at fixed scalar parameters. -/
@[expose] noncomputable def referenceUV_scalarNormalizedLog {n : ℕ} (Z : Algebra.even n) :
    Algebra.even n :=
  referenceUV_finiteLog (grassmannEvenPositiveSupports n).card
    (referenceUV_normalizedIncrement Z)

/-- Any larger truncation gives the same exact logarithm. The scalar log
can be treated separately, when an actual scalar branch is required. -/
theorem referenceUV_scalarNormalizedLog_eq_finiteLog {n : ℕ} (Z : Algebra.even n)
    (hZ : grassmannScalarPart n (Z : Algebra n) ≠ 0)
    (N : ℕ) (hN : (grassmannEvenPositiveSupports n).card ≤ N) :
    referenceUV_scalarNormalizedLog Z = referenceUV_finiteLog N
      (referenceUV_normalizedIncrement Z) :=
  (referenceUV_finiteLog_eq_of_pow_zero _ hN
    (referenceUV_normalizedIncrement_pow_eq_zero Z hZ)).symm

end TiltedIsing.Impl.RG
