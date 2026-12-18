-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSource
public import TiltedIsing.Impl.RG.ReferenceLatticeOddTrace
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Classical

namespace TiltedIsing.Impl.RG

/-- Inversion permutes the modes retained by a radial cutoff. -/
noncomputable def referenceLatticeRetainedInversion (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) :
    Equiv.Perm (ReferenceLatticeRetainedMode χ B hB N) where
  toFun k := ⟨referenceLatticeInversion k.1, by
    simpa [referenceLatticeRetainedModeSet, referenceLatticeCutoffMultiplier_inversion] using k.2⟩
  invFun k := ⟨referenceLatticeInversion k.1, by
    simpa [referenceLatticeRetainedModeSet, referenceLatticeCutoffMultiplier_inversion] using k.2⟩
  left_inv k := by apply Subtype.ext; exact referenceLatticeInversion_involutive k.1
  right_inv k := by apply Subtype.ext; exact referenceLatticeInversion_involutive k.1

/-- The finite constant-source determinant is even, by central inversion of the modes. -/
theorem referenceLatticeConstantSourceFactor_even (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (z : ℂ) :
    referenceLatticeConstantSourceFactor (referenceLatticeDatum χ B hB N) ω (-z) =
      referenceLatticeConstantSourceFactor (referenceLatticeDatum χ B hB N) ω z := by
  unfold referenceLatticeConstantSourceFactor
  let e := referenceLatticeRetainedInversion χ B hB N
  apply Fintype.prod_equiv e
  intro k
  change 1 - (-z) * referenceLatticePropagatorMultiplier χ B hB N ω k =
    1 - z * referenceLatticePropagatorMultiplier χ B hB N ω (e k)
  have h : referenceLatticePropagatorMultiplier χ B hB N ω (e k) =
      -referenceLatticePropagatorMultiplier χ B hB N ω k := by
    change referenceLatticeRawPropagatorMultiplier χ B N ω (referenceLatticeInversion k.1) =
      -referenceLatticeRawPropagatorMultiplier χ B N ω k.1
    exact referenceLatticeRawPropagatorMultiplier_inversion χ B N ω k.1
  rw [h]
  ring

/-- Every odd coefficient of the finite constant-source polynomial vanishes. -/
theorem referenceLatticeConstantSourcePolynomial_odd_coeff (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
    (r : ℕ) (hr : Odd r) :
    (referenceLatticeConstantSourcePolynomial (referenceLatticeDatum χ B hB N) ω).coeff r = 0 := by
  let P := referenceLatticeConstantSourcePolynomial (referenceLatticeDatum χ B hB N) ω
  have heq : P.comp (Polynomial.C (-1) * Polynomial.X) = P := by
    apply Polynomial.funext
    intro z
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      neg_one_mul]
    change _ = _
    rw [referenceLatticeConstantSourcePolynomial_eval, referenceLatticeConstantSourcePolynomial_eval,
      referenceLatticeCarrierChiralPartition_constantSource,
      referenceLatticeCarrierChiralPartition_constantSource]
    exact referenceLatticeConstantSourceFactor_even χ B hB N ω z
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff r) heq
  rw [Polynomial.comp_C_mul_X_coeff, hr.neg_one_pow] at hc
  linear_combination -hc / 2

end TiltedIsing.Impl.RG
