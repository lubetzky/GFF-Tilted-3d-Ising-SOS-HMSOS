-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureMatchingEquiv
public import TiltedIsing.Impl.Dimers.TorusPressureMatchingDet

import Mathlib.Tactic

/-!
# Determinant expansion by square-torus matchings

This module expands each seam-twisted Kasteleyn determinant as a signed sum
over the already proved orientation-matching carrier (§5.1 [`sec:fat-determinant`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG
open scoped BigOperators

/-- The row-permutation term in the determinant expansion of a twisted
square-torus Kasteleyn matrix. -/
noncomputable def squareTorusDeterminantPermutationTerm (n : ℕ)
    (w : LiquidHoneycombWeights) (α β : ℂ)
    (σ : Equiv.Perm (ZMod (n + 3) × ZMod (n + 3))) : ℂ :=
  (Equiv.Perm.sign σ : ℂ) *
    ∏ q, squareTorusTwistedKasteleynMatrix n w α β q (σ q)

/-- The generic row-ordered determinant expansion over a finite index type. -/
theorem matrix_det_eq_sum_perm_rows {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) :
    K.det = ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i, K i (σ i) := by
  rw [← Matrix.det_transpose K, Matrix.det_apply']
  rfl

/-- A permutation with a non-neighbor row has a zero determinant monomial. -/
theorem squareTorusTwistedKasteleynMatrix_permProduct_eq_zero_of_not_supported
    (n : ℕ) (w : LiquidHoneycombWeights) (α β : ℂ)
    (σ : Equiv.Perm (ZMod (n + 3) × ZMod (n + 3)))
    (hs : ¬ squareTorusPermSupported n σ) :
    (∏ q, squareTorusTwistedKasteleynMatrix n w α β q (σ q)) = 0 := by
  classical
  obtain ⟨q, hq⟩ := not_forall.mp hs
  have hno : ∀ i : Fin 3, σ q ≠ q + squareTorusFourierOffset n i := by
    intro i hi
    exact hq ⟨i, hi⟩
  have h0 : σ q ≠ q := by
    have hzero : q + squareTorusFourierOffset n 2 = q := by
      ext <;> simp [squareTorusFourierOffset]
    intro h
    apply hno 2
    rw [hzero]
    exact h
  have h1 : σ q ≠ q + (1, 0) := by
    simpa [squareTorusFourierOffset] using hno 1
  have h2 : σ q ≠ q + (0, 1) := by
    simpa [squareTorusFourierOffset] using hno 0
  have hentry :
      squareTorusTwistedKasteleynMatrix n w α β q (σ q) = 0 := by
    simp [squareTorusTwistedKasteleynMatrix, h0, h1, h2]
  exact Finset.prod_eq_zero (Finset.mem_univ q) hentry

/-- An unsupported permutation contributes zero to the twisted determinant. -/
theorem squareTorusDeterminantPermutationTerm_eq_zero_of_not_supported
    (n : ℕ) (w : LiquidHoneycombWeights) (α β : ℂ)
    (σ : Equiv.Perm (ZMod (n + 3) × ZMod (n + 3)))
    (hs : ¬ squareTorusPermSupported n σ) :
    squareTorusDeterminantPermutationTerm n w α β σ = 0 := by
  simp [squareTorusDeterminantPermutationTerm,
    squareTorusTwistedKasteleynMatrix_permProduct_eq_zero_of_not_supported
      n w α β σ hs]

/-- Each twisted Kasteleyn determinant is the signed matching sum with its
two seam characters. -/
theorem squareTorusTwistedKasteleynMatrix_det_eq_matchingSum
    (n : ℕ) (w : LiquidHoneycombWeights) (α β : ℂ) :
    Matrix.det (squareTorusTwistedKasteleynMatrix n w α β) =
      ∑ M : SquareTorusOrientationMatching n,
        (Equiv.Perm.sign (squareTorusOrientationMatchingPerm M) : ℂ) *
          (squareTorusMatchingWeight w M : ℂ) *
          (∏ q, squareTorusMatchingXSeamFactor n α M q) *
          (∏ q, squareTorusMatchingYSeamFactor n β M q) := by
  classical
  let P := squareTorusPermSupported n
  let f := squareTorusDeterminantPermutationTerm n w α β
  let e := squareTorusSupportedPermMatchingEquiv n
  rw [matrix_det_eq_sum_perm_rows]
  change (∑ σ, f σ) = _
  rw [← Fintype.sum_subtype_add_sum_subtype P f]
  have hbad : (∑ σ : {σ : Equiv.Perm
      (ZMod (n + 3) × ZMod (n + 3)) // ¬ P σ}, f σ.val) = 0 := by
    apply Fintype.sum_eq_zero
    intro σ
    exact squareTorusDeterminantPermutationTerm_eq_zero_of_not_supported
      n w α β σ.val σ.property
  rw [hbad, add_zero]
  apply Fintype.sum_equiv e
  intro σ
  have hperm : squareTorusOrientationMatchingPerm (e σ) = σ.val := by
    exact congrArg Subtype.val (e.left_inv σ)
  simp only [f, squareTorusDeterminantPermutationTerm]
  rw [← hperm]
  rw [squareTorusTwistedKasteleynMatrix_matchingProduct]
  ring

end TiltedIsing.Impl.Dimers

end
