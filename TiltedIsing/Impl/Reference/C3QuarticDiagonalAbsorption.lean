-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldAbsorptionLimit
import Mathlib.Tactic.Ring

/-! # Diagonal kinetic absorption with slow fields retained -/

public section

open scoped Matrix

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Diagonal compensation acts on each external leg by the inverse of the
same mode denominator that dresses the internal covariance. The quadratic
in the surviving fields carries one inverse denominator. This identity
also holds when individual entries of the shell covariance vanish. -/
theorem packet7C3_diagonalAbsorption {m : ℕ} (d k : Fin m → ℂ) (Z : Algebra m)
    (h : ∀ i, 1 + k i * d i ≠ 0) :
    let a i := 1 + k i * d i
    let R := firstStepGaussianLinearGeneratorMap (Matrix.diagonal fun i => (a i)⁻¹)
      (Matrix.diagonal fun i => (a i)⁻¹)
    finiteVolumeShellMoment (Matrix.diagonal d) LinearMap.id LinearMap.id
        (Z * bilinearExp m (Matrix.diagonal k)) =
      (∏ i, a i) • (bilinearExp m (Matrix.diagonal fun i => k i / a i) *
        finiteVolumeShellMoment (Matrix.diagonal fun i => d i / a i) LinearMap.id R Z) := by
  intro a R
  have hA : 1 + (Matrix.diagonal k)ᵀ * Matrix.diagonal d = Matrix.diagonal a := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
      ← Matrix.diagonal_add]
  have hB : 1 + Matrix.diagonal d * (Matrix.diagonal k)ᵀ = Matrix.diagonal a := by
    have hComm : Matrix.diagonal d * Matrix.diagonal k = Matrix.diagonal k * Matrix.diagonal d := by
      simp only [Matrix.diagonal_mul_diagonal, mul_comm]
    rw [Matrix.diagonal_transpose, hComm]
    simpa only [Matrix.diagonal_transpose] using hA
  have hInv : (Matrix.diagonal a)⁻¹ = Matrix.diagonal (fun i => (a i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i => mul_inv_cancel₀ (h i))
  have hD : (1 + (Matrix.diagonal k)ᵀ * Matrix.diagonal d).det ≠ 0 := by
    rw [hA, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => h i
  have hCov : Matrix.diagonal d * (Matrix.diagonal a)⁻¹ =
      Matrix.diagonal (fun i => d i / a i) := by
    rw [hInv, Matrix.diagonal_mul_diagonal]
    rfl
  have hK : Matrix.diagonal k - Matrix.diagonal k *
        (Matrix.diagonal fun i => d i / a i)ᵀ * Matrix.diagonal k =
      Matrix.diagonal (fun i => k i / a i) := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_sub]
    apply congrArg Matrix.diagonal
    funext i
    change k i - (k i * (d i / a i)) * k i = k i / a i
    dsimp only [a]
    field_simp [h i]
    <;> ring
  have H := Packet3.vacuumPlanarSpatial_absorbField_of_denominator
    (Matrix.diagonal d) (Matrix.diagonal k) Z hD
  dsimp only at H
  rw [hA, hB, hCov, hK, Matrix.diagonal_transpose, hInv, Matrix.det_diagonal] at H
  exact H

end TiltedIsing.Impl.Reference
