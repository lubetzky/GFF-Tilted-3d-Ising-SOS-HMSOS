-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatch
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeBorder
import Mathlib.Tactic

/-! # Apply the full pressure patch on the row side of a hard mix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix

/-- Row-side border multiplication preserves the cofactor times the
full patch determinant. At a hard column mask this is the side on
which a complete stencil stays intact. There is no invertibility
condition on the patch or the surviving minor. -/
theorem vacuumFirstChange_borderedMinor_left_mul_det
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (rows cols : I ⊕ J ≃ K) (C A : Matrix K K ℂ) :
    let E : Matrix K J ℂ := fun i j => if i = rows (.inr j) then 1 else 0
    let F : Matrix J K ℂ := fun i j => if j = cols (.inr i) then 1 else 0
    ‖(fromBlocks (A * C) (A * E) F 0).det‖ =
      ‖(C.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl)).det‖ * ‖A.det‖ := by
  intro E F
  have h := vacuumFirstChange_borderedMinor_mul_det cols rows Cᵀ Aᵀ
  change ‖(fromBlocks (Cᵀ * Aᵀ) Fᵀ (Eᵀ * Aᵀ) 0).det‖ =
    ‖(Cᵀ.submatrix (cols ∘ Sum.inl) (rows ∘ Sum.inl)).det‖ * ‖Aᵀ.det‖ at h
  rw [← det_transpose (fromBlocks (A * C) (A * E) F (0 : Matrix J J ℂ)),
    fromBlocks_transpose, transpose_mul, transpose_mul, transpose_zero]
  rwa [← transpose_submatrix, det_transpose, det_transpose] at h

/-- The left multiplication of the exact hard mix reduces to the
two stencil-multiplied branches. The forest interpolation is
preserved by the endpoint-local patch. -/
theorem vacuumFirstChange_leftPatch_hardMix
    {I V : Type*} [Fintype I] (b w : I → V)
    (A C P : Matrix I I ℂ) (hA : ∀ i k, A i k ≠ 0 → b i = b k)
    (keep : I → Bool) (ρ : V → V → ℂ) :
    let mixed : Matrix I I ℂ := Matrix.of fun i j => if keep j then P i j else C i j
    A * (Matrix.of fun i j => ρ (b i) (w j) * mixed i j) =
      Matrix.of fun i j => ρ (b i) (w j) * (if keep j then (A * P) i j else (A * C) i j) := by
  intro mixed
  exact vacuumFirstChange_patchMul_mixedInterpolation b w A P C hA keep ρ

end TiltedIsing.Impl.RG.Packet3

