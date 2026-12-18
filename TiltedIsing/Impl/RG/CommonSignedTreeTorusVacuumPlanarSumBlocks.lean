-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchMatrix
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPatch
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! # Independent patch blocks on the original planar occurrences -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Matrix Lozenge
open scoped InnerProductSpace

/-- The black transformation acts separately at each input occurrence.
Shared sites in distinct inputs have distinct row and column indices. -/
@[expose] noncomputable def vacuumPlanarBlockPatch
    {V : Type*} [Fintype V] {n t : V → ℕ}
    (P : ∀ z, SelectedPatchSupport (n z) (t z)) (weight : LiquidHoneycombWeights) :
    Matrix (Σ z, Fin (n z)) (Σ z, Fin (n z)) ℂ :=
  Matrix.blockDiagonal' fun z => selectedPatchMatrix (P z) weight

/-- A black column is a finite combination confined to the original
endpoint that owns it. -/
theorem vacuumPlanarBlockPatch_mul_apply
    {V : Type*} [Fintype V] {n t : V → ℕ}
    (P : ∀ z, SelectedPatchSupport (n z) (t z)) (weight : LiquidHoneycombWeights)
    {I : Type*} (C : Matrix I (Σ z, Fin (n z)) ℂ) (i : I) (z : V) (j : Fin (n z)) :
    (C * vacuumPlanarBlockPatch P weight) i ⟨z,j⟩ =
      ∑ l, C i ⟨z,l⟩ * selectedPatchMatrix (P z) weight l j := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single z]
  · simp only [vacuumPlanarBlockPatch, Matrix.blockDiagonal'_apply_eq]
  · intro a _ haz
    simp [vacuumPlanarBlockPatch, Matrix.blockDiagonal'_apply', haz]
  · simp

/-- Squares of a row of the block transformation sum to at most three.
This is the bound needed for each deleted column of a bare history. -/
theorem vacuumPlanarBlockPatch_row_sq_le
    {V : Type*} [Fintype V] {n t : V → ℕ}
    (P : ∀ z, SelectedPatchSupport (n z) (t z)) (weight : LiquidHoneycombWeights)
    (i : Σ z, Fin (n z)) : ∑ j, ‖vacuumPlanarBlockPatch P weight i j‖ ^ 2 ≤ 3 := by
  rcases i with ⟨z,i⟩
  rw [Fintype.sum_sigma, Finset.sum_eq_single z]
  · simpa only [vacuumPlanarBlockPatch, Matrix.blockDiagonal'_apply_eq] using
      vacuumPlanar_selectedPatch_row_sq_le (P z) weight i
  · intro a _ haz
    simp [vacuumPlanarBlockPatch, Matrix.blockDiagonal'_apply', haz.symm]
  · simp

/-- The original endpoint determinants assemble to the determinant of
the actual block transformation. -/
theorem vacuumPlanarBlockPatch_det
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (P : ∀ z, SelectedPatchSupport (n z) (t z)) (weight : LiquidHoneycombWeights) :
    (vacuumPlanarBlockPatch P weight).det = ∏ z, (selectedPatchMatrix (P z) weight).det := by
  let A := vacuumPlanarBlockPatch P weight
  have htri : A.BlockTriangular Sigma.fst := by
    rintro ⟨z,i⟩ ⟨y,j⟩ h
    simp [A, vacuumPlanarBlockPatch, Matrix.blockDiagonal'_apply', ne_of_gt h]
  change A.det = _
  rw [htri.det_fintype]
  apply Finset.prod_congr rfl
  intro z _
  let e : Fin (n z) ≃ {u : (Σ y, Fin (n y)) // u.1 = z} :=
    { toFun := fun i => ⟨⟨z,i⟩,rfl⟩
      invFun := fun u => u.property ▸ u.val.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨y,i⟩, h⟩
        change y = z at h
        subst y
        rfl }
  have he : (A.toSquareBlock Sigma.fst z).submatrix e e = selectedPatchMatrix (P z) weight := by
    ext i j
    change vacuumPlanarBlockPatch P weight ⟨z,i⟩ ⟨z,j⟩ = _
    simp [vacuumPlanarBlockPatch]
  rw [← he, Matrix.det_submatrix_equiv_self]

end TiltedIsing.Impl.RG.Packet3

