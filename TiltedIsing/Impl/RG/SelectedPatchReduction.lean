-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchMatrix
import Mathlib.Tactic

/-! # Identity-row deletion for the actual patch product

See the proof of Proposition 5.5 [`prop:fat_pattern`]. The determinant reduction is an exact equality, including
the empty residual minor. The residual entries remain actual restrictions
of `K_I G_S`, not a separately postulated Gram matrix.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Indices retained after deleting all interior identity rows and the
columns with the same indices, the proof of Proposition 5.5 [`prop:fat_pattern`]. -/
abbrev SelectedPatchSupport.Residual {n t : ℕ} (S : SelectedPatchSupport n t) :=
  {i : Fin n // ¬ S.IsInterior i}

noncomputable instance selectedPatchResidualFintype {n t : ℕ} (S : SelectedPatchSupport n t) :
    Fintype S.Residual := by
  classical
  exact Subtype.fintype _

/-- The actual surviving principal minor. Interior rows have their unit
entry at the corresponding column, so no row or column permutation sign
is introduced by simultaneous deletion. -/
@[expose] noncomputable def selectedPatchResidualMatrix {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) :
    Matrix S.Residual S.Residual ℂ :=
  (selectedPatchMatrix S w * selectedPatchGreenMatrix S w).submatrix Subtype.val Subtype.val

/-- Deleting any collection of identity rows leaves exactly the
complementary principal determinant. -/
theorem selectedPatch_det_delete_identity {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (p : Fin n → Prop) (hp : ∀ i, p i → ∀ j, M i j = if i = j then 1 else 0) :
    M.det = (M.submatrix (fun i : {i // ¬p i} => i.val) Subtype.val).det := by
  classical
  rw [Matrix.twoBlockTriangular_det' M p]
  · have he : Matrix.toSquareBlockProp M p = 1 := by
      ext i j
      simp [Matrix.toSquareBlockProp, Matrix.toBlock, hp i.val i.property,
        Matrix.one_apply, Subtype.ext_iff]
    rw [he, Matrix.det_one, one_mul]
    rfl
  · intro i hi j hj
    have hij : i ≠ j := fun he => hj (he ▸ hi)
    simp [hp i hi j, hij]

/-- The source's identity-row expansion for `K_I G_S`, proved from the
actual interior rows rather than assumed as extra data. -/
theorem selectedPatch_det_eq_residual {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) :
    (selectedPatchMatrix S w * selectedPatchGreenMatrix S w).det =
      (selectedPatchResidualMatrix S w).det := by
  exact selectedPatch_det_delete_identity _ S.IsInterior
    (fun i hi j => selectedPatchMatrix_mul_interior S w i j hi)

/-- The product determinant identity tied to the residual minor. -/
theorem selectedPatch_det_mul_green {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) :
    (selectedPatchMatrix S w).det * (selectedPatchGreenMatrix S w).det =
      (selectedPatchResidualMatrix S w).det := by
  rw [← Matrix.det_mul, selectedPatch_det_eq_residual]

end TiltedIsing.Impl.RG
