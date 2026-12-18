-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Extend a vacuum minor by its deleted rows and columns -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix

private theorem norm_det_submatrix_equiv
    {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (r c : I ≃ K) (M : Matrix K K ℂ) :
    ‖(M.submatrix r c).det‖ = ‖M.det‖ := by
  let p := r.symm.trans c
  have he : c = r.trans p := by ext i; simp [p]
  rw [he]
  change ‖((M.submatrix id p).submatrix r r).det‖ = _
  rw [det_submatrix_equiv_self, det_permute', norm_mul]
  have hsign : ‖((Equiv.Perm.sign p : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]
  rw [hsign, one_mul]

/-- Adjoin unit columns at the deleted rows and unit rows at the deleted
columns, then multiply by the full patch on the original columns. The
absolute determinant is the untransformed surviving minor times the
full patch determinant. The two deletions may be independent. -/
theorem vacuumFirstChange_borderedMinor_mul_det
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (rows cols : I ⊕ J ≃ K) (C A : Matrix K K ℂ) :
    let E : Matrix K J ℂ := fun i j => if i = rows (.inr j) then 1 else 0
    let F : Matrix J K ℂ := fun i j => if j = cols (.inr i) then 1 else 0
    ‖(fromBlocks (C * A) E (F * A) 0).det‖ =
      ‖(C.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl)).det‖ * ‖A.det‖ := by
  intro E F
  let M := fromBlocks C E F (0 : Matrix J J ℂ)
  let e : ((I ⊕ J) ⊕ J) ≃ ((I ⊕ J) ⊕ J) :=
    (Equiv.sumAssoc I J J).trans
      ((Equiv.sumCongr (Equiv.refl I) (Equiv.sumComm J J)).trans (Equiv.sumAssoc I J J).symm)
  let r := Equiv.sumCongr rows (Equiv.refl J)
  let c := e.trans (Equiv.sumCongr cols (Equiv.refl J))
  let A₁ : Matrix I I ℂ := C.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl)
  let A₂ : Matrix J I ℂ := C.submatrix (rows ∘ Sum.inr) (cols ∘ Sum.inl)
  let B : Matrix (I ⊕ J) J ℂ := fun i j => C (rows i) (cols (.inr j))
  have hblocks : M.submatrix r c =
      fromBlocks (fromBlocks A₁ 0 A₂ 1) B (0 : Matrix J (I ⊕ J) ℂ) 1 := by
    ext i j
    rcases i with ((i | i) | i) <;> rcases j with ((j | j) | j) <;>
      simp [M, r, c, e, E, F, A₁, A₂, B, Matrix.one_apply, Equiv.sumAssoc,
        fromBlocks, submatrix_apply,
        eq_comm]
  have hm : ‖M.det‖ = ‖A₁.det‖ := by
    rw [← norm_det_submatrix_equiv r c M, hblocks, det_fromBlocks_zero₂₁,
      det_fromBlocks_zero₁₂, det_one, mul_one, mul_one]
  have hmul : M * fromBlocks A 0 0 (1 : Matrix J J ℂ) = fromBlocks (C * A) E (F * A) 0 := by
    simp [M, fromBlocks_multiply]
  rw [← hmul, det_mul, det_fromBlocks_zero₂₁, det_one, mul_one, norm_mul, hm]

end TiltedIsing.Impl.RG.Packet3

