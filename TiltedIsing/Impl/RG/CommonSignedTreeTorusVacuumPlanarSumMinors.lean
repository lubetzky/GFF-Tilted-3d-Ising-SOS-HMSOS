-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TiltedIsing.Impl.RG.GramHadamardNode
import Mathlib.Tactic

/-! # Keep the patch determinant in a residual minor after line selection -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix
open scoped InnerProductSpace

private theorem vacuumPlanar_norm_det_submatrix_equiv {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix J J ℂ) (e f : I ≃ J) :
    ‖(A.submatrix e f).det‖ = ‖A.det‖ := by
  let σ := e.symm.trans f
  have h : A.submatrix e f = (A.submatrix id σ).submatrix e e := by
    ext i j
    simp [σ]
  rw [h, det_submatrix_equiv_self, det_permute', norm_mul]
  have hsign : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
    simp [Complex.norm_intCast, ← Int.cast_abs, Equiv.Perm.sign_abs]
  rw [hsign, one_mul]

/-- Attach a unit column at each deleted row and a unit row at each
deleted column. The determinant of the resulting square matrix has
the absolute value of the original residual minor. The row and column
deletions can be different. -/
theorem vacuumPlanar_norm_det_bordered_eq_minor
    {I R D : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype D] [DecidableEq D] (C : Matrix I I ℂ) (e f : R ⊕ D ≃ I) :
    let B : Matrix I D ℂ := fun i k => if i = e (.inr k) then 1 else 0
    let E : Matrix D I ℂ := fun k i => if i = f (.inr k) then 1 else 0
    ‖(fromBlocks C B E 0).det‖ =
      ‖(C.submatrix (e ∘ Sum.inl) (f ∘ Sum.inl)).det‖ := by
  intro B E
  let left : (R ⊕ D) ⊕ D ≃ I ⊕ D := Equiv.sumCongr e (Equiv.refl D)
  let swap : (R ⊕ D) ⊕ D ≃ (R ⊕ D) ⊕ D :=
    (Equiv.sumAssoc R D D).trans
      ((Equiv.sumCongr (Equiv.refl R) (Equiv.sumComm D D)).trans
        (Equiv.sumAssoc R D D).symm)
  let right := swap.trans (Equiv.sumCongr f (Equiv.refl D))
  let A := C.submatrix (e ∘ Sum.inl) (f ∘ Sum.inl)
  let K := C.submatrix (e ∘ Sum.inr) (f ∘ Sum.inl)
  let H := C.submatrix e (f ∘ Sum.inr)
  have h :
      (fromBlocks C B E (0 : Matrix D D ℂ)).submatrix left right =
        fromBlocks (fromBlocks A 0 K 1) H 0 1 := by
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      simp [left, right, swap, Matrix.fromBlocks, B, E, A, K, H, Matrix.one_apply, eq_comm]
  calc
    _ = ‖((fromBlocks C B E (0 : Matrix D D ℂ)).submatrix left right).det‖ :=
      (vacuumPlanar_norm_det_submatrix_equiv _ left right).symm
    _ = ‖A.det‖ := by
      rw [h, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, mul_one, mul_one]

/-- The patch determinant can be applied to the bordered matrix before
estimating its norm. There is no inverse entry or determinant division.
Only the selected-column rows of the patch matrix occur in the lower
left block. -/
theorem vacuumPlanar_norm_det_minor_mul_patch
    {I R D : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype D] [DecidableEq D] (C A : Matrix I I ℂ) (e f : R ⊕ D ≃ I) :
    let B : Matrix I D ℂ := fun i k => if i = e (.inr k) then 1 else 0
    ‖(C.submatrix (e ∘ Sum.inl) (f ∘ Sum.inl)).det‖ * ‖A.det‖ =
      ‖(fromBlocks (C * A) B (A.submatrix (f ∘ Sum.inr) id) (0 : Matrix D D ℂ)).det‖ := by
  intro B
  let E : Matrix D I ℂ := fun k i => if i = f (.inr k) then 1 else 0
  have hEA : E * A = A.submatrix (f ∘ Sum.inr) id := by
    ext i j
    rw [Matrix.mul_apply, Matrix.submatrix_apply]
    change (∑ k, (if k = f (Sum.inr i) then (1 : ℂ) else 0) * A k j) = _
    simp [ite_mul]
  have hmul : fromBlocks C B E (0 : Matrix D D ℂ) *
      fromBlocks A 0 0 (1 : Matrix D D ℂ) =
        fromBlocks (C * A) B (A.submatrix (f ∘ Sum.inr) id) 0 := by
    rw [fromBlocks_multiply, hEA]
    simp
  rw [← hmul, det_mul, det_fromBlocks_zero₂₁, det_one, mul_one, norm_mul,
    vacuumPlanar_norm_det_bordered_eq_minor C e f]

/-- A Gram estimate for a residual minor with the full patch determinant
still present. Vector norms increase only at a deleted row or a column
meeting a deleted patch row. This applies to the already interpolated
matrix as long as its patch-transformed Gram representation is given. -/
theorem vacuumPlanar_norm_det_minor_mul_patch_le_of_gram
    {I R D H : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype D] [DecidableEq D] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C A : Matrix I I ℂ) (e f : R ⊕ D ≃ I)
    (U V : I → H) (hGram : ∀ i j, (C * A) i j = ⟪U i, V j⟫_ℂ) :
    let b (i : I) : EuclideanSpace ℂ D :=
      WithLp.toLp 2 fun d => if i = e (.inr d) then (1 : ℂ) else 0
    let a (j : I) : EuclideanSpace ℂ D := WithLp.toLp 2 fun d => A (f (.inr d)) j
    ‖(C.submatrix (e ∘ Sum.inl) (f ∘ Sum.inl)).det‖ * ‖A.det‖ ≤
      (∏ i, Real.sqrt (‖U i‖ ^ 2 + ‖b i‖ ^ 2)) *
        ∏ j, Real.sqrt (‖V j‖ ^ 2 + ‖a j‖ ^ 2) := by
  intro b a
  let K := EuclideanSpace ℂ D
  let G := WithLp 2 (H × WithLp 2 (K × K))
  let l : I ⊕ D → G
    | .inl i => WithLp.toLp 2 (U i, WithLp.toLp 2 (b i, 0))
    | .inr d => WithLp.toLp 2 (0, WithLp.toLp 2 (0, EuclideanSpace.single d 1))
  let r : I ⊕ D → G
    | .inl j => WithLp.toLp 2 (V j, WithLp.toLp 2 (0, a j))
    | .inr d => WithLp.toLp 2 (0, WithLp.toLp 2 (EuclideanSpace.single d 1, 0))
  let B : Matrix I D ℂ := fun i d => if i = e (.inr d) then 1 else 0
  let M := fromBlocks (C * A) B (A.submatrix (f ∘ Sum.inr) id) (0 : Matrix D D ℂ)
  have hinner (u v : H) (d₁ d₂ e₁ e₂ : K) :
      ⟪(WithLp.toLp 2 (u, WithLp.toLp 2 (d₁, d₂)) : G),
        (WithLp.toLp 2 (v, WithLp.toLp 2 (e₁, e₂)) : G)⟫_ℂ =
      ⟪u, v⟫_ℂ + (⟪d₁, e₁⟫_ℂ + ⟪d₂, e₂⟫_ℂ) := rfl
  have hM (i j : I ⊕ D) : M i j = ⟪l i, r j⟫_ℂ := by
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [M, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, l, r, hinner]
    · simp [hGram]
    · simp [K, EuclideanSpace.inner_single_right, B, b, apply_ite]
    · simp [K, EuclideanSpace.inner_single_left, a]
    · simp
  have hnorm (u : H) (d₁ d₂ : K) :
      ‖(WithLp.toLp 2 (u, WithLp.toLp 2 (d₁, d₂)) : G)‖ =
        Real.sqrt (‖u‖ ^ 2 + (‖d₁‖ ^ 2 + ‖d₂‖ ^ 2)) := by
    change ‖(WithLp.toLp 2 (u, WithLp.toLp 2 (d₁, d₂)) :
      WithLp 2 (H × WithLp 2 (K × K)))‖ = _
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖u‖ ^ 2 + ‖(WithLp.toLp 2 (d₁, d₂) : WithLp 2 (K × K))‖ ^ 2) = _
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  let s := Fintype.equivFin (I ⊕ D)
  have hD : (Matrix.of fun i j => ⟪l (s.symm i), r (s.symm j)⟫_ℂ) =
      M.submatrix s.symm s.symm := by
    ext i j
    exact (hM _ _).symm
  have h := gramHadamardNode _ (l ∘ s.symm) (r ∘ s.symm)
  change ‖(Matrix.of fun i j => ⟪l (s.symm i), r (s.symm j)⟫_ℂ).det‖ ≤ _ at h
  rw [hD, det_submatrix_equiv_self] at h
  have hlprod : (∏ i, ‖(l ∘ s.symm) i‖) = ∏ i, ‖l i‖ :=
    s.symm.prod_comp (fun i => ‖l i‖)
  have hrprod : (∏ j, ‖(r ∘ s.symm) j‖) = ∏ j, ‖r j‖ :=
    s.symm.prod_comp (fun j => ‖r j‖)
  rw [hlprod, hrprod, Fintype.prod_sum_type, Fintype.prod_sum_type] at h
  rw [vacuumPlanar_norm_det_minor_mul_patch C A e f]
  simpa [M, B, l, r, hnorm, K, PiLp.norm_single] using h

end TiltedIsing.Impl.RG.Packet3

