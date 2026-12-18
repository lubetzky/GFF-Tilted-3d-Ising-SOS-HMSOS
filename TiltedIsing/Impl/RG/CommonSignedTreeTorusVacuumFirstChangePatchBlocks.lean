-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusEntropyPatchesMatrix
import TiltedIsing.Impl.RG.TorusFirstStepImagePatchBudget
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! # The left entropy patch in the original vacuum occurrence order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix Lozenge
open scoped Classical

/-- The left patch in the original covariance row order. Covariance rows are
physical white occurrences. After applying the patch the same index refers to
the physical black member of the paired patch slot. -/
@[expose] noncomputable def vacuumFirstChangeLeftPatch
    {T : RGTorusShape} {V : Type*} [Fintype V] {q : ℕ} {n t : V → ℕ}
    (P : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (e : Fin q ≃ (Σ v, Fin (n v))) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    Matrix (Fin q) (Fin q) ℂ :=
  (Matrix.blockDiagonal' (fun v =>
    rgTorusPatchMatrix (P v) (torusEntropyPatches_actualBerezinPatchKernel T w y))).submatrix e e

/-- Summing a left patch row in the original order only uses its own
endpoint. The columns of the covariance may refer to any endpoint. -/
theorem vacuumFirstChangeLeftPatch_mul_apply
    {T : RGTorusShape} {V : Type*} [Fintype V] {q : ℕ} {n t : V → ℕ}
    (P : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (e : Fin q ≃ (Σ v, Fin (n v))) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (C : Matrix (Fin q) (Fin q) ℂ) (v : V) (i : Fin (n v)) (j : Fin q) :
    (vacuumFirstChangeLeftPatch P e w y * C) (e.symm ⟨v,i⟩) j =
      ∑ l, rgTorusPatchMatrix (P v) (torusEntropyPatches_actualBerezinPatchKernel T w y) i l *
        C (e.symm ⟨v,l⟩) j := by
  rw [Matrix.mul_apply, ← e.symm.sum_comp]
  simp only [vacuumFirstChangeLeftPatch, Matrix.submatrix_apply, Equiv.apply_symm_apply,
    Fintype.sum_sigma]
  rw [Finset.sum_eq_single v]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro z _ hz
    simp only [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hz), zero_mul, Finset.sum_const_zero]
  · simp

/-- The selected matrix carries the product of the original endpoint
determinants, with no sign loss from putting it in occurrence order. -/
theorem vacuumFirstChangeLeftPatch_det
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V]
    {q : ℕ} {n t : V → ℕ}
    (P : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (e : Fin q ≃ (Σ v, Fin (n v))) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    (vacuumFirstChangeLeftPatch P e w y).det =
      ∏ v, (rgTorusPatchMatrix (P v) (torusEntropyPatches_actualBerezinPatchKernel T w y)).det := by
  letI patchDecidableEq : DecidableEq V := fun a b => Classical.propDecidable (a = b)
  let K v := rgTorusPatchMatrix (P v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
  let A := vacuumFirstChangeLeftPatch P e w y
  have hA : A.BlockTriangular (fun i => (e i).1) := by
    intro i j h
    cases hi : e i with
    | mk v a =>
      cases hj : e j with
      | mk z b =>
        change (e j).1 < (e i).1 at h
        rw [hi,hj] at h
        simp only [A,vacuumFirstChangeLeftPatch,Matrix.submatrix_apply,hi,hj]
        have hvz : v ≠ z := ne_of_gt h
        exact Matrix.blockDiagonal'_apply_ne K a b hvz
  rw [hA.det_fintype]
  apply Finset.prod_congr rfl
  intro v _
  let ev : Fin (n v) ≃ {i : Fin q // (e i).1 = v} :=
    Equiv.ofBijective (fun j => ⟨e.symm ⟨v,j⟩, by simp⟩) (by
      constructor
      · intro i j hij
        exact eq_of_heq ((Sigma.mk.inj_iff.mp (e.symm.injective (congrArg Subtype.val hij))).2)
      · intro ⟨j,hj⟩
        cases h : e j with
        | mk w i =>
          have hw : w = v := by simpa only [h] using hj
          subst w
          exact ⟨i, Subtype.ext ((e.symm_apply_eq.mpr h.symm))⟩)
  rw [← Matrix.det_submatrix_equiv_self ev (A.toSquareBlock (fun i => (e i).1) v)]
  congr 1
  ext i j
  change A (e.symm ⟨v,i⟩) (e.symm ⟨v,j⟩) = K v i j
  simp only [A,vacuumFirstChangeLeftPatch,Matrix.submatrix_apply,
    Equiv.apply_symm_apply,Matrix.blockDiagonal'_apply_eq,K]

/-- Row and column absolute sums retain the bound of one physical patch. -/
theorem vacuumFirstChangeLeftPatch_bounds
    {T : RGTorusShape} {V : Type*} [Fintype V] {q : ℕ} {n t : V → ℕ}
    (P : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (e : Fin q ≃ (Σ v, Fin (n v))) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy : ∀ d, ‖y d‖ = 1) :
    (∀ i, (∑ j, ‖vacuumFirstChangeLeftPatch P e w y i j‖) ≤ 3) ∧
    (∀ j, (∑ i, ‖vacuumFirstChangeLeftPatch P e w y i j‖) ≤ 3) := by
  constructor
  · intro i
    obtain ⟨v,l,h⟩ : ∃ v l, i = e.symm ⟨v,l⟩ := by
      cases he : e i with
      | mk v l => exact ⟨v,l, (e.symm_apply_eq.mpr he.symm).symm⟩
    subst i
    rw [← e.symm.sum_comp]
    simp only [vacuumFirstChangeLeftPatch, Matrix.submatrix_apply, Equiv.apply_symm_apply,
      Fintype.sum_sigma]
    rw [Finset.sum_eq_single v]
    · simpa only [Matrix.blockDiagonal'_apply_eq] using
        torusFirstStep_patchRow_absSum_le (P v) w y hy l
    · intro z _ hz
      simp only [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hz), norm_zero, Finset.sum_const_zero]
    · simp
  · intro j
    obtain ⟨v,l,h⟩ : ∃ v l, j = e.symm ⟨v,l⟩ := by
      cases he : e j with
      | mk v l => exact ⟨v,l, (e.symm_apply_eq.mpr he.symm).symm⟩
    subst j
    rw [← e.symm.sum_comp]
    simp only [vacuumFirstChangeLeftPatch, Matrix.submatrix_apply, Equiv.apply_symm_apply,
      Fintype.sum_sigma]
    rw [Finset.sum_eq_single v]
    · simpa only [Matrix.blockDiagonal'_apply_eq] using
        torusFirstStep_patchColumn_absSum_le (P v) w y hy l
    · intro z _ hz
      simp only [Matrix.blockDiagonal'_apply_ne _ _ _ hz, norm_zero, Finset.sum_const_zero]
    · simp

end TiltedIsing.Impl.RG.Packet3

