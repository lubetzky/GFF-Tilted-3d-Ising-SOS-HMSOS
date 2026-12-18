-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic

/-! # A unitary basis whose diagonal lists the characteristic roots -/

public section

open Matrix
open scoped BigOperators ComplexInnerProductSpace Matrix.Norms.L2Operator

namespace TiltedIsing.Impl.RG

private theorem exists_unitary_eigen_first_column (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ∃ (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (z : ℂ), Uᴴ * U = 1 ∧
      ∀ i, (Uᴴ * A * U) i 0 = if i = 0 then z else 0 := by
  classical
  let ι := Fin (n + 1)
  let E := EuclideanSpace ℂ ι
  let T : E →ₗ[ℂ] E := Matrix.toEuclideanLin A
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue T
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  have hw₀ := (Module.End.hasEigenvector_iff.mp hw).2
  let c : ℂ := ((‖w‖ : ℝ)⁻¹ : ℝ)
  let v := c • w
  have hc : ‖c‖ = ‖w‖⁻¹ := Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w))
  have hv : ‖v‖ = 1 := by
    change ‖c • w‖ = 1
    rw [norm_smul, hc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀)]
  have hvE : T v = z • v := by
    dsimp [v]
    rw [map_smul, hw.apply_eq_smul, smul_comm]
  let s : Set ι := {0}
  have ho : Orthonormal ℂ (s.domRestrict fun _ => v) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    have hi : i = j := Subtype.ext (i.property.trans j.property.symm)
    subst j
    simp [Set.domRestrict, inner_self_eq_norm_sq_to_K, hv]
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℂ E = Fintype.card ι from finrank_euclideanSpace)
  let b₀ := EuclideanSpace.basisFun ι ℂ
  let U := b₀.toBasis.toMatrix b
  have hU : Uᴴ * U = 1 := b₀.toMatrix_orthonormalBasis_conjTranspose_mul_self b
  have hcol (i : ι) : U i 0 = v i := by
    have h := hb 0 (Set.mem_singleton 0)
    change b 0 = v at h
    exact congrArg (fun (x : E) => x i) h
  have hm (i : ι) : (A * U) i 0 = z * U i 0 := by
    have hf := congrArg (fun (x : E) => x i) hvE
    change (∑ j, A i j * v j) = z * v i at hf
    simpa only [Matrix.mul_apply, hcol] using hf
  refine ⟨U, z, hU, ?_⟩
  intro i
  calc
    (Uᴴ * A * U) i 0 = ∑ j, Uᴴ i j * ((A * U) j 0) := by rw [Matrix.mul_assoc, Matrix.mul_apply]
    _ = z * (Uᴴ * U) i 0 := by
      simp only [hm, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = _ := by rw [hU, Matrix.one_apply]; split_ifs <;> simp

private theorem charpoly_roots_of_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) : (Uᴴ * A * U).charpoly.roots = (Matrix.charpoly A).roots := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, (mul_eq_one_comm.mp hU), one_mul]

private theorem roots_eq_diagonal_of_unitary_fin (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 ∧
      (Matrix.charpoly A).roots = (Finset.univ : Finset (Fin n)).val.map (fun i => (Uᴴ * A * U) i i) := by
  classical
  induction n with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ n ih =>
      obtain ⟨V, z, hV, hcol⟩ := exists_unitary_eigen_first_column n A
      let S := Vᴴ * A * V
      let ι := Fin 1 ⊕ Fin n
      let e : ι ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
      let f := Matrix.reindexAlgEquiv ℂ ℂ e
      have hl (i : Fin 1) : e (Sum.inl i) = 0 := by
        apply Fin.ext
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
      have hr (i : Fin n) : e (Sum.inr i) = i.succ := by
        apply Fin.ext
        change 1 + i.val = i.val + 1
        omega
      let a : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal fun _ => z
      let b : Matrix (Fin 1) (Fin n) ℂ := fun _ j => S 0 j.succ
      let D : Matrix (Fin n) (Fin n) ℂ := S.submatrix Fin.succ Fin.succ
      have hS : f.symm S = Matrix.fromBlocks a b 0 D := by
        ext i j
        change S (e i) (e j) = _
        cases i with
        | inl i =>
            cases j with
            | inl j =>
                simp [hl, a, S, hcol, Subsingleton.elim i j]
            | inr j => rw [hl, hr]; rfl
        | inr i =>
            cases j with
            | inl j => simp [hl, hr, S, hcol]
            | inr j => simp [hr, D]
      obtain ⟨U, hU, hRoots⟩ := ih D
      let W := Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 U
      have hW : Wᴴ * W = 1 := by
        simp [W, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hU, Matrix.fromBlocks_one]
      have hstar (M : Matrix ι ι ℂ) : (f M)ᴴ = f Mᴴ := rfl
      let Y := f W
      have hY : Yᴴ * Y = 1 := by
        change (f W)ᴴ * f W = 1
        rw [hstar, ← map_mul, hW, map_one]
      have hZ : (V * Y)ᴴ * (V * Y) = 1 := by
        rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Yᴴ, hV,
          Matrix.mul_one, hY]
      refine ⟨V * Y, hZ, ?_⟩
      have hRoots₀ : S.charpoly.roots = z ::ₘ D.charpoly.roots := by
        have he : (f.symm S).charpoly = S.charpoly := Matrix.charpoly_reindex e.symm S
        rw [← he, hS, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_diagonal]
        rw [Fintype.prod_unique]
        rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) D.charpoly_monic.ne_zero),
          Polynomial.roots_X_sub_C]
        rfl
      have hY₀ : f.symm (Yᴴ * S * Y) = Matrix.fromBlocks a (b * U) 0 (Uᴴ * D * U) := by
        change f.symm ((f W)ᴴ * S * f W) = _
        rw [hstar, map_mul, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, hS]
        change (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 U)ᴴ *
          Matrix.fromBlocks a b 0 D * Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 U = _
        rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        simp
      have hZ₀ : (V * Y)ᴴ * A * (V * Y) = Yᴴ * S * Y := by
        simp only [Matrix.conjTranspose_mul, S, Matrix.mul_assoc]
      rw [← charpoly_roots_of_unitary_conj A V hV, hRoots₀, hRoots, hZ₀]
      have hmap : ∀ i : ι, (Yᴴ * S * Y) (e i) (e i) =
          (f.symm (Yᴴ * S * Y)) i i := fun _ => rfl
      have hreindex : (Finset.univ : Finset (Fin (n + 1))).val =
          (Finset.univ : Finset ι).val.map e := by
        exact (Multiset.map_univ_val_equiv e).symm
      rw [hreindex, Multiset.map_map]
      simp only [Function.comp_apply, hmap, hY₀]
      rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, Multiset.map_add]
      simp only [Multiset.map_map, Function.comp_apply]
      simp [Matrix.fromBlocks, a, Finset.univ_unique]

/-- Every finite complex matrix has a unitary change of basis in which the
diagonal is its characteristic roots counted with multiplicity. -/
theorem referenceLatticeChiral_exists_unitary_root_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    ∃ U : Matrix ι ι ℂ, Uᴴ * U = 1 ∧
      (Matrix.charpoly A).roots = (Finset.univ : Finset ι).val.map (fun i => (Uᴴ * A * U) i i) := by
  let e := Fintype.equivFin ι
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  obtain ⟨U, hU, hRoots⟩ := roots_eq_diagonal_of_unitary_fin _ (f A)
  let W := f.symm U
  have hW : Wᴴ * W = 1 := by
    change (f.symm U)ᴴ * f.symm U = 1
    rw [show (f.symm U)ᴴ = f.symm Uᴴ by rfl, ← map_mul, hU, map_one]
  refine ⟨W, hW, ?_⟩
  have hreindex : (Finset.univ : Finset (Fin (Fintype.card ι))).val =
      (Finset.univ : Finset ι).val.map e := by
    exact (Multiset.map_univ_val_equiv e).symm
  rw [← Matrix.charpoly_reindex e A]
  change (f A).charpoly.roots = _
  rw [hRoots, hreindex, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i _
  have h : f (Wᴴ * A * W) = Uᴴ * f A * U := by
    change f ((f.symm U)ᴴ * A * f.symm U) = _
    rw [show (f.symm U)ᴴ = f.symm Uᴴ by rfl, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  rw [← h]
  change (Wᴴ * A * W) (e.symm (e i)) (e.symm (e i)) = _
  rw [e.symm_apply_apply]

end TiltedIsing.Impl.RG
