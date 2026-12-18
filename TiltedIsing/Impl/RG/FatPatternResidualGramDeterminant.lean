-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FatPatternResidualGram
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic

/-! # Determinant bounds for residual Gram matrices

Infrastructure for the proof of Proposition 5.5 [`prop:fat_pattern`]. Gram–Hadamard is proved for arbitrary
finite vector families, including dependent families and the empty matrix.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace TiltedIsing.Impl.RG

/-- Hadamard's inequality in an arbitrary orthonormal coordinate basis. -/
theorem fatPatternOrthonormalBasis_det_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℂ E) (v : Fin n → E) :
    ‖b.toBasis.det v‖ ≤ ∏ i, ‖v i‖ := by
  letI : FiniteDimensional ℂ E := Module.Finite.of_basis b.toBasis
  have hd : Module.finrank ℂ E = Fintype.card (Fin n) := Module.finrank_eq_card_basis b.toBasis
  let e := InnerProductSpace.gramSchmidtOrthonormalBasis hd v
  have hchange : b.toBasis.det v = b.toBasis.det e * e.toBasis.det v := by
    have h := congrArg (fun f : E [⋀^Fin n]→ₗ[ℂ] ℂ => f v)
      (b.toBasis.det.eq_smul_basis_det e.toBasis)
    simpa only [AlternatingMap.smul_apply, smul_eq_mul, OrthonormalBasis.coe_toBasis] using h
  rw [hchange, norm_mul, b.det_to_matrix_orthonormalBasis e, one_mul]
  rw [InnerProductSpace.gramSchmidtOrthonormalBasis_det]
  rw [norm_prod]
  apply Finset.prod_le_prod₀
  · intro i _
    exact norm_nonneg _
  · intro i _
    calc
      ‖⟪e i, v i⟫_ℂ‖ ≤ ‖e i‖ * ‖v i‖ := norm_inner_le_norm _ _
      _ = ‖v i‖ := by rw [e.orthonormal.norm_eq_one, one_mul]

/-- Gram–Hadamard without a factorial, for arbitrary vectors in a complex
Hilbert space. -/
theorem fatPatternGramHadamard {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}
    (A B : Fin n → E) :
    ‖(Matrix.of fun i j => ⟪A i, B j⟫_ℂ).det‖ ≤
      (∏ i, ‖A i‖) * ∏ j, ‖B j‖ := by
  let M : Matrix (Fin n) (Fin n) ℂ := fun i j => ⟪A i, B j⟫_ℂ
  change ‖M.det‖ ≤ (∏ i, ‖A i‖) * ∏ j, ‖B j‖
  by_cases hM : M.det = 0
  · simpa only [hM, norm_zero] using
      mul_nonneg (Finset.prod_nonneg (fun i _ => norm_nonneg (A i)))
        (Finset.prod_nonneg (fun j _ => norm_nonneg (B j)))
  have hB : LinearIndependent ℂ B := by
    let f : E →ₗ[ℂ] (Fin n → ℂ) :=
      LinearMap.pi (fun i => (innerSL ℂ (A i)).toLinearMap)
    exact (Matrix.linearIndependent_cols_of_det_ne_zero hM).of_comp f
  let U := Submodule.span ℂ (Set.range B)
  letI : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (Set.finite_range B)
  let b : Module.Basis (Fin n) ℂ U := Module.Basis.span hB
  let Ap : Fin n → U := fun i => U.orthogonalProjectionOnto (A i)
  let Bp : Fin n → U := fun i => ⟨B i, Submodule.subset_span ⟨i, rfl⟩⟩
  let e : OrthonormalBasis (Fin n) ℂ U :=
    InnerProductSpace.gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) Bp
  have hmat : M = (e.toBasis.toMatrix Ap).conjTranspose * e.toBasis.toMatrix Bp := by
    ext i j
    change ⟪A i, B j⟫_ℂ = ∑ k, star (e.toBasis.repr (Ap i) k) * e.toBasis.repr (Bp j) k
    calc
      _ = ⟪Ap i, Bp j⟫_ℂ := (U.inner_orthogonalProjectionOnto_eq_of_mem_right (Bp j) (A i)).symm
      _ = ⟪e.repr (Ap i), e.repr (Bp j)⟫_ℂ := (e.repr.inner_map_map _ _).symm
      _ = _ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, OrthonormalBasis.coe_toBasis_repr_apply]
        apply Finset.sum_congr rfl
        intro k _
        exact mul_comm _ _
  rw [hmat, Matrix.det_mul, norm_mul, Matrix.det_conjTranspose, norm_star]
  calc
    _ ≤ (∏ i, ‖Ap i‖) * ∏ j, ‖Bp j‖ :=
      mul_le_mul (fatPatternOrthonormalBasis_det_le e Ap)
        (fatPatternOrthonormalBasis_det_le e Bp) (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    _ ≤ (∏ i, ‖A i‖) * ∏ j, ‖B j‖ := by
      apply mul_le_mul
      · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => U.norm_orthogonalProjectionOnto_apply_le _)
      · rfl
      · exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)
      · exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)

end TiltedIsing.Impl.RG
