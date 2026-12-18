-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ForestFormulaPaths
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import TiltedIsing.Impl.RG.ForestFormulaGram
import TiltedIsing.Impl.RG.GramHadamardNode
import TiltedIsing.Impl.RG.TruncatedExpectationNode
import Mathlib.Tactic

/-!
# Gram interpolation in the connected-expectation formula

See the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. On a finite tree, the forest
interpolation is the minimum along the unique path. Its matrix has unit Gram
vectors. Tensoring the white and black covariance vectors by those labels
preserves their norms, so the residual determinant retains its Gram–Hadamard
bound after any row or column deletion. The actual cutoff-specific vector
bounds are supplied by `correctGramNode`.
-/

public section

open scoped TensorProduct ComplexInnerProductSpace BigOperators

namespace TiltedIsing.Impl.RG

/-- The interpolation step in `thm:truncated_expectation_bound`
(the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]). The first three clauses identify the minimum-path
interpolation with a unit Gram matrix. The next clauses give the covariance
and norm identities after tensoring; the last clause is the determinant
bound after arbitrary row and column selections, ready to use with
`correctGramNode`. -/
theorem truncatedExpectationGramInterpolation
    {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (s : Sym2 V → ℝ)
    (hs : ∀ e ∈ T.edgeSet, s e ∈ Set.Icc (0 : ℝ) 1) :
    ∃ v : V → EuclideanSpace ℂ V,
      (∀ i j, inner ℂ (v i) (v j) = (forestInterpolation T s i j : ℂ)) ∧
      (∀ i, ‖v i‖ = 1) ∧
      (∀ i j (p : T.Walk i j), p.IsPath →
        inner ℂ (v i) (v j) = (forestPathMinimum s p : ℂ)) ∧
      (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          (x y : V → H) (i j : V),
        inner ℂ (x i ⊗ₜ[ℂ] v i) (y j ⊗ₜ[ℂ] v j) =
          inner ℂ (x i) (y j) * (forestInterpolation T s i j : ℂ)) ∧
      (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          (x : V → H) (i : V),
        ‖x i ⊗ₜ[ℂ] v i‖ = ‖x i‖) ∧
      (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          (y : V → H) (j : V),
        ‖y j ⊗ₜ[ℂ] v j‖ = ‖y j‖) ∧
      (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          {m : ℕ} (r c : Fin m → V) (x y : V → H),
        ‖(Matrix.of fun i j =>
          inner ℂ (y (c j) ⊗ₜ[ℂ] v (c j)) (x (r i) ⊗ₜ[ℂ] v (r i))).det‖ ≤
          (∏ j, ‖y (c j)‖) * ∏ i, ‖x (r i)‖) := by
  classical
  obtain ⟨u, huUnit, huPath, _⟩ :=
    forest_minimumPath_unitGram T hT.isAcyclic s hs
  let v : V → EuclideanSpace ℂ V := fun i =>
    WithLp.toLp 2 (fun a => (u i a : ℂ))
  have hvInner (i j : V) :
      inner ℂ (v i) (v j) = (inner ℝ (u i) (u j) : ℂ) := by
    simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hvUnit (i : V) : ‖v i‖ = 1 := by
    rw [@norm_eq_sqrt_re_inner ℂ, hvInner, real_inner_self_eq_norm_sq, huUnit i]
    norm_num
  have hvPath (i j : V) (p : T.Walk i j) (hp : p.IsPath) :
      inner ℂ (v i) (v j) = (forestPathMinimum s p : ℂ) := by
    rw [hvInner, huPath i j p hp]
  have hvGram (i j : V) :
      inner ℂ (v i) (v j) = (forestInterpolation T s i j : ℂ) := by
    obtain ⟨p, hp, _⟩ := hT.connected.exists_path_of_dist i j
    rw [hvPath i j p hp, forestInterpolation_eq_pathMinimum hT.isAcyclic s hs p hp]
  refine ⟨v, hvGram, hvUnit, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j p hp
    exact hvPath i j p hp
  · intro H _ _ x y i j
    rw [TensorProduct.inner_tmul, hvGram]
  · intro H _ _ x i
    rw [TensorProduct.norm_tmul, hvUnit i, mul_one]
  · intro H _ _ y j
    rw [TensorProduct.norm_tmul, hvUnit j, mul_one]
  · intro H _ _ m r c x y
    have hdet := gramHadamardNode m
      (fun j => y (c j) ⊗ₜ[ℂ] v (c j))
      (fun i => x (r i) ⊗ₜ[ℂ] v (r i))
    have htranspose :
        (Matrix.of fun j i =>
          inner ℂ (y (c j) ⊗ₜ[ℂ] v (c j)) (x (r i) ⊗ₜ[ℂ] v (r i))) =
          (Matrix.of fun i j =>
            inner ℂ (y (c j) ⊗ₜ[ℂ] v (c j)) (x (r i) ⊗ₜ[ℂ] v (r i))).transpose := by
      ext i j
      rfl
    rw [htranspose, Matrix.det_transpose] at hdet
    simpa only [TensorProduct.norm_tmul, hvUnit, mul_one] using hdet

end TiltedIsing.Impl.RG

/-!
## Statement — `truncatedExpectationGramInterpolation`

Lean statement, verbatim:

```lean
theorem truncatedExpectationGramInterpolation
    {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (s : Sym2 V → ℝ)
    (hs : ∀ e ∈ T.edgeSet, s e ∈ Set.Icc (0 : ℝ) 1) :
    ∃ v : V → EuclideanSpace ℂ V,
      (∀ i j, inner ℂ (v i) (v j) = (forestInterpolation T s i j : ℂ)) ∧
      (∀ i, ‖v i‖ = 1) ∧
      (∀ i j (p : T.Walk i j), p.IsPath →
        inner ℂ (v i) (v j) = (forestPathMinimum s p : ℂ)) ∧
      (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          (x y : V → H) (i j : V),
        inner ℂ (x i ⊗ₜ[ℂ] v i) (y j ⊗ₜ[ℂ] v j) =
          inner ℂ (x i) (y j) * (forestInterpolation T s i j : ℂ)) ∧
      (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          (x : V → H) (i : V),
        ‖x i ⊗ₜ[ℂ] v i‖ = ‖x i‖) ∧
      (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          (y : V → H) (j : V),
        ‖y j ⊗ₜ[ℂ] v j‖ = ‖y j‖) ∧
      (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          {m : ℕ} (r c : Fin m → V) (x y : V → H),
        ‖(Matrix.of fun i j =>
          inner ℂ (y (c j) ⊗ₜ[ℂ] v (c j)) (x (r i) ⊗ₜ[ℂ] v (r i))).det‖ ≤
          (∏ j, ‖y (c j)‖) * ∏ i, ‖x (r i)‖)
```

- Finite tree hypothesis, the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]: `T : SimpleGraph V` and `hT : T.IsTree` give the finite tree carrier.
- Interpolation quantifier and range, the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]: `s : Sym2 V → ℝ` is the edge interpolation point, and `hs` places each tree edge parameter in `[0,1]`.
- Minimum-path conclusion, the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]: the third existential conjunct identifies inner products of the unit labels with the minimum edge parameter along every tree path; the first conjunct packages those same labels as the Gram matrix of `forestInterpolation`.
- Unit-vector conclusion, the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]: `∀ i, ‖v i‖ = 1` states the unit Gram factorization.
- Covariance tensoring, the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]: the fourth conjunct multiplies each covariance inner product by `tᵢⱼ = forestInterpolation T s i j`.
- Norm preservation and row/column deletion, the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]: the fifth and sixth conjuncts preserve each vector norm, and the final determinant clause permits independent maps `r` and `c` selecting any rows and columns; its Gram–Hadamard bound therefore keeps exactly the original vector norm factors from `lem:correct-gram`.
- Dependency status: `truncatedExpectationBound` and `correctGramNode` are PROVED. AR95 Theorem II.1 is internally replaced by `forest_minimumPath_unitGram`. The content of AR95 Theorem IV.5 needed here is positive semidefiniteness of the minimum-path interpolation matrix, supplied internally by `forestInterpolation_posSemidef` and its unit Gram factorization `forest_minimumPath_unitGram`.
- Empty integrated input: its no-incident-tree-edge consequence is covered by the existing empty-vertex clause in `truncatedExpectationBound`; it is not a hypothesis of this interpolation node.
- The declaration has no additional source premises; `H`, its inner-product structure, and row/column selection maps are universally quantified in the conclusion to express the tensoring operation and its determinant bound.
- Source lines: the proof of Theorem 5.10 [`thm:truncated_expectation_bound`].
- Graph node: `thm:truncated_expectation_bound#gram-interpolation`.
-/
