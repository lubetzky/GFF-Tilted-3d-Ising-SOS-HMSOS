-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ForestFormulaGram
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Tactic

/-!
# Forest interpolation preserves covariance Gram norms

Source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]: use complex unit Gram vectors for the real interpolation matrix,
and tensor them with the covariance vectors. Their norms are preserved exactly.
-/

public section

open scoped TensorProduct ComplexInnerProductSpace

namespace TiltedIsing.Impl.RG

variable {V : Type*} [Fintype V]

/-- Complex Gram vectors for the actual forest interpolation matrix. -/
theorem forestInterpolation_exists_complex_unit_gram (G : SimpleGraph V)
    (h : Sym2 V → ℝ) :
    ∃ v : V → EuclideanSpace ℂ V,
      (∀ i j, inner ℂ (v i) (v j) = (forestInterpolation G h i j : ℂ)) ∧
      ∀ i, ‖v i‖ = 1 := by
  obtain ⟨u, hu, hnorm⟩ := forestInterpolation_exists_unit_gram G h
  let v : V → EuclideanSpace ℂ V := fun i =>
    WithLp.toLp 2 (fun a => (u i a : ℂ))
  have hv (i j : V) : inner ℂ (v i) (v j) = (inner ℝ (u i) (u j) : ℂ) := by
    simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine ⟨v, fun i j => (hv i j).trans (congrArg Complex.ofReal (hu i j)), ?_⟩
  intro i
  rw [@norm_eq_sqrt_re_inner ℂ, hv, hu, forestInterpolation_diag]
  norm_num

/-- Tensoring with these unit vectors multiplies covariance inner products by the
forest interpolation and preserves both black and white vector norms. -/
theorem forestInterpolation_tensor_gram
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (G : SimpleGraph V) (h : Sym2 V → ℝ) :
    ∃ v : V → EuclideanSpace ℂ V,
      (∀ i j (u w : H),
        inner ℂ (u ⊗ₜ[ℂ] v i) (w ⊗ₜ[ℂ] v j) =
          inner ℂ u w * (forestInterpolation G h i j : ℂ)) ∧
      (∀ i (u : H), ‖u ⊗ₜ[ℂ] v i‖ = ‖u‖) := by
  obtain ⟨v, hv, hnorm⟩ := forestInterpolation_exists_complex_unit_gram G h
  refine ⟨v, ?_, ?_⟩
  · intro i j u w
    rw [TensorProduct.inner_tmul, hv]
  · intro i u
    rw [TensorProduct.norm_tmul, hnorm, mul_one]

end TiltedIsing.Impl.RG
