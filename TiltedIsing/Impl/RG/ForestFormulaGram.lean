-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ForestFormulaPaths
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-!
# Unit Gram vectors for the forest matrix

See the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]: minimum-path interpolation has unit Gram vectors.
The forest condition is used by `forestInterpolation_eq_pathMinimum`; the threshold
matrix itself has a Gram representation even for graphs with cycles.
-/

public section

open scoped Matrix MatrixOrder RealInnerProductSpace

namespace TiltedIsing.Impl.RG

variable {V : Type*} [Fintype V]

/-- The actual interpolation matrix is the Gram matrix of unit vectors. Together with
`forestInterpolation_eq_pathMinimum` this proves the minimum-path positivity input. -/
theorem forestInterpolation_exists_unit_gram (G : SimpleGraph V) (h : Sym2 V → ℝ) :
    ∃ v : V → EuclideanSpace ℝ V,
      (∀ i j, inner ℝ (v i) (v j) = forestInterpolation G h i j) ∧
      ∀ i, ‖v i‖ = 1 := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (forestInterpolation_posSemidef G h).nonneg
  let v : V → EuclideanSpace ℝ V := fun i => WithLp.toLp 2 (fun a => B a i)
  have hv (i j : V) : inner ℝ (v i) (v j) = forestInterpolation G h i j := by
    rw [hB]
    simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply,
      mul_comm]
  refine ⟨v, hv, fun i => ?_⟩
  have hi := hv i i
  rw [real_inner_self_eq_norm_sq, forestInterpolation_diag] at hi
  nlinarith [norm_nonneg (v i)]

/-- Full minimum-path and Gram statement for any finite forest and admissible weights.
The diagonal and disconnected conventions are included, without selecting arbitrary paths. -/
theorem forest_minimumPath_unitGram (G : SimpleGraph V) (hG : G.IsAcyclic)
    (h : Sym2 V → ℝ) (hh : ∀ e ∈ G.edgeSet, h e ∈ Set.Icc (0 : ℝ) 1) :
    ∃ v : V → EuclideanSpace ℝ V,
      (∀ i, ‖v i‖ = 1) ∧
      (∀ i j (p : G.Walk i j), p.IsPath →
        inner ℝ (v i) (v j) = forestPathMinimum h p) ∧
      (∀ i j, ¬ G.Reachable i j → inner ℝ (v i) (v j) = 0) := by
  obtain ⟨v, hv, hnorm⟩ := forestInterpolation_exists_unit_gram G h
  refine ⟨v, hnorm, ?_, ?_⟩
  · intro i j p hp
    rw [hv, forestInterpolation_eq_pathMinimum hG h hh p hp]
  · intro i j hij
    rw [hv, forestInterpolation_eq_zero_of_not_reachable G h hij]

end TiltedIsing.Impl.RG
