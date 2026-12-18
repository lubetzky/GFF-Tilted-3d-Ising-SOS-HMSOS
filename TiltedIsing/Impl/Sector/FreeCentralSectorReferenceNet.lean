-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorPrecision

import Mathlib.Analysis.Matrix.Normed
import TiltedIsing.Impl.Transfer.FreeWeightUniform

/-! # Compact approximation of the free node matrices by fixed matrices -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Matrix Set
open scoped Matrix.Norms.Elementwise

noncomputable section

/-- The entries of the nodal quadratic matrix vary continuously with the liquid density. -/
theorem freeSectorNodeHessian_continuous : Continuous freeSectorNodeHessian := by
  have hb := (Transfer.continuous_freeWeights 1).pow 2
  have hc := (Transfer.continuous_freeWeights 2).pow 2
  have hd := ((hb.add hc).sub (continuous_const (y := (1 : ℝ)))).div_const 2
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact hb
  · exact hd
  · exact hd
  · exact hc

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. A compact set of densities gives
a compact set of positive Hessians. For every tolerance, a finite set
chosen before size, twist and moving density covers these Hessians
entrywise. Each reference is a genuine Hessian from the compact family. -/
theorem freeSector_exists_referenceNet (K : Set OpenDensitySimplex) (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset (Matrix (Fin 2) (Fin 2) ℝ),
      (∀ M ∈ F, ∃ ρ ∈ K, freeSectorNodeHessian ρ = M) ∧
      ∀ ρ ∈ K, ∃ M ∈ F, ∀ i j, |freeSectorNodeHessian ρ i j - M i j| < δ := by
  classical
  let S := freeSectorNodeHessian '' K
  obtain ⟨A, hAS, hAf, hSA⟩ := (hK.image freeSectorNodeHessian_continuous).finite_cover_balls hδ
  refine ⟨hAf.toFinset, fun M hM => hAS ((Set.Finite.mem_toFinset _).mp hM), ?_⟩
  intro ρ hρ
  have h := hSA (show freeSectorNodeHessian ρ ∈ S from ⟨ρ, hρ, rfl⟩)
  simp only [mem_iUnion, Metric.mem_ball] at h
  obtain ⟨M, hM, hdist⟩ := h
  refine ⟨M, (Set.Finite.mem_toFinset _).mpr hM, fun i j => ?_⟩
  rw [dist_eq_norm] at hdist
  have he := norm_entry_le_entrywise_sup_norm (freeSectorNodeHessian ρ - M) (i := i) (j := j)
  exact he.trans_lt hdist

/-- An entrywise approximation of a two-dimensional Hessian controls its
quadratic form at every angular displacement. -/
theorem freeSector_quadratic_sub_le (H M : Matrix (Fin 2) (Fin 2) ℝ) {δ : ℝ}
    (h : ∀ i j, |H i j - M i j| ≤ δ) (x : Fin 2 → ℝ) :
    |x ⬝ᵥ (H *ᵥ x) - x ⬝ᵥ (M *ᵥ x)| ≤ 4 * δ * ‖x‖ ^ 2 := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h 0 0)
  have he : x ⬝ᵥ (H *ᵥ x) - x ⬝ᵥ (M *ᵥ x) =
      ∑ i, ∑ j, (H i j - M i j) * (x i * x j) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [he]
  calc
    _ ≤ ∑ i, ∑ j, |(H i j - M i j) * (x i * x j)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, δ * ‖x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_mul, pow_two]
      exact mul_le_mul (h i j)
        (mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm x j)
          (abs_nonneg _) (norm_nonneg _)) (by positivity) hδ
    _ = _ := by simp; ring

end

end TiltedIsing.Impl.RG

end
