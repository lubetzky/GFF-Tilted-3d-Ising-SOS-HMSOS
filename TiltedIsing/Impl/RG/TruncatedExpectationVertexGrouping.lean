-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationCumulant
import Mathlib.Tactic

/-!
# Grouping actual even complete vertices by partition blocks

Source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`] invokes complete-vertex evenness when grouping the
inputs by components. We prove this for the actual exterior monomials,
allowing any integrated/external interleaving inside each vertex. The block
labelling need not be surjective: empty blocks contribute the unit.
-/

public section

open Classical

namespace TiltedIsing.Impl.RG

variable {V : Type*} [Fintype V] [LinearOrder V]

omit [Fintype V] in
private theorem count_finset_sort (S : Finset V) (i : V) :
    (S.sort (· ≤ ·)).count i = if i ∈ S then 1 else 0 := by
  split_ifs with hi
  · exact List.count_eq_one_of_mem (Finset.sort_nodup _ _) (by simpa using hi)
  · exact List.count_eq_zero.mpr (by simpa using hi)

/-- Sorting each fibre and concatenating all fibres permutes, rather than
duplicates or drops, the actual vertex family. -/
theorem gaussianVertexBlockList_perm {k : ℕ} (f : V → Fin k) :
    (Finset.univ.sort (· ≤ ·)).Perm
      (List.ofFn fun j : Fin k =>
        (Finset.univ.filter fun i => f i = j).sort (· ≤ ·)).flatten := by
  apply List.perm_iff_count.mpr
  intro i
  rw [List.count_flatten, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, count_finset_sort, Finset.mem_univ, ite_true,
    Finset.mem_filter, true_and]
  simp

/-- The complete even vertices can be grouped by arbitrary labelled
partition blocks in the actual anticommuting exterior algebra. No premise
is made about integrated parity, colour balance, or external commutation. -/
theorem completeEvenVertex_partition_product {M : Type*} [AddCommGroup M] [Module ℂ M]
    (r : V → ℕ) (v : (i : V) → Fin (r i) → M) (heven : ∀ i, Even (r i))
    {k : ℕ} (f : V → Fin k) :
    (List.ofFn fun j : Fin k =>
      (((Finset.univ.filter fun i => f i = j).sort (· ≤ ·)).map
        (fun i => ExteriorAlgebra.ιMulti ℂ (r i) (v i))).prod).prod =
      ((Finset.univ.sort (· ≤ ·)).map
        (fun i => ExteriorAlgebra.ιMulti ℂ (r i) (v i))).prod := by
  let X := fun i => ExteriorAlgebra.ιMulti ℂ (r i) (v i)
  have hp := (gaussianVertexBlockList_perm f).map X
  have hc : ((Finset.univ.sort (· ≤ ·)).map X).Pairwise Commute := by
    apply List.pairwise_map.mpr
    apply List.pairwise_of_forall
    intro i j
    exact completeEvenVertex_commute (v i) (heven i) (X j)
  have h := hp.prod_eq' hc
  simpa only [List.map_flatten, List.prod_flatten, List.map_map, List.map_ofFn,
    Function.comp_def, X] using h.symm

/-- Applying the actual Gaussian functional to the grouped complete
vertices gives precisely its actual joint moment. This is the grouping
part of the block-factorization bridge in the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. -/
theorem gaussianJointMoment_group_blocks {n d : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (r : V → ℕ)
    (v : (i : V) → Fin (r i) → (Grassmann.GeneratorSpace n × Grassmann.GeneratorSpace d))
    (heven : ∀ i, Even (r i)) {k : ℕ} (f : V → Fin k) :
    externalGaussianExpectation K hK
      (List.ofFn fun j : Fin k =>
        (((Finset.univ.filter fun i => f i = j).sort (· ≤ ·)).map
          (fun i => ExteriorAlgebra.ιMulti ℂ (r i) (v i))).prod).prod =
      gaussianJointMoment K hK (fun i => ExteriorAlgebra.ιMulti ℂ (r i) (v i)) Finset.univ := by
  rw [completeEvenVertex_partition_product r v heven f]
  rfl

end TiltedIsing.Impl.RG
