-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ForestFormulaEndpoint
import Mathlib.Data.List.Permutation
import Mathlib.Tactic

/-!
# Collecting Taylor histories by unordered forests

The ordered component-merging expansion of source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`] is collected
into a sum over actual unordered forest edge sets. Every permutation of each
forest is included exactly once. The remaining analytic step is to combine
these ordered simplex integrals into one cube integral per forest.
-/

public section

open Classical MvPolynomial MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {V E : Type*} [Fintype E]

/-- The graph with precisely the given edge labels. Its definition uses an
enumeration, and `forestHistoryGraph_perm` proves order independence. -/
@[expose] noncomputable def forestEdgeSetGraph (a b : E → V) (S : Finset E) :
    SimpleGraph V := forestHistoryGraph a b ⊥ S.toList

/-- The unordered forests on the finite pair-variable carrier. -/
@[expose] noncomputable def forestEdgeSets (a b : E → V) : Finset (Finset E) :=
  Finset.univ.powerset.filter fun S => (forestEdgeSetGraph a b S).IsAcyclic

@[simp] theorem mem_forestEdgeSets (a b : E → V) (S : Finset E) :
    S ∈ forestEdgeSets a b ↔ (forestEdgeSetGraph a b S).IsAcyclic := by
  simp [forestEdgeSets]

/-- All orderings of one unordered edge set, each included exactly once. -/
@[expose] noncomputable def forestEdgeOrders (S : Finset E) : Finset (List E) :=
  S.toList.permutations.toFinset

@[simp] theorem mem_forestEdgeOrders (S : Finset E) (es : List E) :
    es ∈ forestEdgeOrders S ↔ es.Perm S.toList := by
  simp [forestEdgeOrders, List.mem_permutations]

theorem forestEdgeOrders_toFinset {S : Finset E} {es : List E}
    (hes : es ∈ forestEdgeOrders S) : es.toFinset = S := by
  ext e
  simpa only [List.mem_toFinset, Finset.mem_toList] using
    (((mem_forestEdgeOrders S es).mp hes).mem_iff (a := e))

/-- The full history carrier is exactly the disjoint union of all orderings
of each unordered forest. Pair-variable labels must have distinct unordered
endpoints, as they do for the source's pair variables. -/
theorem forestHistories_eq_biUnion_edgeOrders (a b : E → V)
    (hab : ∀ e, a e ≠ b e) (hinj : Function.Injective (fun e => s(a e, b e))) :
    forestHistories a b (Fintype.card E) ⊥ =
      (forestEdgeSets a b).biUnion forestEdgeOrders := by
  ext es
  rw [mem_forestHistories_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨_, hadm⟩
    have hnd := forestHistoryAdmissible_nodup a b hadm
    have hp : es.Perm es.toFinset.toList := (List.toFinset_toList hnd).symm
    refine ⟨es.toFinset, ?_, (mem_forestEdgeOrders _ _).mpr hp⟩
    rw [mem_forestEdgeSets, forestEdgeSetGraph, ← forestHistoryGraph_perm a b ⊥ hp]
    exact forestHistoryGraph_isAcyclic a b SimpleGraph.isAcyclic_bot hadm
  · rintro ⟨S, hS, hes⟩
    have hp := (mem_forestEdgeOrders S es).mp hes
    have hnd : es.Nodup := hp.nodup_iff.mpr S.nodup_toList
    refine ⟨hnd.length_le_card, ?_⟩
    apply (forestHistoryAdmissible_from_empty_iff a b hab hinj es).mpr
    refine ⟨hnd, ?_⟩
    rw [forestHistoryGraph_perm a b ⊥ hp]
    exact (mem_forestEdgeSets a b S).mp hS

theorem forestEdgeOrders_pairwiseDisjoint (a b : E → V) :
    Set.PairwiseDisjoint ((forestEdgeSets a b : Finset (Finset E)) : Set (Finset E))
      forestEdgeOrders := by
  intro S _ T _ hST
  apply Finset.disjoint_left.mpr
  intro es hes het
  exact hST ((forestEdgeOrders_toFinset hes).symm.trans (forestEdgeOrders_toFinset het))

/-- The polynomial Taylor expansion, now grouped by unordered forests and then
their orderings. Each term is the explicit simplex integral of its forest
derivative. -/
theorem polynomial_forest_formula_ordered_sectors (a b : E → V)
    (hab : ∀ e, a e ≠ b e) (hinj : Function.Injective (fun e => s(a e, b e)))
    (p : MvPolynomial E ℝ) :
    eval (fun _ => (1 : ℝ)) p =
      ∑ S ∈ forestEdgeSets a b, ∑ es ∈ forestEdgeOrders S,
        ∫ h in forestOrderedSimplex es.length 1,
          eval (forestHistoryParameterPoint a b es ⊥ (fun _ => 0) h)
            (forestDerivative S p) := by
  rw [polynomial_ordered_history_formula a b hab,
    forestHistories_eq_biUnion_edgeOrders a b hab hinj,
    Finset.sum_biUnion (forestEdgeOrders_pairwiseDisjoint a b)]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro es hes
  rw [forestHistoryIntegral_eq_simplex a b es ⊥ (fun _ => 0) (by norm_num) p,
    forestHistoryDerivative_eq_finset
      (((mem_forestEdgeOrders S es).mp hes).nodup_iff.mpr S.nodup_toList) p,
    forestEdgeOrders_toFinset hes]

end TiltedIsing.Impl.RG
