-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationConnected
import Mathlib.Tactic

/-!
# Spanning-tree carriers and the residual determinant size

Source Theorem 5.10 [`thm:truncated_expectation_bound`]: the connected forests are actual spanning trees, with
`n - 1` edges. Consequently the marked-contraction complementary determinant
has size `q - n + 1` whenever a marking exists.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem wickSpanningTrees_isTree [Nonempty V] {S : Finset (ForestPair V)}
    (hS : S ∈ wickSpanningTrees (V := V)) :
    (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S).IsTree := by
  obtain ⟨hac, hc⟩ := Finset.mem_filter.mp hS
  refine { preconnected := ?_, isAcyclic := (mem_forestEdgeSets _ _ _).mp hac }
  intro i j
  change (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S).reachableSetoid i j
  rw [hc]
  trivial

theorem forestHistoryGraph_edgeSet (G : SimpleGraph V) (es : List (ForestPair V)) :
    (forestHistoryGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) G es).edgeSet =
      G.edgeSet ∪ {z | ∃ e ∈ es, z = s(e.1.1, e.1.2)} := by
  induction es generalizing G with
  | nil => simp [forestHistoryGraph]
  | cons e es ih =>
    rw [forestHistoryGraph, ih, forestJoinEdge, SimpleGraph.edgeSet_sup,
      SimpleGraph.edgeSet_edge_of_ne (ne_of_lt e.2)]
    ext z
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons]
    aesop

/-- Every selected pair gives exactly one geometric graph edge. -/
theorem forestEdgeSetGraph_edgeFinset (S : Finset (ForestPair V)) :
    (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S).edgeFinset =
      S.image (fun e : ForestPair V => s(e.1.1, e.1.2)) := by
  ext z
  rw [SimpleGraph.mem_edgeFinset]
  simp only [forestEdgeSetGraph, forestHistoryGraph_edgeSet,
    SimpleGraph.edgeSet_bot, Set.empty_union, Set.mem_ofPred_eq, Finset.mem_toList,
    Finset.mem_image]
  constructor <;> rintro ⟨e, he, hz⟩ <;> exact ⟨e, he, hz.symm⟩

/-- The connected forest carrier has the exact source number of edge
parameters, including the one-vertex tree with zero parameters. -/
theorem wickSpanningTrees_card [Nonempty V] {S : Finset (ForestPair V)}
    (hS : S ∈ wickSpanningTrees (V := V)) : S.card + 1 = Fintype.card V := by
  have hc := (wickSpanningTrees_isTree hS).card_edgeFinset
  rw [forestEdgeSetGraph_edgeFinset,
    Finset.card_image_of_injective S forestPair_endpoints_injective] at hc
  exact hc

end TiltedIsing.Impl.RG
