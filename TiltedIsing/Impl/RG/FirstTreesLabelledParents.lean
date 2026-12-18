-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesLabelledFactorials
public import TiltedIsing.Impl.RG.TruncatedExpectationTrees
import Mathlib.Tactic

/-! # Rooting the actual Wick spanning trees without losing labels

See the proof of Lemma 5.11 [`lem:rooted-tree`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Each actual spanning tree is
injected into parent functions on the nonroot labels. The graph is
recovered from these parent edges. In particular, relaxing to all
parent functions does not silently identify distinct labelled trees.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The graph belonging to the actual unordered Wick edge set. -/
@[expose] noncomputable def firstTreeWickGraph {r : ℕ}
    (S : Finset (ForestPair (Fin (r+1)))) : SimpleGraph (Fin (r+1)) :=
  forestEdgeSetGraph (fun e => e.1.1) (fun e => e.1.2) S

/-- A shortest root path supplies a parent with strictly smaller distance. -/
theorem firstTree_exists_parent {V : Type*} (G : SimpleGraph V)
    (hG : G.Connected) (root v : V) (hv : v ≠ root) :
    ∃ w, G.Adj v w ∧ G.dist root w + 1 = G.dist root v := by
  obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist v root
  cases p with
  | nil => exact (hv rfl).elim
  | @cons _ w _ h q =>
    refine ⟨w,h,?_⟩
    have h₁ := G.dist_le q
    have h₂ := h.symm.diff_dist_adj (u := root)
    simp only [SimpleGraph.Walk.length_cons] at hp
    rw [SimpleGraph.dist_comm (u := w) (v := root)] at h₁
    rw [SimpleGraph.dist_comm (u := v) (v := root)] at hp
    omega

/-- Parent of a nonroot label, chosen one graph-distance step towards
label zero. All choices yield the same recovered spanning-tree graph. -/
@[expose] noncomputable def firstTreeLabelledParent {r : ℕ}
    (S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees})
    (i : Fin r) : Fin (r+1) :=
  (firstTree_exists_parent (firstTreeWickGraph S.val)
    (wickSpanningTrees_isTree S.property).connected 0 i.succ
    (Fin.succ_ne_zero i)).choose

theorem firstTreeLabelledParent_spec {r : ℕ}
    (S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees})
    (i : Fin r) :
    (firstTreeWickGraph S.val).Adj i.succ (firstTreeLabelledParent S i) ∧
      (firstTreeWickGraph S.val).dist 0 (firstTreeLabelledParent S i) + 1 =
        (firstTreeWickGraph S.val).dist 0 i.succ :=
  (firstTree_exists_parent (firstTreeWickGraph S.val)
    (wickSpanningTrees_isTree S.property).connected 0 i.succ
    (Fin.succ_ne_zero i)).choose_spec

/-- Distinct children give distinct unoriented parent edges: reversal
would force graph distance to decrease in both directions. -/
theorem firstTreeLabelledParent_edge_injective {r : ℕ}
    (S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees}) :
    Function.Injective (fun i : Fin r => s(i.succ, firstTreeLabelledParent S i)) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with h | h
  · exact Fin.succ_injective _ h.1
  · have hi := (firstTreeLabelledParent_spec S i).2
    have hj := (firstTreeLabelledParent_spec S j).2
    rw [h.2] at hi
    rw [← h.1] at hj
    omega

/-- Every tree edge, and no extra edge, is one of the chosen parent
edges. This uses the source count of exactly `r` edges. -/
theorem firstTreeLabelledParent_edges {r : ℕ}
    (S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees}) :
    Finset.univ.image (fun i : Fin r => s(i.succ, firstTreeLabelledParent S i)) =
      (firstTreeWickGraph S.val).edgeFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr (firstTreeLabelledParent_spec S i).1
  · rw [Finset.card_image_of_injective _ (firstTreeLabelledParent_edge_injective S),
      Finset.card_univ, Fintype.card_fin]
    have hc := (wickSpanningTrees_isTree S.property).card_edgeFinset
    simp only [Fintype.card_fin] at hc
    change (firstTreeWickGraph S.val).edgeFinset.card + 1 = r+1 at hc
    omega

/-- The complete actual tree is recovered from its parent assignment.
Thus the global overcount by all functions retains tree multiplicities. -/
theorem firstTreeLabelledParent_injective (r : ℕ) :
    Function.Injective (firstTreeLabelledParent (r := r)) := by
  intro S T h
  have he : (firstTreeWickGraph S.val).edgeFinset =
      (firstTreeWickGraph T.val).edgeFinset := by
    rw [← firstTreeLabelledParent_edges S, ← firstTreeLabelledParent_edges T, h]
  apply Subtype.ext
  have him : S.val.image (fun e => s(e.1.1,e.1.2)) =
      T.val.image (fun e => s(e.1.1,e.1.2)) := by
    change (forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1)
      (fun e => e.1.2) S.val).edgeFinset =
      (forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1)
        (fun e => e.1.2) T.val).edgeFinset at he
    rw [forestEdgeSetGraph_edgeFinset, forestEdgeSetGraph_edgeFinset] at he
    exact he
  exact Finset.image_injective forestPair_endpoints_injective him

/-- The sum over actual labelled spanning trees, with all child
factorials retained, has only exponential growth after the cumulant's
rooted symmetry factor. No count of unlabelled trees is assumed. -/
theorem firstTreeWick_childFactorials_bound (r : ℕ) :
    (∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
        firstTreeChildFactorials (firstTreeLabelledParent S)) ≤ r.factorial * 4^r := by
  apply le_trans _ (firstTreeChildFactorials_rooted_bound r)
  rw [← Finset.sum_image (fun x _ y _ h => firstTreeLabelledParent_injective r h)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end TiltedIsing.Impl.RG
