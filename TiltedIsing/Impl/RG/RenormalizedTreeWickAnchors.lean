-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeRealShiftShell
public import TiltedIsing.Impl.RG.TruncatedExpectationTrees
import Mathlib.Tactic

/-!
# Rooted coordinates extracted from the actual Wick spanning trees

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. A connected forest in the Berezin cumulant is an actual
finite graph tree. Its root may be any child. Choosing shortest paths to
that root gives a decreasing parent map, with exactly one edge per
non-root child. Independent edge displacements and pinned child anchors
are in bijection on the infinite lattice. No topological numbering or
spanning-tree parametrization is required as an additional input.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Every non-root vertex of a connected graph has an adjacent vertex
strictly closer to the root. This extracts spatial coordinates from the
graph appearing in the forest formula (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedAnchor_exists_parent {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) (root : V) (v : V) (hv : v ≠ root) :
    ∃ w, G.Adj v w ∧ G.dist w root < G.dist v root := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v root
  cases p with
  | nil => exact (hv rfl).elim
  | @cons u w z hadj p =>
      refine ⟨w, hadj, ?_⟩
      have ht := G.dist_le p
      simp only [SimpleGraph.Walk.length_cons] at hp
      omega

/-- The actual rooted parent selected from a graph's shortest paths.
Its definition contains no analytic estimates (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def renormalizedAnchorParent {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) (root : V) (v : {v : V // v ≠ root}) : V :=
  (renormalizedAnchor_exists_parent G hc root v.1 v.2).choose

/-- A selected parent is joined to its child by an actual graph edge. -/
theorem renormalizedAnchorParent_adj {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) (root : V) (v : {v : V // v ≠ root}) :
    G.Adj v.1 (renormalizedAnchorParent G hc root v) :=
  (renormalizedAnchor_exists_parent G hc root v.1 v.2).choose_spec.1

/-- Parent recursion terminates by graph distance to the root. -/
theorem renormalizedAnchorParent_decreases {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) (root : V) (v : {v : V // v ≠ root}) :
    G.dist (renormalizedAnchorParent G hc root v) root < G.dist v.1 root :=
  (renormalizedAnchor_exists_parent G hc root v.1 v.2).choose_spec.2

/-- Reconstruct all child anchors from independent parent-edge
increments. The root is pinned to zero (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def renormalizedGraphAnchorPosition
    {V X : Type*} [AddCommGroup X] (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (d : {v : V // v ≠ root} → X) (v : V) : X :=
  if hv : v = root then 0 else
    renormalizedGraphAnchorPosition G hc root d
      (renormalizedAnchorParent G hc root ⟨v, hv⟩) + d ⟨v, hv⟩
termination_by G.dist v root
decreasing_by exact renormalizedAnchorParent_decreases G hc root _

@[simp] theorem renormalizedGraphAnchorPosition_root
    {V X : Type*} [AddCommGroup X] (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (d : {v : V // v ≠ root} → X) :
    renormalizedGraphAnchorPosition G hc root d root = 0 := by
  rw [renormalizedGraphAnchorPosition]
  simp

/-- Edge increments are recovered exactly, including all non-root
anchors of the actual forest graph. -/
theorem renormalizedGraphAnchorPosition_child
    {V X : Type*} [AddCommGroup X] (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (d : {v : V // v ≠ root} → X) (v : {v : V // v ≠ root}) :
    renormalizedGraphAnchorPosition G hc root d v.1 =
      renormalizedGraphAnchorPosition G hc root d
        (renormalizedAnchorParent G hc root v) + d v := by
  rw [renormalizedGraphAnchorPosition]
  simp only [v.2, ↓reduceDIte]

/-- Inverse reconstruction uses only paths in the actual connected
forest graph, never ambient paths between different components. -/
theorem renormalizedGraphAnchorPosition_reconstruct
    {V X : Type*} [AddCommGroup X] (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (x : V → X) (hx : x root = 0) (v : V) :
    renormalizedGraphAnchorPosition G hc root
      (fun w => x w.1 - x (renormalizedAnchorParent G hc root w)) v = x v := by
  induction hdist : G.dist v root using Nat.strong_induction_on generalizing v with
  | h n ih =>
      by_cases hv : v = root
      · subst v
        simp [hx]
      · rw [renormalizedGraphAnchorPosition_child G hc root _ ⟨v, hv⟩]
        rw [ih _ (by simpa only [hdist] using
          renormalizedAnchorParent_decreases G hc root ⟨v, hv⟩) _ rfl]
        exact add_sub_cancel _ _

/-- Independent parent-edge displacements and the actual pinned child
anchors are in bijection. Applies to ℤ² without a volume cutoff. -/
@[expose] noncomputable def renormalizedGraphAnchorEquiv
    {V X : Type*} [AddCommGroup X] (G : SimpleGraph V) (hc : G.Connected) (root : V) :
    ({v : V // v ≠ root} → X) ≃ {x : V → X // x root = 0} where
  toFun d := ⟨renormalizedGraphAnchorPosition G hc root d,
    renormalizedGraphAnchorPosition_root G hc root d⟩
  invFun x v := x.1 v.1 - x.1 (renormalizedAnchorParent G hc root v)
  left_inv d := by
    funext v
    change renormalizedGraphAnchorPosition G hc root d v.1 - _ = _
    rw [renormalizedGraphAnchorPosition_child]
    exact add_sub_cancel_left _ _
  right_inv x := by
    apply Subtype.ext
    funext v
    exact renormalizedGraphAnchorPosition_reconstruct G hc root x.1 x.2 v

/-- Each selected parent edge is an edge of the ORIGINAL graph. -/
@[expose] noncomputable def renormalizedAnchorParentEdge {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) (root : V) :
    {v : V // v ≠ root} → G.edgeSet := fun v =>
  ⟨s(v.1, renormalizedAnchorParent G hc root v),
    (SimpleGraph.mem_edgeSet G).mpr (renormalizedAnchorParent_adj G hc root v)⟩

/-- Different non-root children select different undirected edges;
strict distance decrease rules out opposite orientations. -/
theorem renormalizedAnchorParentEdge_injective {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) (root : V) :
    Function.Injective (renormalizedAnchorParentEdge G hc root) := by
  intro v w heq
  have he := Sym2.eq_iff.mp (congrArg Subtype.val heq)
  rcases he with he | he
  · exact Subtype.ext he.1
  · have hv := renormalizedAnchorParent_decreases G hc root v
    have hw := renormalizedAnchorParent_decreases G hc root w
    rw [he.2, he.1] at hv
    omega

/-- For a finite TREE every original edge occurs once as a parent edge.
Thus the coordinates do not discard any edge of a Wick spanning tree
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedAnchorParentEdge_bijective {V : Type*} [Fintype V]
    (G : SimpleGraph V) (ht : G.IsTree) (root : V) :
    Function.Bijective (renormalizedAnchorParentEdge G ht.connected root) := by
  have hcard : Fintype.card {v : V // v ≠ root} = Fintype.card G.edgeSet := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have h := ht.card_edgeFinset
    rw [SimpleGraph.edgeFinset_card] at h
    omega
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨renormalizedAnchorParentEdge_injective G ht.connected root, hcard⟩

/-- Rooted edge coordinates extracted from each actual Wick spanning
forest, with no extra graph or parent-map hypothesis. -/
theorem renormalizedWickTree_parent_edges {n : ℕ}
    (S : Finset (ForestPair (Fin (n + 1)))) (hS : S ∈ wickSpanningTrees)
    (root : Fin (n + 1)) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n + 1)) => e.1.1)
      (fun e => e.1.2) S
    Function.Bijective (renormalizedAnchorParentEdge G
      (wickSpanningTrees_isTree hS).connected root) := by
  exact renormalizedAnchorParentEdge_bijective _ (wickSpanningTrees_isTree hS) root

end TiltedIsing.Impl.RG
