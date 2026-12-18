-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationTrees
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic

/-!
# Degree-refined counting by deleting a prescribed leaf
 Graphs keep their vertex labels throughout.
The deletion records the unique neighbor as well as the induced graph.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Labelled trees with a prescribed degree at every vertex. -/
abbrev JetKernelOneStepTreeFiber (V : Type*) [Fintype V] (d : V → ℕ) :=
  {G : SimpleGraph V // G.IsTree ∧ ∀ v, G.degree v = d v}

/-- Deleting a leaf changes only its neighbor's degree. -/
theorem jetKernelOneStep_degree_delete_leaf {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) (w : ({x : V | x ≠ v} : Set V)) :
    (G.induce {x : V | x ≠ v}).degree w = G.degree w - if G.Adj w v then 1 else 0 := by
  have hmap := G.map_neighborFinset_induce (s := {x : V | x ≠ v}) w
  have heq : G.neighborFinset w ∩ ({x : V | x ≠ v} : Set V).toFinset =
      (G.neighborFinset w).erase v := by
    ext x
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Set.mem_toFinset,
      Set.mem_setOf_eq, Finset.mem_erase]
    tauto
  rw [heq] at hmap
  have hc := congrArg Finset.card hmap
  simp only [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at hc
  rw [hc]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (by simpa using h)]
    rw [SimpleGraph.card_neighborFinset_eq_degree]
  · rw [Finset.erase_eq_self.mpr (by simpa using h),
      SimpleGraph.card_neighborFinset_eq_degree, Nat.sub_zero]

/-- The induced graph and the neighbor recover every edge of a leaf tree.
This injectivity is the counting step; no quotient of labels is used. -/
theorem jetKernelOneStep_leaf_delete_injective {V : Type*} [Fintype V]
    (v u : V) (G H : SimpleGraph V)
    (hG : ∀ w, G.Adj v w ↔ w = u) (hH : ∀ w, H.Adj v w ↔ w = u)
    (hdel : G.induce {x : V | x ≠ v} = H.induce {x : V | x ≠ v}) : G = H := by
  ext x y
  by_cases hx : x = v
  · subst x
    rw [hG, hH]
  by_cases hy : y = v
  · subst y
    rw [G.adj_comm, H.adj_comm, hG, hH]
  exact iff_of_eq (congrFun (congrFun (SimpleGraph.ext_iff.mp hdel) ⟨x, hx⟩) ⟨y, hy⟩)

/-- The unique neighbor of a prescribed leaf. -/
@[expose] noncomputable def jetKernelOneStepLeafNeighbor {V : Type*} [Fintype V]
    {d : V → ℕ} (v : V) (hv : d v = 1) (T : JetKernelOneStepTreeFiber V d) : V :=
  (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp ((T.property.2 v).trans hv)).choose

/-- The chosen neighbor is characterized by adjacency. -/
theorem jetKernelOneStepLeafNeighbor_spec {V : Type*} [Fintype V]
    {d : V → ℕ} (v : V) (hv : d v = 1) (T : JetKernelOneStepTreeFiber V d) :
    ∀ w, T.val.Adj v w ↔ w = jetKernelOneStepLeafNeighbor v hv T := by
  have h := (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp
    ((T.property.2 v).trans hv)).choose_spec
  intro w
  exact ⟨h.2 w, fun hw => hw ▸ h.1⟩

/-- A prescribed leaf can be removed without losing the tree property. -/
theorem jetKernelOneStep_delete_leaf_isTree {V : Type*} [Fintype V]
    {d : V → ℕ} (v : V) (hv : d v = 1) (T : JetKernelOneStepTreeFiber V d) :
    (T.val.induce {x : V | x ≠ v}).IsTree := by
  letI : Nonempty V := ⟨v⟩
  have hu := (jetKernelOneStepLeafNeighbor_spec v hv T _).mpr rfl
  letI : Nonempty ({x : V | x ≠ v} : Set V) := ⟨⟨_, hu.ne.symm⟩⟩
  exact {
    preconnected := (T.property.1.connected.induce_compl_singleton_of_degree_eq_one
      ((T.property.2 v).trans hv)).preconnected
    isAcyclic := T.property.1.isAcyclic.induce _ }

/-- Degree sequence after removing `v` and its edge to `u`. -/
@[expose] noncomputable def jetKernelOneStepDeletedDegrees {V : Type*} (d : V → ℕ)
    (v : V) (u : ({x : V | x ≠ v} : Set V)) (w : ({x : V | x ≠ v} : Set V)) : ℕ :=
  d w - if w = u then 1 else 0

/-- Deletion maps the degree fiber injectively into the disjoint union
of the residual degree fibers, indexed by the retained neighbor. -/
@[expose] noncomputable def jetKernelOneStepLeafDelete {V : Type*} [Fintype V]
    {d : V → ℕ} (v : V) (hv : d v = 1) (T : JetKernelOneStepTreeFiber V d) :
    (u : ({x : V | x ≠ v} : Set V)) ×
      JetKernelOneStepTreeFiber ({x : V | x ≠ v} : Set V) (jetKernelOneStepDeletedDegrees d v u) := by
  let u := jetKernelOneStepLeafNeighbor v hv T
  have hu : T.val.Adj v u := (jetKernelOneStepLeafNeighbor_spec v hv T u).mpr rfl
  refine ⟨⟨u, hu.ne.symm⟩, T.val.induce {x : V | x ≠ v},
    jetKernelOneStep_delete_leaf_isTree v hv T, ?_⟩
  intro w
  trans T.val.degree w - if T.val.Adj w v then 1 else 0
  · exact jetKernelOneStep_degree_delete_leaf T.val v w
  rw [T.property.2]
  unfold jetKernelOneStepDeletedDegrees
  congr 1
  congr 1
  apply propext
  rw [T.val.adj_comm, jetKernelOneStepLeafNeighbor_spec v hv T]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- No tree multiplicity is lost by recording the deleted neighbor. -/
theorem jetKernelOneStepLeafDelete_injective {V : Type*} [Fintype V]
    {d : V → ℕ} (v : V) (hv : d v = 1) :
    Function.Injective (jetKernelOneStepLeafDelete v hv) := by
  intro T U h
  have hu : jetKernelOneStepLeafNeighbor v hv T = jetKernelOneStepLeafNeighbor v hv U :=
    by simpa only [jetKernelOneStepLeafDelete] using congrArg (fun z => z.1.val) h
  have hd : T.val.induce {x : V | x ≠ v} = U.val.induce {x : V | x ≠ v} :=
    by simpa only [jetKernelOneStepLeafDelete] using congrArg (fun z => z.2.val) h
  apply Subtype.ext
  apply jetKernelOneStep_leaf_delete_injective v (jetKernelOneStepLeafNeighbor v hv T)
  · exact jetKernelOneStepLeafNeighbor_spec v hv T
  · simpa only [hu] using jetKernelOneStepLeafNeighbor_spec v hv U
  · exact hd

/-- Cardinal recurrence for a fixed leaf, with actual labelled trees
in each residual fiber. -/
theorem jetKernelOneStep_tree_card_leaf_bound {V : Type*} [Fintype V]
    {d : V → ℕ} (v : V) (hv : d v = 1) :
    Nat.card (JetKernelOneStepTreeFiber V d) ≤
      ∑ u : ({x : V | x ≠ v} : Set V), Nat.card (JetKernelOneStepTreeFiber
        ({x : V | x ≠ v} : Set V) (jetKernelOneStepDeletedDegrees d v u)) := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_sigma] using
    Fintype.card_le_of_injective (jetKernelOneStepLeafDelete v hv)
      (jetKernelOneStepLeafDelete_injective v hv)

end TiltedIsing.Impl.RG
