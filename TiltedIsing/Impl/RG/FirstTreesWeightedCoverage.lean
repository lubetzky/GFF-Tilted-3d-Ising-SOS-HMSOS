-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSupportTraversal
import Mathlib.Tactic

/-! # Weighted coverage by a contraction/support graph

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Support edges, contraction edges and external legs may
have different lengths. A finite connected graph admits a covering
traversal tree costing no more than the sum of all its edge costs.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The actual stretched occurrence cost transported along a vertex map. -/
@[expose] noncomputable def firstTreeMappedEdgeCost {A : Type*}
    (f : A → FieldOccurrence) (e : Sym2 A) : ℝ :=
  Sym2.lift ⟨fun x y => occurrenceEdgeCost (f x) (f y), by
    intro x y
    simp only [firstTreeOccurrenceEdgeCost_eq,norm_sub_rev]⟩ e

theorem firstTreeMappedEdgeCost_nonneg {A : Type*}
    (f : A → FieldOccurrence) (e : Sym2 A) : 0 ≤ firstTreeMappedEdgeCost f e := by
  induction e using Sym2.inductionOn
  exact firstTreeOccurrenceEdgeCost_nonneg _ _

private noncomputable def internal_edges {A : Type*} [Fintype A]
    (G : SimpleGraph A) (U : Finset A) : Finset (Sym2 A) :=
  G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ U)

/-- The root can be prescribed. Coverage is constructed by adding a new
vertex across a cut edge; each added edge is charged only once. -/
theorem firstTreeWeightedSupport_exists_plan {A : Type*} [Fintype A]
    (G : SimpleGraph A) (hG : G.Connected) (f : A → FieldOccurrence) (root : A) :
    ∃ t : FirstTreeTraversalPlan,
      t.root = f root ∧ t.support = Finset.univ.image f ∧
        t.cost ≤ ∑ e ∈ G.edgeFinset, firstTreeMappedEdgeCost f e := by
  let budget (U : Finset A) := ∑ e ∈ internal_edges G U, firstTreeMappedEdgeCost f e
  let good (U : Finset A) : Prop := root ∈ U ∧ ∃ t : FirstTreeTraversalPlan,
    t.root = f root ∧ t.support = U.image f ∧ t.cost ≤ budget U
  let choices := (Finset.univ : Finset (Finset A)).filter good
  have hbase : {root} ∈ choices := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp, .point (f root),rfl,?_,?_⟩
    · simp [FirstTreeTraversalPlan.support]
    · exact Finset.sum_nonneg (fun e _ => firstTreeMappedEdgeCost_nonneg f e)
  obtain ⟨U,hU,hmax⟩ := Finset.exists_max_image choices Finset.card ⟨{root},hbase⟩
  obtain ⟨hroot,t,htroot,htsupp,htcost⟩ := (Finset.mem_filter.mp hU).2
  have hfull : U = Finset.univ := by
    by_contra hproper
    obtain ⟨x,hx,y,hy,hxy⟩ := firstTreeSupport_cross_edge G hG U ⟨root,hroot⟩ hproper
    let e : Sym2 A := s(x,y)
    have heG : e ∈ G.edgeFinset := by simpa [e] using hxy
    have heold : e ∉ internal_edges G U := by
      intro h
      exact hy ((Finset.mem_filter.mp h).2 y (by simp [e]))
    have henew : e ∈ internal_edges G (insert y U) := by
      refine Finset.mem_filter.mpr ⟨heG,?_⟩
      intro z hz
      have hz' : z = x ∨ z = y := by simpa [e] using hz
      rcases hz' with rfl | rfl
      · exact Finset.mem_insert_of_mem hx
      · exact Finset.mem_insert_self _ _
    have hsub : insert e (internal_edges G U) ⊆ internal_edges G (insert y U) := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact henew
      · obtain ⟨haG,haU⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨haG,fun z hz => Finset.mem_insert_of_mem (haU z hz)⟩
    have hb : budget U + firstTreeMappedEdgeCost f e ≤ budget (insert y U) := by
      have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun a _ _ => firstTreeMappedEdgeCost_nonneg f a)
      simpa only [budget,Finset.sum_insert heold,add_comm] using hs
    let t' := t.attach (f x) (.point (f y))
    have hx' : f x ∈ t.support := by rw [htsupp]; exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
    have ht'cost : t'.cost ≤ budget (insert y U) := by
      rw [FirstTreeTraversalPlan.attach_cost t (f x) (.point (f y)) hx']
      change t.cost + 0 + occurrenceEdgeCost (f x) (f y) ≤ budget (insert y U)
      change budget U + occurrenceEdgeCost (f x) (f y) ≤ budget (insert y U) at hb
      linarith
    have ht'supp : t'.support = (insert y U).image f := by
      rw [FirstTreeTraversalPlan.attach_support,htsupp]
      simp [FirstTreeTraversalPlan.support,Finset.union_singleton]
    have hnew : insert y U ∈ choices := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Finset.mem_insert_of_mem hroot,t',
        (t.attach_root _ _).trans htroot,ht'supp,ht'cost⟩
    have hm := hmax _ hnew
    rw [Finset.card_insert_of_notMem hy] at hm
    omega
  refine ⟨t,htroot,by simpa [hfull] using htsupp,htcost.trans ?_⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun e _ _ => firstTreeMappedEdgeCost_nonneg f e)

/-- The actual anchored external-tree length is paid by twice the
weighted edges of any connected covering graph. -/
theorem firstTreeAnchoredLength_le_twice_graph {A : Type*} [Fintype A]
    (G : SimpleGraph A) (hG : G.Connected) (f : A → FieldOccurrence)
    (S : Finset FieldOccurrence) (hS : S.Nonempty)
    (hcover : S ⊆ Finset.univ.image f) :
    anchoredTreeLength S ≤ 2 * ∑ e ∈ G.edgeFinset, firstTreeMappedEdgeCost f e := by
  obtain ⟨t,_,htsupp,htcost⟩ := firstTreeWeightedSupport_exists_plan G hG f
    (Classical.choice hG.nonempty)
  exact (firstTreeAnchoredLength_le_twice_tree t S hS (by simpa [htsupp] using hcover)).trans
    (by linarith)

end TiltedIsing.Impl.RG
