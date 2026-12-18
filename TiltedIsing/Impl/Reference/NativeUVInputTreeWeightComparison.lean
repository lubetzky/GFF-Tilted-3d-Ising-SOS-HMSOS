-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputStatement
import TiltedIsing.Impl.Reference.NativeUVInputTreeTour
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SpatialTour
import all TiltedIsing.Impl.RG.FirstTreesTraversal
import all TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import Mathlib.Tactic

/-! # Uniform comparison with the observed-site spanning-tree weight

See the proof of Lemma 5.49 [`lem:gaussian-uv-input`]. Traverse a finite extension twice and keep the
observed visits. The exponent reserve pays the comparison independently
of the period and of the number of field or source slots.
-/

public section

open SimpleGraph
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem route_edgeCost_sum {X : Type*} [PseudoMetricSpace X]
    (S : Finset X) (l : List {x // x ∈ S}) :
    ((firstTreeRouteEdges l).map (referenceUV_steinerEdgeCost S)).sum =
      match l.map Subtype.val with
      | [] => 0
      | a :: tail => item5SpatialWalkCost a tail := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b tail =>
      simp only [List.map_cons] at ih ⊢
      rw [firstTreeRouteEdges_cons_cons, List.map_cons, List.sum_cons, ih]
      rfl

private theorem walk_support_edges {V : Type*} {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) : firstTreeRouteEdges p.support = p.edges := by
  induction p with
  | nil => rfl
  | @cons a b c hab p ih =>
    have hs : p.support = b :: p.support.tail := by
      exact (List.cons_head_tail p.support_ne_nil).symm.trans
        (congrArg (fun x => x :: p.support.tail) p.head_support)
    rw [Walk.support_cons, Walk.edges_cons, ← ih, hs, firstTreeRouteEdges_cons_cons]

private theorem nativeUVTreeLength_le_route {X : Type*} [PseudoMetricSpace X]
    (S : Finset X) (hS : S.Nonempty) (l : List {x // x ∈ S}) (hl : ∀ x, x ∈ l) :
    nativeUVTreeLength S ≤ ((firstTreeRouteEdges l).map (referenceUV_steinerEdgeCost S)).sum := by
  classical
  let : Nonempty {x // x ∈ S} := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  obtain ⟨T, hT, ht⟩ := (firstTreeRouteGraph_connected l hl).exists_isTree_le
  have hsub : treeEdges S T ⊆ (firstTreeRouteEdges l).toFinset := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : T.Adj x y := by
        have hes : s(x,y) ∈ (treeEdges S T : Set _) := he
        rwa [coe_treeEdges, SimpleGraph.mem_edgeSet] at hes
      exact List.mem_toFinset.mpr (hT hxy).2
  let costs : Set ℝ := {t | ∃ U : SimpleGraph {x // x ∈ S},
    U.IsTree ∧ t = referenceUV_steinerTreeCost S U}
  have hbounded : BddBelow costs := by
    refine ⟨0, ?_⟩
    rintro _ ⟨U, _, rfl⟩
    unfold referenceUV_steinerTreeCost
    exact Finset.sum_nonneg fun e _ => steinerEdge_nonneg S e
  have hmem : referenceUV_steinerTreeCost S T ∈ costs := ⟨T, ht, rfl⟩
  unfold nativeUVTreeLength
  refine (csInf_le hbounded hmem).trans ?_
  unfold referenceUV_steinerTreeCost
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun e _ _ => steinerEdge_nonneg S e)).trans
    (sum_route_toFinset_le _ _ fun e => steinerEdge_nonneg S e)

/-- The observed-site minimum is at most twice the finite-extension
minimum. Both lengths use the square root of the metric distance. -/
theorem nativeUVTreeLength_le_twice_steinerLength {X : Type*} [PseudoMetricSpace X]
    (S : Finset X) (hS : S.Nonempty) :
    nativeUVTreeLength S ≤ 2 * referenceUV_steinerLength S := by
  classical
  obtain ⟨a, ha⟩ := hS
  refine ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp ?_).trans_eq (mul_comm _ _)
  rw [referenceUV_steinerLength]
  refine le_csInf (steinerCosts_nonempty S ⟨a,ha⟩) ?_
  rintro _ ⟨Y, hY, T, hT, rfl⟩
  let root : {x // x ∈ Y} := ⟨a,hY ha⟩
  obtain ⟨p, hp, hcost⟩ := exists_weighted_tree_tour T hT root
    (referenceUV_steinerEdgeCost Y) (steinerEdge_nonneg Y)
  have hbase : (p.edges.map (referenceUV_steinerEdgeCost Y)).sum ≤
      2 * referenceUV_steinerTreeCost Y T := by
    have he : treeEdges Y T = T.edgeFinset := by
      apply Finset.coe_injective
      rw [coe_treeEdges, SimpleGraph.coe_edgeFinset]
    unfold referenceUV_steinerTreeCost
    rwa [he]
  let l := p.support.tail.map Subtype.val
  have hs : p.support = root :: p.support.tail := by
    exact (List.cons_head_tail p.support_ne_nil).symm.trans
        (congrArg (fun x => x :: p.support.tail) p.head_support)
  rw [← walk_support_edges p, route_edgeCost_sum, hs, List.map_cons] at hbase
  change item5SpatialWalkCost a l ≤ _ at hbase
  let tail := l.filter (fun x => x ∈ S)
  have htail : ∀ x ∈ tail, x ∈ S := fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  let visits : List {x // x ∈ S} :=
    ⟨a,ha⟩ :: tail.attach.map (fun x => ⟨x.val, htail x.val x.property⟩)
  have hvisits : ∀ x, x ∈ visits := by
    intro x
    by_cases he : x.val = a
    · exact List.mem_cons.mpr (Or.inl (Subtype.ext he))
    · have hx := hp ⟨x.val, hY x.property⟩
      rw [hs, List.mem_cons] at hx
      have hmem : x.val ∈ l :=
        List.mem_map.mpr ⟨_, hx.resolve_left (fun e => he (congrArg Subtype.val e)), rfl⟩
      have hfiltered : x.val ∈ tail :=
        List.mem_filter.mpr ⟨hmem, decide_eq_true x.property⟩
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨⟨x.val, hfiltered⟩, List.mem_attach _ _, Subtype.ext rfl⟩)
  have hmap : visits.map Subtype.val = a :: tail := by
    simp only [visits, List.map_cons, List.map_map, Function.comp_def, List.attach_map_subtype_val]
  have hb := nativeUVTreeLength_le_route S ⟨a,ha⟩ visits hvisits
  rw [route_edgeCost_sum, hmap] at hb
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    ((hb.trans ((item5SpatialWalkCost_sublist (List.filter_sublist (l := l)) a).trans hbase)).trans_eq
      (mul_comm _ _))

/-- At the same exponent parameter, the Steiner majorant controls the
native weight, including both diameter moments. -/
theorem nativeUVWeight_le_steinerTupleWeight {I X : Type*} [Fintype I] [Nonempty I]
    [PseudoMetricSpace X] (κ : ℝ) (hκ : 0 ≤ κ) (x : I → X) :
    nativeUVWeight κ x ≤ ENNReal.ofReal (by classical exact referenceUV_steinerTupleWeight κ x) := by
  classical
  unfold nativeUVWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ κ * (2 * referenceUV_steinerLength (Finset.univ.image x)) :=
      mul_le_mul_of_nonneg_left (nativeUVTreeLength_le_twice_steinerLength _
        (Finset.univ_nonempty.image x)) hκ
    _ = _ := by ring

/-- The spatial comparison on the square torus is uniform in its side
length and in the number of retained positions. -/
theorem nativeUVWeight_le_torusSteinerWeight {I : Type*} [Fintype I] [Nonempty I]
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ) (x : I → ℝ × ℝ) :
    nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ≤ referenceUV_torusSteinerWeight L κ x := by
  unfold referenceUV_torusSteinerWeight
  have h := nativeUVWeight_le_steinerTupleWeight κ hκ (referenceUV_toSquareTorus L ∘ x)
  have hdec : Classical.decEq (ReferenceUVSquareTorus L) =
      (inferInstance : DecidableEq (ReferenceUVSquareTorus L)) := Subsingleton.elim _ _
  change _ ≤ ENNReal.ofReal (@referenceUV_steinerTupleWeight _ _ _ _
    (Classical.decEq (ReferenceUVSquareTorus L)) κ (referenceUV_toSquareTorus L ∘ x)) at h
  rwa [hdec] at h

end TiltedIsing.Impl.Reference
