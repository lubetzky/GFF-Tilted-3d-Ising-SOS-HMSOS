-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationTrees
public import TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import TiltedIsing.Impl.RG.FirstTreesWickRelabel
import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import TiltedIsing.Impl.Reference.NativeUVInputTreeWeightComparison
import all TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-! # A degree-independent labelled tree price for finite window images -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference
open scoped BigOperators

private theorem labelledExtension_length_le {I X : Type*} [Fintype I] [Nonempty I]
    [PseudoMetricSpace X] [DecidableEq X] (x : I → X) :
    letI := PseudoMetricSpace.induced (Sum.elim x id : I ⊕ X → X) inferInstance
    referenceUV_steinerLength (Finset.univ.map (Function.Embedding.inl : I ↪ I ⊕ X)) ≤
      referenceUV_steinerLength (Finset.univ.image x) := by
  classical
  let P := Finset.univ.image x
  let q : I ⊕ X → X := Sum.elim x id
  let := PseudoMetricSpace.induced q inferInstance
  let l : I ↪ I ⊕ X := Function.Embedding.inl
  let r : X ↪ I ⊕ X := Function.Embedding.inr
  change referenceUV_steinerLength (Finset.univ.map l) ≤ referenceUV_steinerLength P
  apply le_csInf (steinerCosts_nonempty P (Finset.univ_nonempty.image x))
  rintro _ ⟨Y, hY, T, hT, rfl⟩
  obtain ⟨U, hU, hcost⟩ :=
    referenceUV_steinerTreeCost_embedding_le r Y hT (fun _ _ _ _ => le_rfl)
  have hbase : referenceUV_steinerLength (Y.map r) ≤ referenceUV_steinerTreeCost Y T :=
    (csInf_le (steinerCosts_bddBelow _) ⟨_, le_rfl, U, hU, rfl⟩).trans hcost
  have hzero (S : Finset I) :
      referenceUV_steinerLength (S.map l ∪ Y.map r) ≤ referenceUV_steinerLength (Y.map r) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.map_insert, Finset.insert_union]
      have hp : r (x i) ∈ S.map l ∪ Y.map r :=
        Finset.mem_union_right _ (Finset.mem_map.mpr
          ⟨x i, hY (Finset.mem_image_of_mem _ (Finset.mem_univ i)), rfl⟩)
      have h := referenceUV_steinerLength_union_le (S.map l ∪ Y.map r) {l i}
        hp (Finset.mem_singleton_self (l i))
      have hd : dist (r (x i)) (l i) = 0 := by
        change dist (x i) (x i) = 0
        exact dist_self _
      rw [Finset.union_singleton, referenceUV_steinerLength_singleton, hd,
        Real.sqrt_zero, add_zero, add_zero] at h
      exact h.trans ih
  have hN : ((Finset.univ : Finset I).map l ∪ Y.map r).Nonempty :=
    (Finset.univ_nonempty.map (f := l)).mono Finset.subset_union_left
  exact ((referenceUV_steinerLength_mono hN Finset.subset_union_left).trans (hzero _)).trans hbase

private theorem wickTree_of_graph {I : Type*} [Fintype I] [LinearOrder I] [Nonempty I]
    (G : SimpleGraph I) (hG : G.IsTree) :
    ∃ t ∈ wickSpanningTrees, forestEdgeSetGraph
      (fun e : ForestPair I => e.val.1) (fun e => e.val.2) t = G := by
  classical
  let t : Finset (ForestPair I) := Finset.univ.filter fun e => G.Adj e.val.1 e.val.2
  have h : forestEdgeSetGraph (fun e : ForestPair I => e.val.1)
      (fun e => e.val.2) t = G := by
    ext u v
    change s(u,v) ∈ (forestHistoryGraph _ _ ⊥ t.toList).edgeSet ↔ G.Adj u v
    rw [forestHistoryGraph_edgeSet]
    simp only [SimpleGraph.edgeSet_bot, Set.empty_union, Set.mem_ofPred_eq, Finset.mem_toList,
      t, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff]
    constructor
    · rintro ⟨e, he, h⟩
      rcases h with h | h
      · rw [h.1, h.2]
        exact he
      · rw [h.1, h.2]
        exact he.symm
    · intro hu
      rcases lt_or_gt_of_ne hu.ne with huv | hvu
      · exact ⟨⟨(u,v),huv⟩, hu, Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨⟨(v,u),hvu⟩, hu.symm, Or.inr ⟨rfl,rfl⟩⟩
  exact ⟨t, (firstTree_mem_wickSpanningTrees_iff t).mpr (h.symm ▸ hG), h⟩

/-- The square-root cost of a spanning tree on the labels is within
any positive additive reserve of twice the Steiner length. Distinct
labels at the same point can be joined at zero cost. -/
theorem finiteWindow_exists_labelledTree_cost_lt {I X : Type*}
    [Fintype I] [LinearOrder I] [Nonempty I] [PseudoMetricSpace X] [DecidableEq X]
    (x : I → X) (ε : ℝ) (hε : 0 < ε) :
    ∃ t ∈ (wickSpanningTrees (V := I)), (∑ e ∈ t, Real.sqrt (dist (x e.val.1) (x e.val.2))) <
      2 * referenceUV_steinerLength (Finset.univ.image x) + ε := by
  classical
  let q : I ⊕ X → X := Sum.elim x id
  let := PseudoMetricSpace.induced q inferInstance
  let l : I ↪ I ⊕ X := Function.Embedding.inl
  let S : Finset (I ⊕ X) := Finset.univ.map l
  have hS : S.Nonempty := Finset.univ_nonempty.map (f := l)
  let e : I ≃ {z // z ∈ S} := Equiv.ofBijective
    (fun i => ⟨l i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => l.injective (congrArg Subtype.val h), fun z => by
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp z.property
      exact ⟨i, Subtype.ext hi⟩⟩
  let bound := 2 * referenceUV_steinerLength (Finset.univ.image x) + ε
  have hlt : nativeUVTreeLength S < bound := by
    refine ((nativeUVTreeLength_le_twice_steinerLength S hS).trans
      (mul_le_mul_of_nonneg_left (labelledExtension_length_le x) (by norm_num))).trans_lt ?_
    exact lt_add_of_pos_right _ hε
  let : Nonempty {z // z ∈ S} := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  obtain ⟨G, _, hG⟩ := (SimpleGraph.connected_top (V := {z // z ∈ S})).exists_isTree_le
  obtain ⟨_, ⟨T, hT, rfl⟩, hTcost⟩ := exists_lt_of_csInf_lt
    (s := {c | ∃ T : SimpleGraph {z // z ∈ S}, T.IsTree ∧ c = referenceUV_steinerTreeCost S T})
    ⟨_, G, hG, rfl⟩ hlt
  let H := T.map e.symm.toEmbedding
  have hH : H.IsTree := (SimpleGraph.Iso.map e.symm T).isTree_iff.mp hT
  obtain ⟨t, ht, htGraph⟩ := wickTree_of_graph H hH
  refine ⟨t, ht, lt_of_eq_of_lt ?_ hTcost⟩
  have hEdge : treeEdges S T = H.edgeFinset.map e.toEmbedding.sym2Map := by
    apply Finset.coe_injective
    rw [coe_treeEdges, Finset.coe_map, SimpleGraph.coe_edgeFinset, SimpleGraph.edgeSet_map]
    have hc (z : Sym2 {z // z ∈ S}) :
        e.toEmbedding.sym2Map (e.symm.toEmbedding.sym2Map z) = z := by
      induction z using Sym2.inductionOn
      simp
    change T.edgeSet = e.toEmbedding.sym2Map '' (e.symm.toEmbedding.sym2Map '' T.edgeSet)
    rw [Set.image_image]
    calc
      T.edgeSet = id '' T.edgeSet := (Set.image_id _).symm
      _ = _ := Set.image_congr (fun z _ => (hc z).symm)
  have htEdge : H.edgeFinset = t.image (fun e : ForestPair I => s(e.val.1, e.val.2)) := by
    apply Finset.coe_injective
    rw [SimpleGraph.coe_edgeFinset, ← forestEdgeSetGraph_edgeFinset, SimpleGraph.coe_edgeFinset,
      htGraph]
  rw [referenceUV_steinerTreeCost, hEdge, Finset.sum_map, htEdge,
    Finset.sum_image (fun _ _ _ _ h => forestPair_endpoints_injective h)]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
