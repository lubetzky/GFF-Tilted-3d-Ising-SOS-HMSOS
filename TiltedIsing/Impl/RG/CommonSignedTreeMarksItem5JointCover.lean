-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkSteiner
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource

import Mathlib.Tactic

/-! # The joined spatial cover retains the ordered source sites -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- One child's spatial cover uses its complete field word and the
positions of precisely its allocated source occurrences. A repeated
site may be represented once in the cover, while its source occurrences
remain distinct in the allocation. -/
@[expose] noncomputable def item5ChildSites {r q n m : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (s : ℝ)
    (x : Fin (q + q + n) → Pt) (y : Fin m → Pt) (owner : Fin m → Fin (r + 1))
    (i : Fin (r + 1)) : Finset (ℝ × ℝ) :=
  wickSpatialSites s (fun j => x ((d.words i).get j)) ∪
    (Finset.univ.filter fun l => owner l = i).image (fun l => s • rgIntegerDisplacement (y l))

/-- At a compatible Wick history the joined child covers contain all
retained fields and all source sites. This is the same occurrence tree
before and after marking any coefficient. A selected line is charged
once, even when both paths use it. -/
theorem item5_wickSpatialLength_joint_le_of_history {r q n m : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex) (s : ℝ) (hs : 0 ≤ s)
    (x : Fin (q + q + n) → Pt) (y : Fin m → Pt) (owner : Fin m → Fin (r + 1)) :
    wickSpatialLength (wickSpatialSites s (Fin.append (fun i => x (Fin.natAdd (q + q) i)) y)) ≤
      (∑ i, wickSpatialLength (item5ChildSites d s x y owner i)) +
      ∑ k, conditionalRGScaledEdgeLength s (wickLineSites h.2.val x k).1
        (wickLineSites h.2.val x k).2 := by
  classical
  let T := h.1
  let G := firstTreeWickGraph T.val
  let f (i : Fin r) : G.edgeSet :=
    ⟨s(i.succ, firstTreeLabelledParent T i),
      G.mem_edgeSet.mpr (firstTreeLabelledParent_spec T i).1⟩
  let E : Fin r ≃ G.edgeSet := Equiv.ofBijective f ⟨
    fun _ _ he => firstTreeLabelledParent_edge_injective T (congrArg Subtype.val he),
    fun e => by
      have he : e.val ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr e.property
      rw [← firstTreeLabelledParent_edges T] at he
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      exact ⟨i, Subtype.ext hi⟩⟩
  let k := E.trans (jetKernelOneStepEdgeListEquiv T.val).symm
  let S := item5ChildSites d s x y owner
  let U := wickSpatialSites s (Fin.append (fun i => x (Fin.natAdd (q + q) i)) y)
  have hfield (j : Fin (q + q + n)) :
      s • rgIntegerDisplacement (x j) ∈ S (d.owner j) := by
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    exact ⟨d.wordSlot j, Finset.mem_univ _,
      congrArg (fun i => s • rgIntegerDisplacement (x i)) (d.get_wordSlot j)⟩
  have hsource (j : Fin m) : s • rgIntegerDisplacement (y j) ∈ S (owner j) := by
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  have hU : U ⊆ Finset.univ.biUnion S := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    cases j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hfield _⟩
    | right j =>
      rw [Fin.append_right]
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hsource j⟩
  let bslot (i : Fin r) := Fin.castAdd n (Fin.castAdd q
    (jetKernelOneStepHistoryBlackEmbedding h.2.val (k i)))
  let wslot (i : Fin r) := Fin.castAdd n (Fin.natAdd q
    (jetKernelOneStepHistoryWhiteEmbedding h.2.val (k i)))
  have hend (i : Fin r) :
      s(d.owner (bslot i), d.owner (wslot i)) =
        s(i.succ, firstTreeLabelledParent T i) := by
    have hline := jetKernelOneStep_history_embedding_endpoints T.val.toList d.blackVertex
      d.whiteVertex h.2.val (Finset.mem_filter.mp h.2.property).2 (k i)
    change s(d.blackVertex (jetKernelOneStepHistoryBlackEmbedding h.2.val (k i)),
      d.whiteVertex (jetKernelOneStepHistoryWhiteEmbedding h.2.val (k i))) = (E i).val
    exact hline.trans (congrArg Subtype.val
      ((jetKernelOneStepEdgeListEquiv T.val).apply_symm_apply (E i)))
  have hslots (i : Fin r) : ∃ u v : Fin (q + q + n),
      d.owner u = firstTreeLabelledParent T i ∧ d.owner v = i.succ ∧
        (u = bslot i ∧ v = wslot i ∨ u = wslot i ∧ v = bslot i) := by
    rcases Sym2.eq_iff.mp (hend i) with hbw | hwb
    · exact ⟨_, _, hbw.2, hbw.1, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, hwb.1, hwb.2, Or.inl ⟨rfl, rfl⟩⟩
  choose u v hu hv huv using hslots
  have hm₁ (i : Fin r) : s • rgIntegerDisplacement (x (u i)) ∈ S (firstTreeLabelledParent T i) :=
    hu i ▸ hfield (u i)
  have hm₂ (i : Fin r) : s • rgIntegerDisplacement (x (v i)) ∈ S i.succ := hv i ▸ hfield (v i)
  refine (wickSpatialLength_retained_le_joined T S U hU
    (fun i => s • rgIntegerDisplacement (x (u i)))
    (fun i => s • rgIntegerDisplacement (x (v i))) hm₁ hm₂).trans ?_
  apply add_le_add_right
  calc
    _ ≤ ∑ i, conditionalRGScaledEdgeLength s (wickLineSites h.2.val x (k i)).1
        (wickLineSites h.2.val x (k i)).2 := by
      apply Finset.sum_le_sum
      intro i _
      rcases huv i with ⟨hu', hv'⟩ | ⟨hu', hv'⟩ <;> rw [hu', hv']
      · exact wickSpatial_scaledEdge_le s hs _ _
      · rw [dist_comm]
        exact wickSpatial_scaledEdge_le s hs _ _
    _ = _ := k.sum_comp (fun i => conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val x i).1 (wickLineSites h.2.val x i).2)

end TiltedIsing.Impl.RG.Packet3
