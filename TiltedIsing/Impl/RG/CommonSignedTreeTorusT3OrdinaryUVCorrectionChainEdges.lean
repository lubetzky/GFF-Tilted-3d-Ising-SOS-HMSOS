-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainPaths
public import TiltedIsing.Impl.RG.RenormalizedTreeWickAnchors

/-! # The selected pairs at each correction-chain position -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- Reading the tree edges in a finite set's native list order is a
bijection to its graph edges. -/
@[expose] noncomputable def physicalT3WickEdgeOrder
    {V : Type*} [Fintype V] [LinearOrder V] (S : Finset (ForestPair V)) :
    let G := forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S
    Fin S.toList.length ≃ G.edgeSet := by
  intro G
  let endpoints (i : Fin S.toList.length) :=
    s((S.toList.get i).val.1,(S.toList.get i).val.2)
  let e (i : Fin S.toList.length) : G.edgeSet := ⟨endpoints i, by
    apply SimpleGraph.mem_edgeFinset.mp
    rw [forestEdgeSetGraph_edgeFinset]
    exact Finset.mem_image.mpr ⟨S.toList.get i, Finset.mem_toList.mp (List.get_mem ..), rfl⟩⟩
  apply Equiv.ofBijective e
  constructor
  · intro i j h
    exact S.nodup_toList.injective_get
      (forestPair_endpoints_injective (congrArg Subtype.val h))
  · intro edge
    have h := SimpleGraph.mem_edgeFinset.mpr edge.property
    rw [forestEdgeSetGraph_edgeFinset] at h
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hp)
    refine ⟨i,Subtype.ext ?_⟩
    change endpoints i = edge.val
    rw [show endpoints i = s(p.val.1,p.val.2) from
      congrArg (fun f : ForestPair V => s(f.val.1,f.val.2)) hi, he]

/-- Every step of the four native chains selects an edge of the native
ordered deletion history. This keeps both original contracted
occurrences attached to that edge. -/
@[expose] noncomputable def physicalT3_taggedQuartic_chainEdge
    {n q : ℕ} (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+4))
    (tag : Fin (n+1)) (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    {S : Finset (ForestPair (Fin (n+1)))} (hS : S ∈ wickSpanningTrees)
    (h : JetKernelOneStepCompatibleHistories S.toList a.blackVertex a.whiteVertex)
    (π : Equiv.Perm (Fin 4)) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1)
      (fun e => e.1.2) S
    let recv (l : Fin 4) := a.owner (Fin.natAdd (q+q) (π.symm l))
    (Σ l : Fin 4, Fin (G.dist (recv l) tag)) ≃ Fin S.toList.length := by
  intro G recv
  let ht : G.IsTree := wickSpanningTrees_isTree hS
  let edge := Equiv.ofBijective (renormalizedAnchorParentEdge G ht.connected tag)
    (renormalizedAnchorParentEdge_bijective G ht tag)
  exact (physicalT3_taggedQuartic_chainPosition a tag hlen hS h π).symm.trans
    (edge.trans (physicalT3WickEdgeOrder S).symm)

/-- If each original selected pair of the first history occurs in the
second, then every original edge of the first occurs in the second.
The statement reads the deletion history on original labels. -/
theorem physicalT3_wickTree_subset_of_selectedPairs_subset
    {s q : ℕ} {b w : Fin q → Fin s}
    (v v' : JetKernelOneStepWickHistories b w)
    (h : ∀ i : Fin v.1.val.toList.length, ∃ j : Fin v'.1.val.toList.length,
      jetKernelOneStepHistoryBlackEmbedding v.2.val i =
        jetKernelOneStepHistoryBlackEmbedding v'.2.val j ∧
      jetKernelOneStepHistoryWhiteEmbedding v.2.val i =
        jetKernelOneStepHistoryWhiteEmbedding v'.2.val j) :
    v.1.val ⊆ v'.1.val := by
  intro e he
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr he)
  obtain ⟨j,hb,hw⟩ := h i
  have e₁ := jetKernelOneStep_history_embedding_endpoints v.1.val.toList b w v.2.val
    (Finset.mem_filter.mp v.2.property).2 i
  have e₂ := jetKernelOneStep_history_embedding_endpoints v'.1.val.toList b w v'.2.val
    (Finset.mem_filter.mp v'.2.property).2 j
  rw [hb, hw, e₂, hi] at e₁
  have heq := forestPair_endpoints_injective e₁
  rw [← heq]
  exact Finset.mem_toList.mp (List.get_mem ..)

/-- The selected pairs determine the full native deletion history.
The native tree determines their order, even when different slots
share an owner or physical data. -/
theorem physicalT3_wickHistory_eq_of_selectedPairs_eq
    {s q : ℕ} {b w : Fin q → Fin s}
    (v v' : JetKernelOneStepWickHistories b w)
    (h : ∀ i : Fin v.1.val.toList.length, ∃ j : Fin v'.1.val.toList.length,
      jetKernelOneStepHistoryBlackEmbedding v.2.val i =
        jetKernelOneStepHistoryBlackEmbedding v'.2.val j ∧
      jetKernelOneStepHistoryWhiteEmbedding v.2.val i =
        jetKernelOneStepHistoryWhiteEmbedding v'.2.val j)
    (h' : ∀ j : Fin v'.1.val.toList.length, ∃ i : Fin v.1.val.toList.length,
      jetKernelOneStepHistoryBlackEmbedding v'.2.val j =
        jetKernelOneStepHistoryBlackEmbedding v.2.val i ∧
      jetKernelOneStepHistoryWhiteEmbedding v'.2.val j =
        jetKernelOneStepHistoryWhiteEmbedding v.2.val i) :
    v = v' := by
  have heq := Finset.Subset.antisymm (physicalT3_wickTree_subset_of_selectedPairs_subset v v' h)
    (physicalT3_wickTree_subset_of_selectedPairs_subset v' v h')
  obtain ⟨S,a⟩ := v
  obtain ⟨S',a'⟩ := v'
  change S.val = S'.val at heq
  have ht : S = S' := Subtype.ext heq
  subst S'
  suffices ha : a = a' by
    exact congrArg (fun t => (⟨S,t⟩ : JetKernelOneStepWickHistories b w)) ha
  apply Subtype.ext
  apply jetKernelOneStep_history_embeddings_injective
  have hslot (i : Fin S.val.toList.length) :
      jetKernelOneStepHistoryBlackEmbedding a.val i = jetKernelOneStepHistoryBlackEmbedding a'.val i ∧
      jetKernelOneStepHistoryWhiteEmbedding a.val i = jetKernelOneStepHistoryWhiteEmbedding a'.val i := by
    obtain ⟨j,hb,hw⟩ := h i
    have e₁ := jetKernelOneStep_history_embedding_endpoints S.val.toList b w a.val
      (Finset.mem_filter.mp a.property).2 i
    have e₂ := jetKernelOneStep_history_embedding_endpoints S.val.toList b w a'.val
      (Finset.mem_filter.mp a'.property).2 j
    change jetKernelOneStepHistoryBlackEmbedding a.val i =
      jetKernelOneStepHistoryBlackEmbedding a'.val j at hb
    change jetKernelOneStepHistoryWhiteEmbedding a.val i =
      jetKernelOneStepHistoryWhiteEmbedding a'.val j at hw
    rw [hb,hw,e₂] at e₁
    have hij := S.val.nodup_toList.injective_get (forestPair_endpoints_injective e₁.symm)
    simpa only [hij] using And.intro hb hw
  exact Prod.ext (Function.Embedding.ext fun i => (hslot i).1)
    (Function.Embedding.ext fun i => (hslot i).2)

end TiltedIsing.Impl.RG.Packet3
