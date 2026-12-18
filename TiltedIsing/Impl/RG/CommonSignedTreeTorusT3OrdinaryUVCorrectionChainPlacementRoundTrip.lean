-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainOccurrenceReadback
import Mathlib.Tactic

/-! # The original tree on a realized reference placement -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- The grouped selected pairs force the actual native tree to be the
reference tree. Its receiving depths and parents can therefore be read
back with the original labelled placement. -/
theorem physicalT3_chainPlacement_geometry_of_groupedLabels
    {n : ℕ} (length : Fin 4 → ℕ)
    (label : PhysicalT3ReferenceChainVertex length ≃ Fin (n+1))
    (black : Fin 4 → Bool) (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n)
    (a : GaussianOccurrenceFamily (Fin (n+1)) (n+n+4))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (π : Equiv.Perm (Fin 4))
    (e : Equiv.Perm (Fin (n+n+4))) (σ τ : Equiv.Perm (Fin n))
    (hB : ∀ i, e (Fin.castAdd 4 (Fin.castAdd n i)) = Fin.castAdd 4 (Fin.castAdd n (σ i)))
    (hW : ∀ i, e (Fin.castAdd 4 (Fin.natAdd n i)) = Fin.castAdd 4 (Fin.natAdd n (τ i)))
    (hE : ∀ i, e (Fin.natAdd (n+n) i) = Fin.natAdd (n+n) (π i))
    (hpair : ∀ i, σ (jetKernelOneStepHistoryBlackEmbedding H.2.val i) =
      τ (jetKernelOneStepHistoryWhiteEmbedding H.2.val i))
    (howner : ∀ j, a.owner j =
      label (physicalT3ChainSlotOwner (physicalT3ChainGroupedSlots black edge (e j)))) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) H.1.val
    let recv (l : Fin 4) := a.owner (Fin.natAdd (n+n) (π.symm l))
    (∀ l, label (physicalT3ReferenceChainReceiving length l) = recv l ∧
      G.dist (recv l) (label none) = length l) ∧
    ∀ v : {v : Fin (n+1) // v ≠ label none},
      renormalizedAnchorParent G (wickSpanningTrees_isTree H.1.property).connected (label none) v =
        label (physicalT3ReferenceChainParent (label.symm v.val)) := by
  intro G recv
  obtain ⟨S,hS,hdepth,hparent⟩ := physicalT3_referenceChainTree length label
  let G' := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) S
  have hsub : H.1.val ⊆ S := by
    intro p hp
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hp)
    let b := jetKernelOneStepHistoryBlackEmbedding H.2.val i
    let w := jetKernelOneStepHistoryWhiteEmbedding H.2.val i
    let s : Σ l : Fin 4, Fin (length l) := edge.symm (σ b)
    let par := physicalT3ReferenceChainParent (length := length)
    have hs : edge s = σ b := edge.apply_symm_apply _
    have hmatch : σ b = τ w := hpair i
    have hb : a.blackVertex b = label (if true = black s.1 then par (some s) else some s) := by
      change a.owner (Fin.castAdd 4 (Fin.castAdd n b)) = _
      rw [howner, hB, ← hs]
      exact congrArg label ((congrArg physicalT3ChainSlotOwner
        (physicalT3_chainGroupedSlots_contracted black edge s true)).trans
        (physicalT3_chainContractedSlot_owner black s true))
    have hw : a.whiteVertex w = label (if false = black s.1 then par (some s) else some s) := by
      change a.owner (Fin.castAdd 4 (Fin.natAdd n w)) = _
      rw [howner, hW, ← hmatch, ← hs]
      exact congrArg label ((congrArg physicalT3ChainSlotOwner
        (physicalT3_chainGroupedSlots_contracted black edge s false)).trans
        (physicalT3_chainContractedSlot_owner black s false))
    have hend : s(a.blackVertex b,a.whiteVertex w) = s(label (some s),label (par (some s))) := by
      rw [hb,hw]
      cases h : black s.1
      · simp [h]
      · simpa only [h, Bool.false_eq_true, eq_self_iff_true, ite_true, ite_false] using
          (Sym2.eq_swap : s(label (par (some s)),label (some s)) = s(label (some s),label (par (some s))))
    let child : {v : Fin (n+1) // v ≠ label none} :=
      ⟨label (some s), fun he => Option.some_ne_none _ (label.injective he)⟩
    have hpar : renormalizedAnchorParent G' (wickSpanningTrees_isTree hS).connected
        (label none) child = label (par (some s)) :=
      (hparent child).trans (congrArg (label ∘ par) (label.symm_apply_apply _))
    have hmem := (renormalizedAnchorParentEdge G' (wickSpanningTrees_isTree hS).connected
      (label none) child).property
    change s(label (some s), renormalizedAnchorParent G'
      (wickSpanningTrees_isTree hS).connected (label none) child) ∈ G'.edgeSet at hmem
    rw [hpar, ← hend] at hmem
    have he := jetKernelOneStep_history_embedding_endpoints H.1.val.toList _ _ H.2.val
      (Finset.mem_filter.mp H.2.property).2 i
    rw [show s(a.blackVertex b,a.whiteVertex w) = s(p.val.1,p.val.2) from
      he.trans (congrArg (fun e : ForestPair (Fin (n+1)) => s(e.val.1,e.val.2)) hi)] at hmem
    have hf := SimpleGraph.mem_edgeFinset.mpr hmem
    rw [forestEdgeSetGraph_edgeFinset] at hf
    obtain ⟨p',hp',heq⟩ := Finset.mem_image.mp hf
    exact forestPair_endpoints_injective heq ▸ hp'
  have ht : H.1.val = S := Finset.eq_of_subset_of_card_le hsub
    (Nat.le_of_succ_le_succ ((wickSpanningTrees_card hS).trans (wickSpanningTrees_card H.1.property).symm).le)
  have hrecv (l : Fin 4) : recv l = label (physicalT3ReferenceChainReceiving length l) := by
    dsimp only [recv]
    rw [howner, hE, Equiv.apply_symm_apply, physicalT3_chainGroupedSlots_receiving,
      physicalT3_chainReceivingSlot_owner]
  have hG : G = G' := congrArg (forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1)
    (fun e => e.1.2)) ht
  constructor
  · intro l
    exact ⟨(hrecv l).symm, (congrArg (fun G : SimpleGraph (Fin (n+1)) => G.dist (recv l) (label none)) hG).trans
      ((congrArg (fun v => G'.dist v (label none)) (hrecv l)).trans (hdepth l))⟩
  · intro v
    have he : H.1 = ⟨S,hS⟩ := Subtype.ext ht
    have hh := hparent v
    exact (congrArg (fun T : {S : Finset (ForestPair (Fin (n+1))) // S ∈ wickSpanningTrees} =>
      renormalizedAnchorParent (forestEdgeSetGraph (fun e => e.1.1) (fun e => e.1.2) T.val)
        (wickSpanningTrees_isTree T.property).connected (label none) v) he).trans hh

/-- A row with the reference grouped matching reads back the original
placement, including the two directions of transport of the dependent
finite depth indices. -/
theorem physicalT3_chainPlacement_recovers_label_of_groupedLabels
    {n : ℕ} (length : Fin 4 → ℕ)
    (label : PhysicalT3ReferenceChainVertex length ≃ Fin (n+1))
    (black : Fin 4 → Bool) (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n)
    (a : GaussianOccurrenceFamily (Fin (n+1)) (n+n+4))
    (tag : Fin (n+1)) (hroot : label none = tag)
    (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (π : Equiv.Perm (Fin 4))
    (e : Equiv.Perm (Fin (n+n+4))) (σ τ : Equiv.Perm (Fin n))
    (hB : ∀ i, e (Fin.castAdd 4 (Fin.castAdd n i)) = Fin.castAdd 4 (Fin.castAdd n (σ i)))
    (hW : ∀ i, e (Fin.castAdd 4 (Fin.natAdd n i)) = Fin.castAdd 4 (Fin.natAdd n (τ i)))
    (hE : ∀ i, e (Fin.natAdd (n+n) i) = Fin.natAdd (n+n) (π i))
    (hpair : ∀ i, σ (jetKernelOneStepHistoryBlackEmbedding H.2.val i) =
      τ (jetKernelOneStepHistoryWhiteEmbedding H.2.val i))
    (howner : ∀ j, a.owner j =
      label (physicalT3ChainSlotOwner (physicalT3ChainGroupedSlots black edge (e j)))) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) H.1.val
    let recv (l : Fin 4) := a.owner (Fin.natAdd (n+n) (π.symm l))
    let nativeLength (l : Fin 4) := G.dist (recv l) tag
    ∃ hlen' : nativeLength = length,
      physicalT3_taggedQuartic_chainPlacement a tag hlen H.1.property H.2 π =
        (Equiv.cast (congrArg PhysicalT3ReferenceChainVertex hlen')).trans label := by
  intro G recv nativeLength
  obtain ⟨hdepth,hparent⟩ :=
    physicalT3_chainPlacement_geometry_of_groupedLabels length label black edge a H π e σ τ hB hW hE hpair howner
  have hl : nativeLength = length := funext fun l =>
    (congrArg (G.dist (recv l)) hroot).symm.trans (hdepth l).2
  refine ⟨hl,?_⟩
  subst length
  change physicalT3_taggedQuartic_chainPlacement a tag hlen H.1.property H.2 π = label
  have hp : ∀ v : {v : Fin (n+1) // v ≠ tag},
      renormalizedAnchorParent G (wickSpanningTrees_isTree H.1.property).connected tag v =
        label (physicalT3ReferenceChainParent (label.symm v.val)) := hroot ▸ hparent
  exact physicalT3_taggedQuartic_chainPlacement_eq_of_referenceParent a tag hlen H.1.property H.2 π
    label hroot (fun l => (hdepth l).1) hp

end TiltedIsing.Impl.RG.Packet3
