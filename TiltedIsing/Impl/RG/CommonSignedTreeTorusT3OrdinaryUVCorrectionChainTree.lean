-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeWickAnchors
import TiltedIsing.Impl.RG.FirstTreesWickRelabel
import Mathlib.Tactic

/-! # Reconstructing the native Wick tree from the chain parent relation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- Attach each nonroot vertex to its designated parent. The strict
depth inequality certifies that every unordered edge has two distinct
endpoints. -/
@[expose] noncomputable def physicalT3CorrectionParentEdge
    {V : Type*} [LinearOrder V] (root : V) (parent : V → V) (depth : V → ℕ)
    (hparent : ∀ v ≠ root, depth (parent v) < depth v)
    (v : {v : V // v ≠ root}) : ForestPair V :=
  forestPairOfNe v.val (parent v) (fun h =>
    (Nat.ne_of_gt (hparent v.val v.property)) (congrArg depth h))

/-- The native Wick tree of a proposed chain assignment, proceeding
one level at a time toward the primitive. The graph distances and the
native parent operation recover the specified depths and parents. -/
theorem physicalT3_correctionTree_of_parent
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (root : V) (parent : V → V) (depth : V → ℕ)
    (hroot : ∀ v, depth v = 0 ↔ v = root)
    (hstep : ∀ v ≠ root, depth (parent v) + 1 = depth v) :
    let hparent (v : V) (h : v ≠ root) : depth (parent v) < depth v :=
      hstep v h ▸ Nat.lt_succ_self _
    let S := Finset.univ.image (physicalT3CorrectionParentEdge root parent depth hparent)
    let G := forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S
    ∃ hS : S ∈ wickSpanningTrees,
      (∀ v, G.dist v root = depth v) ∧
      ∀ v : {v : V // v ≠ root},
        renormalizedAnchorParent G (wickSpanningTrees_isTree hS).connected root v = parent v := by
  intro hparent S G
  let E := physicalT3CorrectionParentEdge root parent depth hparent
  have hE (v : {v : V // v ≠ root}) : s((E v).val.1,(E v).val.2) = s(v.val,parent v) :=
    forestPairOfNe_endpoints _ _ _
  have hnext (v : V) (hv : v ≠ root) : G.Adj v (parent v) := by
    apply (G.mem_edgeSet).mp
    apply SimpleGraph.mem_edgeFinset.mp
    change s(v,parent v) ∈ (forestEdgeSetGraph _ _ S).edgeFinset
    rw [forestEdgeSetGraph_edgeFinset]
    exact Finset.mem_image.mpr ⟨E ⟨v,hv⟩,
      Finset.mem_image.mpr ⟨⟨v,hv⟩,Finset.mem_univ _,rfl⟩, hE ⟨v,hv⟩⟩
  have hwalk (v : V) : ∃ p : G.Walk v root, p.length = depth v := by
    induction hd : depth v using Nat.strong_induction_on generalizing v with
    | h d ih =>
      by_cases hv : v = root
      · subst v
        exact ⟨.nil, (hd.symm.trans ((hroot root).2 rfl)).symm⟩
      · obtain ⟨p,hp⟩ := ih _ (by rw [← hd]; exact hparent v hv) _ rfl
        exact ⟨.cons (hnext v hv) p, by
          rw [SimpleGraph.Walk.length_cons, hp, hstep v hv, hd]⟩
  have hsource {v w : V} (h : G.Adj v w) :
      (v ≠ root ∧ parent v = w) ∨ (w ≠ root ∧ parent w = v) := by
    have hmem := SimpleGraph.mem_edgeFinset.mpr ((G.mem_edgeSet).mpr h)
    change s(v,w) ∈ (forestEdgeSetGraph _ _ S).edgeFinset at hmem
    rw [forestEdgeSetGraph_edgeFinset] at hmem
    obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hmem
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp he
    rw [hE u] at heq
    rcases Sym2.eq_iff.mp heq with hu | hu
    · exact Or.inl ⟨hu.1 ▸ u.property, hu.1 ▸ hu.2⟩
    · exact Or.inr ⟨hu.1 ▸ u.property, hu.1 ▸ hu.2⟩
  have hc : G.Connected := by
    apply SimpleGraph.Connected.mk
    intro u v
    exact (hwalk u).choose.reachable.trans (hwalk v).choose.reachable.symm
  have hn : Function.Injective E := by
    intro v w h
    have h' := congrArg (fun e : ForestPair V => s(e.val.1,e.val.2)) h
    rw [hE v, hE w] at h'
    rcases Sym2.eq_iff.mp h' with he | he
    · exact Subtype.ext he.1
    · have hv := hparent v.val v.property
      have hw := hparent w.val w.property
      have hv' : depth w.val < depth (parent w) := by
        calc
          _ = depth (parent v) := congrArg depth he.2.symm
          _ < depth v.val := hv
          _ = _ := congrArg depth he.1
      exact (lt_asymm hw hv').elim
  have hS : S ∈ wickSpanningTrees := by
    apply (firstTree_mem_wickSpanningTrees_iff _).mpr
    refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc, ?_⟩
    change Nat.card G.edgeSet + 1 = Nat.card V
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    change (forestEdgeSetGraph _ _ S).edgeFinset.card + 1 = _
    rw [forestEdgeSetGraph_edgeFinset, Finset.card_image_of_injective _ forestPair_endpoints_injective]
    change (Finset.univ.image E).card + 1 = _
    rw [Finset.card_image_of_injective _ hn, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Nat.card_eq_fintype_card]
    have hcard : 0 < Fintype.card V := Fintype.card_pos
    omega
  have hdist (v : V) : G.dist v root = depth v := by
    have hupper : G.dist v root ≤ depth v := (G.dist_le (hwalk v).choose).trans_eq (hwalk v).choose_spec
    have hbound {u w : V} (p : G.Walk u w) : depth u ≤ depth w + p.length := by
      induction p with
      | nil => simp
      | @cons u a w ha p ih =>
        obtain ⟨hn, he⟩ | ⟨hn, he⟩ := hsource ha
        · have hd := hstep u hn
          rw [he] at hd
          simp only [SimpleGraph.Walk.length_cons]
          omega
        · have hd := hstep a hn
          rw [he] at hd
          simp only [SimpleGraph.Walk.length_cons]
          omega
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist v root
    have h := hbound p
    rw [(hroot root).2 rfl, zero_add, hp] at h
    exact le_antisymm hupper h
  refine ⟨hS, hdist, fun v => ?_⟩
  let t := (wickSpanningTrees_isTree hS).connected
  let p := renormalizedAnchorParent G t root v
  have hdec : G.dist p root < G.dist v.val root := renormalizedAnchorParent_decreases G t root v
  have hadj : G.Adj v.val p := renormalizedAnchorParent_adj G t root v
  rcases hsource hadj with ⟨_,he⟩ | ⟨hn,he⟩
  · exact he.symm
  · rw [hdist, hdist] at hdec
    have hd := hstep p hn
    rw [he] at hd
    omega

/-- Positions of all reference children. The primitive has label
`none`; every other label records its leg and its depth minus one. -/
abbrev PhysicalT3ReferenceChainVertex (length : Fin 4 → ℕ) :=
  Option (Σ l : Fin 4, Fin (length l))

/-- Reference depth on the four chains. -/
@[expose] def physicalT3ReferenceChainDepth {length : Fin 4 → ℕ} :
    PhysicalT3ReferenceChainVertex length → ℕ
  | none => 0
  | some v => v.2.val + 1

/-- A first link attaches to the primitive. Every other link attaches
to the preceding compensator of the same leg. -/
@[expose] def physicalT3ReferenceChainParent {length : Fin 4 → ℕ} :
    PhysicalT3ReferenceChainVertex length → PhysicalT3ReferenceChainVertex length
  | none => none
  | some ⟨l,j⟩ => if j.val = 0 then none else some ⟨l,⟨j.val-1, by have := j.isLt; omega⟩⟩

/-- The original owner of a receiving label. A length-zero leg
receives directly at the primitive. -/
@[expose] def physicalT3ReferenceChainReceiving (length : Fin 4 → ℕ) (l : Fin 4) :
    PhysicalT3ReferenceChainVertex length :=
  if h : 0 < length l then some ⟨l,⟨length l - 1, by omega⟩⟩ else none

/-- Give the reference children their actual labels. The resulting
native spanning tree has the assigned receiving depths and original
parent edges, after any relabelling of its children. -/
theorem physicalT3_referenceChainTree
    {n : ℕ} (length : Fin 4 → ℕ) (label : PhysicalT3ReferenceChainVertex length ≃ Fin (n+1)) :
    let parent := label ∘ physicalT3ReferenceChainParent ∘ label.symm
    let root := label none
    ∃ (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees),
      let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1)
        (fun e => e.1.2) S
      (∀ l, G.dist (label (physicalT3ReferenceChainReceiving length l)) root = length l) ∧
      ∀ v : {v : Fin (n+1) // v ≠ root},
        renormalizedAnchorParent G (wickSpanningTrees_isTree hS).connected root v = parent v := by
  intro parent root
  let depth := physicalT3ReferenceChainDepth ∘ label.symm
  have hroot (v : Fin (n+1)) : depth v = 0 ↔ v = root := by
    change physicalT3ReferenceChainDepth (label.symm v) = 0 ↔ v = label none
    rw [← label.symm_apply_eq]
    cases label.symm v <;> simp [physicalT3ReferenceChainDepth]
  have hstep (v : Fin (n+1)) (hv : v ≠ root) : depth (parent v) + 1 = depth v := by
    simp only [depth, parent, Function.comp_apply, Equiv.symm_apply_apply]
    cases h : label.symm v with
    | none => exact (hv (label.symm_apply_eq.mp h)).elim
    | some v =>
      obtain ⟨l,j⟩ := v
      simp only [physicalT3ReferenceChainParent, physicalT3ReferenceChainDepth]
      split_ifs with h
      · simp [h]
      · change j.val - 1 + 1 + 1 = j.val + 1
        omega
  let S := Finset.univ.image (physicalT3CorrectionParentEdge root parent depth
    (fun v h => hstep v h ▸ Nat.lt_succ_self _))
  obtain ⟨hS, hdepth, hparent⟩ := physicalT3_correctionTree_of_parent root parent depth hroot hstep
  refine ⟨S, hS, fun l => ?_, hparent⟩
  rw [hdepth]
  simp only [depth, Function.comp_apply, Equiv.symm_apply_apply, physicalT3ReferenceChainReceiving]
  split_ifs with h
  · simp only [physicalT3ReferenceChainDepth]
    omega
  · simp only [physicalT3ReferenceChainDepth]
    omega

end TiltedIsing.Impl.RG.Packet3
