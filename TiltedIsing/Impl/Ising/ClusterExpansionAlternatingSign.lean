-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ClusterExpansionInterface

import TiltedIsing.Impl.Ising.RestrictedGasFiniteCarrierTransport
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-!
# Alternating sign of hard-core Ursell coefficients

Pair off connected edge sets by toggling the least allowed edge whose endpoints are
connected by smaller edges. Every unpaired edge set is a spanning tree.
-/

noncomputable section

namespace TiltedIsing.Impl.ClusterExpansion

open RGExternalDraft
open Ising (finiteGraphToSimpleGraph finiteGraphToSimpleGraph_adj
  graphConnected_iff_finiteGraphToSimpleGraphConnected)
open scoped BigOperators

private def edgeEmbedding (n : ℕ) : FiniteGraphEdge n ↪ Sym2 (Fin (n + 1)) where
  toFun e := s(e.1.1, e.1.2)
  inj' := by
    intro e f h
    change s(e.1.1, e.1.2) = s(f.1.1, f.1.2) at h
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Subtype.ext (Prod.ext h₁ h₂)
    · have hrev := e.2
      rw [h₁, h₂] at hrev
      exact (hrev.not_gt f.2).elim

private theorem edgeSet_finiteGraph {n : ℕ} (F : FiniteGraph n) :
    (finiteGraphToSimpleGraph F).edgeSet = edgeEmbedding n '' (F : Set (FiniteGraphEdge n)) := by
  ext e
  refine Sym2.ind (fun i j => ?_) e
  rw [SimpleGraph.mem_edgeSet, finiteGraphToSimpleGraph_adj]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [graphAdjacent, dite_eq_left hij]
    constructor
    · exact fun h => ⟨⟨(i, j), hij⟩, h, rfl⟩
    · rintro ⟨f, hf, heq⟩
      exact (edgeEmbedding n).injective (show edgeEmbedding n f =
        edgeEmbedding n ⟨(i, j), hij⟩ from heq) ▸ hf
  · simp only [graphAdjacent, lt_irrefl, dite_false, false_iff]
    rintro ⟨f, _, heq⟩
    change s(f.1.1, f.1.2) = s(i, i) at heq
    rcases Sym2.eq_iff.mp heq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      exact f.2.ne (h₁.trans h₂.symm)
  · simp only [graphAdjacent, dite_eq_right hji.not_gt, dite_eq_left hji]
    constructor
    · exact fun h => ⟨⟨(j, i), hji⟩, h, Sym2.eq_swap⟩
    · rintro ⟨f, hf, heq⟩
      exact (edgeEmbedding n).injective (show edgeEmbedding n f =
        edgeEmbedding n ⟨(j, i), hji⟩ from heq.trans Sym2.eq_swap) ▸ hf

private theorem finiteGraph_mono {n : ℕ} {F H : FiniteGraph n} (h : F ⊆ H) :
    finiteGraphToSimpleGraph F ≤ finiteGraphToSimpleGraph H := by
  rw [← SimpleGraph.edgeSet_subset_edgeSet, edgeSet_finiteGraph, edgeSet_finiteGraph]
  exact Set.image_mono h

private theorem finiteGraph_insert {n : ℕ} (F : FiniteGraph n) (e : FiniteGraphEdge n) :
    finiteGraphToSimpleGraph (insert e F) =
      finiteGraphToSimpleGraph F ⊔ SimpleGraph.edge e.1.1 e.1.2 := by
  have h : finiteGraphToSimpleGraph F =
      SimpleGraph.fromEdgeSet (edgeEmbedding n '' (F : Set (FiniteGraphEdge n))) := by
    rw [← edgeSet_finiteGraph, SimpleGraph.fromEdgeSet_edgeSet]
  rw [← SimpleGraph.fromEdgeSet_edgeSet (finiteGraphToSimpleGraph (insert e F)),
    edgeSet_finiteGraph, Finset.coe_insert, Set.image_insert_eq, h,
    SimpleGraph.edge, ← SimpleGraph.fromEdgeSet_union]
  congr 1
  exact Set.union_comm _ _

private theorem finiteGraph_empty (n : ℕ) :
    finiteGraphToSimpleGraph (∅ : FiniteGraph n) = ⊥ := by
  rw [← SimpleGraph.fromEdgeSet_edgeSet (finiteGraphToSimpleGraph (∅ : FiniteGraph n)),
    edgeSet_finiteGraph, Finset.coe_empty, Set.image_empty, SimpleGraph.fromEdgeSet_empty]

private theorem card_eq_of_tree {n : ℕ} (F : FiniteGraph n)
    (h : (finiteGraphToSimpleGraph F).IsTree) : F.card = n := by
  classical
  let edgeSetFintype : Fintype (finiteGraphToSimpleGraph F).edgeSet := Fintype.ofFinite _
  have hEdges : (finiteGraphToSimpleGraph F).edgeFinset = F.map (edgeEmbedding n) := by
    apply Finset.coe_injective
    rw [SimpleGraph.coe_edgeFinset, Finset.coe_map, edgeSet_finiteGraph]
  have hc := h.card_edgeFinset
  rw [hEdges, Finset.card_map, Fintype.card_fin] at hc
  exact Nat.add_right_cancel hc

/-- Inserting an edge whose endpoints are already reachable preserves every reachability
relation. -/
private theorem reachable_insert_iff {n : ℕ} {F : FiniteGraph n} {e : FiniteGraphEdge n}
    (he : (finiteGraphToSimpleGraph F).Reachable e.1.1 e.1.2)
    (i j : Fin (n + 1)) :
    (finiteGraphToSimpleGraph (insert e F)).Reachable i j ↔
      (finiteGraphToSimpleGraph F).Reachable i j := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact SimpleGraph.Reachable.rfl
    | @tail a b _ hab ih =>
      apply ih.trans
      rw [finiteGraph_insert, SimpleGraph.sup_adj] at hab
      rcases hab with hab | hab
      · exact hab.reachable
      · rcases ((SimpleGraph.edge_adj _ _ _ _).mp hab).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he
        · exact he.symm
  · exact fun h => h.mono (finiteGraph_mono (Finset.subset_insert e F))

private def edgeRank (n : ℕ) :
    FiniteGraphEdge n ≃ Fin (Fintype.card (FiniteGraphEdge n)) :=
  Fintype.equivFin (FiniteGraphEdge n)

private def lowerEdges {n : ℕ} (F : FiniteGraph n) (e : FiniteGraphEdge n) : FiniteGraph n :=
  F.filter fun f => edgeRank n f < edgeRank n e

private theorem mem_lowerEdges {n : ℕ} {F : FiniteGraph n} {e f : FiniteGraphEdge n} :
    f ∈ lowerEdges F e ↔ f ∈ F ∧ edgeRank n f < edgeRank n e :=
  Finset.mem_filter

private def leastEdge {n : ℕ} (F : FiniteGraph n) (h : F.Nonempty) : FiniteGraphEdge n :=
  (Finset.exists_min_image F (edgeRank n) h).choose

private theorem leastEdge_spec {n : ℕ} (F : FiniteGraph n) (h : F.Nonempty) :
    leastEdge F h ∈ F ∧ ∀ f ∈ F, edgeRank n (leastEdge F h) ≤ edgeRank n f :=
  (Finset.exists_min_image F (edgeRank n) h).choose_spec

private def candidates {n : ℕ} (A F : FiniteGraph n) : FiniteGraph n := by
  classical
  exact A.filter fun e => (finiteGraphToSimpleGraph (lowerEdges F e)).Reachable e.1.1 e.1.2

private theorem mem_candidates {n : ℕ} {A F : FiniteGraph n} {e : FiniteGraphEdge n} :
    e ∈ candidates A F ↔
      e ∈ A ∧ (finiteGraphToSimpleGraph (lowerEdges F e)).Reachable e.1.1 e.1.2 := by
  classical
  exact Finset.mem_filter

private theorem candidates_mono {n : ℕ} (A : FiniteGraph n) {F H : FiniteGraph n}
    (h : F ⊆ H) : candidates A F ⊆ candidates A H := by
  intro e he
  obtain ⟨heA, hpath⟩ := mem_candidates.mp he
  have hLower : lowerEdges F e ⊆ lowerEdges H e := by
    intro f hf
    obtain ⟨hfF, hlt⟩ := mem_lowerEdges.mp hf
    exact mem_lowerEdges.mpr ⟨h hfF, hlt⟩
  exact mem_candidates.mpr ⟨heA, hpath.mono (finiteGraph_mono hLower)⟩

private def toggleEdge {n : ℕ} (F : FiniteGraph n) (e : FiniteGraphEdge n) : FiniteGraph n :=
  if e ∈ F then F.erase e else insert e F

private theorem toggleEdge_subset {n : ℕ} {A F : FiniteGraph n} {e : FiniteGraphEdge n}
    (hF : F ⊆ A) (he : e ∈ A) : toggleEdge F e ⊆ A := by
  by_cases h : e ∈ F
  · rw [toggleEdge, ite_eq_left h]
    exact (Finset.erase_subset _ _).trans hF
  · rw [toggleEdge, ite_eq_right h]
    exact Finset.insert_subset he hF

private theorem toggleEdge_involutive {n : ℕ} (F : FiniteGraph n) (e : FiniteGraphEdge n) :
    toggleEdge (toggleEdge F e) e = F := by
  by_cases he : e ∈ F <;> simp [toggleEdge, he]

private theorem toggleEdge_ne {n : ℕ} (F : FiniteGraph n) (e : FiniteGraphEdge n) :
    toggleEdge F e ≠ F := by
  intro h
  have heq := congrArg (fun H : FiniteGraph n => e ∈ H) h
  by_cases he : e ∈ F <;> simp [toggleEdge, he] at heq

private theorem lowerEdges_toggleEdge {n : ℕ} (F : FiniteGraph n) {e d : FiniteGraphEdge n}
    (h : edgeRank n d ≤ edgeRank n e) : lowerEdges (toggleEdge F e) d = lowerEdges F d := by
  ext f
  simp only [mem_lowerEdges]
  by_cases hf : edgeRank n f < edgeRank n d
  · have hne : f ≠ e := fun heq => (hf.trans_le h).ne (congrArg (edgeRank n) heq)
    by_cases he : e ∈ F <;> simp [toggleEdge, he, hf, hne]
  · simp [hf]

/-- Toggling the least candidate preserves its own smaller-edge graph and those of all
earlier edges, so the same edge is selected again. -/
private theorem leastCandidate_toggleEdge {n : ℕ} (A F : FiniteGraph n)
    (h : (candidates A F).Nonempty) :
    let e := leastEdge (candidates A F) h
    ∃ h' : (candidates A (toggleEdge F e)).Nonempty,
      leastEdge (candidates A (toggleEdge F e)) h' = e := by
  let e := leastEdge (candidates A F) h
  obtain ⟨he, hmin⟩ := leastEdge_spec (candidates A F) h
  have he' : e ∈ candidates A (toggleEdge F e) := by
    apply mem_candidates.mpr
    rw [lowerEdges_toggleEdge F le_rfl]
    exact mem_candidates.mp he
  have h' : (candidates A (toggleEdge F e)).Nonempty := ⟨e, he'⟩
  let d := leastEdge (candidates A (toggleEdge F e)) h'
  obtain ⟨hd, hmin'⟩ := leastEdge_spec (candidates A (toggleEdge F e)) h'
  have hde : edgeRank n d ≤ edgeRank n e := hmin' e he'
  have hd' : d ∈ candidates A F := by
    rw [mem_candidates, lowerEdges_toggleEdge F hde] at hd
    exact mem_candidates.mpr hd
  exact ⟨h', (edgeRank n).injective (le_antisymm hde (hmin d hd'))⟩

private theorem connected_toggleEdge {n : ℕ} {A F : FiniteGraph n} {e : FiniteGraphEdge n}
    (he : e ∈ candidates A F) (hF : (finiteGraphToSimpleGraph F).Connected) :
    (finiteGraphToSimpleGraph (toggleEdge F e)).Connected := by
  by_cases h : e ∈ F
  · rw [toggleEdge, ite_eq_left h]
    have hsub : lowerEdges F e ⊆ F.erase e := by
      intro f hf
      obtain ⟨hfF, hlt⟩ := mem_lowerEdges.mp hf
      exact Finset.mem_erase.mpr ⟨fun heq => hlt.ne (congrArg (edgeRank n) heq), hfF⟩
    have hpath : (finiteGraphToSimpleGraph (F.erase e)).Reachable e.1.1 e.1.2 :=
      (mem_candidates.mp he).2.mono (finiteGraph_mono hsub)
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨0⟩⟩
    intro i j
    apply (reachable_insert_iff hpath i j).mp
    rw [Finset.insert_erase h]
    exact hF i j
  · rw [toggleEdge, ite_eq_right h]
    exact hF.mono (finiteGraph_mono (Finset.subset_insert e F))

private theorem sign_toggleEdge {n : ℕ} (F : FiniteGraph n) (e : FiniteGraphEdge n) :
    (-1 : ℂ) ^ F.card + (-1 : ℂ) ^ (toggleEdge F e).card = 0 := by
  by_cases he : e ∈ F
  · rw [toggleEdge, ite_eq_left he, ← Finset.card_erase_add_one he, pow_succ]
    simp
  · rw [toggleEdge, ite_eq_right he, Finset.card_insert_of_notMem he, pow_succ]
    simp

/-- With no qualifying edge, each edge joins two different components of its smaller-edge
graph. Adding the edges in order therefore preserves acyclicity. -/
private theorem acyclic_of_no_candidates {n : ℕ} (A F : FiniteGraph n) :
    F ⊆ A → ¬ (candidates A F).Nonempty → (finiteGraphToSimpleGraph F).IsAcyclic := by
  induction F using Finset.strongInduction with
  | H F ih =>
    intro hFA hnone
    obtain rfl | hF := F.eq_empty_or_nonempty
    · rw [finiteGraph_empty]
      exact SimpleGraph.isAcyclic_bot
    obtain ⟨e, he, hmax⟩ := Finset.exists_max_image F (edgeRank n) hF
    have hsub := Finset.erase_subset e F
    have hac := ih _ (Finset.erase_ssubset he) (hsub.trans hFA)
      (fun ⟨d, hd⟩ => hnone ⟨d, candidates_mono A hsub hd⟩)
    have hlower : lowerEdges F e = F.erase e := by
      ext f
      rw [mem_lowerEdges, Finset.mem_erase]
      exact ⟨fun ⟨hf, hlt⟩ => ⟨fun heq => hlt.ne (congrArg (edgeRank n) heq), hf⟩,
        fun ⟨hne, hf⟩ => ⟨hf, lt_of_le_of_ne (hmax f hf)
          (fun heq => hne ((edgeRank n).injective heq))⟩⟩
    have hnreach : ¬ (finiteGraphToSimpleGraph (F.erase e)).Reachable e.1.1 e.1.2 := by
      intro hpath
      rw [← hlower] at hpath
      exact hnone ⟨e, mem_candidates.mpr ⟨hFA he, hpath⟩⟩
    have hinsert := hac.sup_edge_of_not_reachable hnreach
    rwa [← finiteGraph_insert, Finset.insert_erase he] at hinsert

private def connectedSubsets {n : ℕ} (A : FiniteGraph n) : Finset (FiniteGraph n) := by
  classical
  exact A.powerset.filter fun F => (finiteGraphToSimpleGraph F).Connected

private theorem mem_connectedSubsets {n : ℕ} {A F : FiniteGraph n} :
    F ∈ connectedSubsets A ↔ F ⊆ A ∧ (finiteGraphToSimpleGraph F).Connected := by
  classical
  simp [connectedSubsets]

private theorem connectedSum_eq_signed_count {n : ℕ} (A : FiniteGraph n) :
    ∃ k : ℕ, (∑ F ∈ connectedSubsets A, (-1 : ℂ) ^ F.card) = (-1 : ℂ) ^ n * k := by
  classical
  let S := connectedSubsets A
  let p := fun F => (candidates A F).Nonempty
  have hcancel : (∑ F ∈ S.filter p, (-1 : ℂ) ^ F.card) = 0 := by
    let flip : ∀ F ∈ S.filter p, FiniteGraph n := fun F h =>
      toggleEdge F (leastEdge (candidates A F) (Finset.mem_filter.mp h).2)
    have hmem (F : FiniteGraph n) (h : F ∈ S.filter p) : flip F h ∈ S.filter p := by
      obtain ⟨hFS, hp⟩ := Finset.mem_filter.mp h
      obtain ⟨hFA, hconn⟩ := mem_connectedSubsets.mp hFS
      have he := (leastEdge_spec (candidates A F) hp).1
      refine Finset.mem_filter.mpr ⟨mem_connectedSubsets.mpr ⟨?_, ?_⟩, ?_⟩
      · exact toggleEdge_subset hFA (mem_candidates.mp he).1
      · exact connected_toggleEdge he hconn
      · exact (leastCandidate_toggleEdge A F hp).choose
    refine Finset.sum_involution flip (fun F h => sign_toggleEdge F _) (fun F h _ =>
      toggleEdge_ne F _) hmem ?_
    intro F h
    obtain ⟨_, he⟩ := leastCandidate_toggleEdge A F (Finset.mem_filter.mp h).2
    dsimp only [flip]
    rw [he, toggleEdge_involutive]
  refine ⟨(S.filter (fun F => ¬ p F)).card, ?_⟩
  change (∑ F ∈ S, (-1 : ℂ) ^ F.card) = _
  rw [← Finset.sum_filter_add_sum_filter_not S p, hcancel, zero_add]
  calc
    (∑ F ∈ S.filter (fun F => ¬ p F), (-1 : ℂ) ^ F.card) =
      ∑ _F ∈ S.filter (fun F => ¬ p F), (-1 : ℂ) ^ n := by
        apply Finset.sum_congr rfl
        intro F h
        obtain ⟨hFS, hnone⟩ := Finset.mem_filter.mp h
        obtain ⟨hFA, hconn⟩ := mem_connectedSubsets.mp hFS
        rw [card_eq_of_tree F ⟨hconn, acyclic_of_no_candidates A F hFA hnone⟩]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private def allowedEdges {P : Type*} {n : ℕ} (I : P → P → Prop)
    (x : Fin (n + 1) → P) : FiniteGraph n := by
  classical
  exact Finset.univ.filter fun e => I (x e.1.1) (x e.1.2)

private theorem graphWeight_eq_sign_of_subset {P : Type*} {n : ℕ} (I : P → P → Prop)
    (x : Fin (n + 1) → P) (F : FiniteGraph n) (hF : F ⊆ allowedEdges I x) :
    graphWeight I x F = (-1 : ℂ) ^ F.card := by
  classical
  unfold graphWeight
  rw [← Finset.prod_product', ← Finset.prod_const]
  let pairEmbedding : FiniteGraphEdge n ↪ Fin (n + 1) × Fin (n + 1) :=
    ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : F.map pairEmbedding ⊆ Finset.univ ×ˢ Finset.univ := by
    simp
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_map]
    apply Finset.prod_congr rfl
    intro e he
    have hI : I (x e.1.1) (x e.1.2) := (Finset.mem_filter.mp (hF he)).2
    simp [pairEmbedding, e.2, he, hI]
  · rintro ⟨i, j⟩ _ hnot
    by_cases hij : i < j
    · have hFij : (⟨(i, j), hij⟩ : FiniteGraphEdge n) ∉ F :=
        fun h => hnot (Finset.mem_map.mpr ⟨⟨(i, j), hij⟩, h, rfl⟩)
      simp [hij, hFij]
    · simp [hij]

private theorem graphWeight_eq_zero_of_not_subset {P : Type*} {n : ℕ} (I : P → P → Prop)
    (x : Fin (n + 1) → P) (F : FiniteGraph n) (hF : ¬ F ⊆ allowedEdges I x) :
    graphWeight I x F = 0 := by
  classical
  obtain ⟨e, he, hbad⟩ := Finset.not_subset.mp hF
  have hI : ¬ I (x e.1.1) (x e.1.2) := by simpa [allowedEdges] using hbad
  unfold graphWeight
  apply Finset.prod_eq_zero (Finset.mem_univ e.1.1)
  apply Finset.prod_eq_zero (Finset.mem_univ e.1.2)
  simp [e.2, he, hI]

private theorem ursellCoefficient_eq_connectedSum {P : Type*} {n : ℕ} (I : P → P → Prop)
    (x : Fin (n + 1) → P) :
    ursellCoefficient I x = ∑ F ∈ connectedSubsets (allowedEdges I x), (-1 : ℂ) ^ F.card := by
  classical
  have hS : connectedSubsets (allowedEdges I x) =
      Finset.univ.filter (fun F => graphConnected F ∧ F ⊆ allowedEdges I x) := by
    ext F
    simp only [mem_connectedSubsets, Finset.mem_filter, Finset.mem_univ, true_and,
      graphConnected_iff_finiteGraphToSimpleGraphConnected, and_comm]
  rw [ursellCoefficient, hS, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro F _
  by_cases hconn : graphConnected F
  · by_cases hF : F ⊆ allowedEdges I x
    · simp [hconn, hF, graphWeight_eq_sign_of_subset I x F hF]
    · simp [hconn, hF, graphWeight_eq_zero_of_not_subset I x F hF]
  · simp [hconn]

public section

/-- The hard-core Ursell coefficient for one root and `n` free slots has sign `(-1)^n`.
Here `UrsellAlternatingSign` quantifies over reflexive symmetric incompatibility relations
and all tuples on `Fin (n + 1)`, with the coefficient normalized as in (Friedli–Velenik, Chapter 5). -/
theorem ursellAlternatingSign : UrsellAlternatingSign := by
  intro P I _ n x
  obtain ⟨k, hk⟩ := connectedSum_eq_signed_count (allowedEdges I x)
  rw [ursellCoefficient_eq_connectedSum I x, hk]
  simp [norm_pow]

end

end TiltedIsing.Impl.ClusterExpansion
