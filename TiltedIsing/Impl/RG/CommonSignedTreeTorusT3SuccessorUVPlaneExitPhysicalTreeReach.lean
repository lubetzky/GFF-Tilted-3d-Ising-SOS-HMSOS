-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTreeLength
public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
import Mathlib.Tactic

/-! # Selected-line propagation along a Wick spanning tree

Let `T` be a spanning tree on the vertices of a Gaussian occurrence family and `H` a contraction
history compatible with it. The length `vacuumPlanarContractionLength L H` is the sum of the
lengths `L i j` of the selected lines. This file proves the combinatorial core of the geometric
length estimate for the nested plane addresses:

* the selected index pairs of a history, in the original indexing, and the length as their sum;
* compatibility of a history with an edge list is a pointwise statement on these pairs;
* a walk induction: a potential that is constant on the slots of every `compensator` vertex and
  bounded by `M` on every other vertex is bounded by `M` plus the total selected line length on
  every slot, provided the tree is connected and some vertex is not a compensator.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- The selected black/white index pairs of a contraction history, in the original indexing. -/
@[expose] def contractionHistoryPairs : {r q : ℕ} → ContractionHistory q r → List (Fin q × Fin q)
  | 0, _, _ => []
  | _+1, 0, h => nomatch h
  | _+1, _+1, (i, j, h) =>
      (i, j) :: (contractionHistoryPairs h).map (fun p => (i.succAbove p.1, j.succAbove p.2))

/-- The length of a contraction history is the sum of the lengths of its selected lines. -/
theorem vacuumPlanarContractionLength_eq_sum_pairs {r q : ℕ} (d : Matrix (Fin q) (Fin q) ℝ)
    (h : ContractionHistory q r) :
    vacuumPlanarContractionLength d h =
      ((contractionHistoryPairs h).map (fun p => d p.1 p.2)).sum := by
  induction r generalizing q with
  | zero => simp [vacuumPlanarContractionLength, contractionHistoryPairs]
  | succ r ih =>
    cases q with
    | zero => exact Empty.elim h
    | succ q =>
      rcases h with ⟨i, j, h⟩
      simp [vacuumPlanarContractionLength, contractionHistoryPairs, ih, Function.comp_def,
        Matrix.submatrix_apply]

/-- Compatibility of a history with an edge list: each selected line joins the endpoints of the
corresponding edge. -/
theorem contractionHistoryCompatible_forall₂ {V : Type*} [Fintype V] [LinearOrder V]
    (es : List (ForestPair V)) :
    ∀ {q : ℕ} (b w : Fin q → V) (h : ContractionHistory q es.length),
      ContractionHistoryCompatible es b w h →
      List.Forall₂ (fun (e : ForestPair V) (p : Fin q × Fin q) =>
        s(b p.1, w p.2) = s(e.1.1, e.1.2)) es (contractionHistoryPairs h) := by
  induction es with
  | nil => intro q b w h _; exact List.Forall₂.nil
  | cons e es ih =>
    intro q b w h hc
    cases q with
    | zero => exact (nomatch h)
    | succ q =>
      rcases h with ⟨i, j, h⟩
      obtain ⟨h1, h2⟩ := hc
      have := ih (b ∘ i.succAbove) (w ∘ j.succAbove) h h2
      refine List.Forall₂.cons h1 ?_
      rw [List.forall₂_map_right_iff]
      exact this

/-- Adjacency in the graph built by adjoining the edges of a list. -/
theorem forestHistoryGraph_adj_iff {V E : Type*} (a b : E → V) (G : SimpleGraph V) (es : List E)
    (x y : V) :
    (forestHistoryGraph a b G es).Adj x y ↔
      G.Adj x y ∨ ((∃ e ∈ es, s(x, y) = s(a e, b e)) ∧ x ≠ y) := by
  induction es generalizing G with
  | nil => simp [forestHistoryGraph]
  | cons e es ih =>
    simp only [forestHistoryGraph, forestJoinEdge, ih, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
      List.mem_cons]
    constructor
    · rintro ((h | ⟨h, hne⟩) | ⟨⟨e', he', hs⟩, hne⟩)
      · exact Or.inl h
      · refine Or.inr ⟨⟨e, Or.inl rfl, ?_⟩, hne⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      · exact Or.inr ⟨⟨e', Or.inr he', hs⟩, hne⟩
    · rintro (h | ⟨⟨e', he' | he', hs⟩, hne⟩)
      · exact Or.inl (Or.inl h)
      · subst he'
        refine Or.inl (Or.inr ⟨?_, hne⟩)
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨⟨e', he', hs⟩, hne⟩

/-- Walk induction. Let `S v` be the set of slot positions at the vertex `v` and `f` a potential on
positions. If the potential is at most `M` at every vertex that is not a compensator, and each
edge from a compensator vertex to a neighbour carries, for every slot of the compensator, a slot
of the neighbour whose potential is within the edge cost, then along any walk to a vertex that is not a
compensator the potential at the start is at most `M` plus the walk cost. -/
theorem slot_potential_le_of_walk {V X : Type*} (G : SimpleGraph V) (comp : V → Prop)
    (ℓ : Sym2 V → ℝ) (hℓ : ∀ σ, 0 ≤ ℓ σ) (S : V → Set X) (f : X → ℝ) (M : ℝ)
    (hM : ∀ v, ¬ comp v → ∀ x ∈ S v, f x ≤ M)
    (hadj : ∀ v v', G.Adj v v' → comp v → ∀ x ∈ S v, ∃ y ∈ S v', f x ≤ f y + ℓ s(v, v'))
    {v u : V} (w : G.Walk v u) (hu : ¬ comp u) :
    ∀ x ∈ S v, f x ≤ M + (w.edges.map ℓ).sum := by
  induction w with
  | nil => intro x hx; simpa using hM _ hu x hx
  | @cons v v₂ u hadj' w ih =>
    intro x hx
    have hs : 0 ≤ (w.edges.map ℓ).sum :=
      List.sum_nonneg (fun r hr => by
        obtain ⟨σ, -, rfl⟩ := List.mem_map.mp hr
        exact hℓ σ)
    rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
    by_cases hc : comp v
    · obtain ⟨y, hy, hxy⟩ := hadj v v₂ hadj' hc x hx
      have := ih hu y hy
      have := hℓ s(v, v₂)
      linarith
    · have := hM v hc x hx
      have := hℓ s(v, v₂)
      linarith

/-- Total of a nonnegative weight over the lines of a list, grouped by a key. -/
private theorem sum_group_by_key {α β : Type*} [DecidableEq β] (key : α → β) (f : α → ℝ) (S : Finset β) :
    ∀ ps : List α, (∀ p ∈ ps, key p ∈ S) →
      ∑ σ ∈ S, (ps.map (fun p => if key p = σ then f p else 0)).sum = (ps.map f).sum
  | [], _ => by simp
  | p :: ps, h => by
    have hp : key p ∈ S := h p List.mem_cons_self
    have ih := sum_group_by_key key f S ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    congr 1
    rw [Finset.sum_ite_eq S (key p) (fun _ => f p)]
    simp [hp]

private theorem le_group_sum {α β : Type*} [DecidableEq β] (key : α → β) (f : α → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∀ ps : List α, ∀ p ∈ ps, f p ≤ (ps.map (fun q => if key q = key p then f q else 0)).sum
  | [], p, hp => absurd hp (by simp)
  | q :: ps, p, hp => by
    simp only [List.map_cons, List.sum_cons]
    have hnn : 0 ≤ (ps.map (fun r => if key r = key p then f r else 0)).sum :=
      List.sum_nonneg (fun r hr => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.mp hr
        split_ifs
        · exact hf t
        · exact le_rfl)
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp only [ite_true]; linarith
    · have := le_group_sum key f hf ps p hp'
      have : 0 ≤ (if key q = key p then f q else 0) := by
        split_ifs
        · exact hf q
        · exact le_rfl
      linarith

private theorem forall₂_exists_right {α β : Type*} {R : α → β → Prop}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) :
    ∀ a ∈ l₁, ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => intro a ha; exact absurd ha (by simp)
  | cons hab _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hR⟩ := ih a ha'
      exact ⟨b, List.mem_cons_of_mem _ hb, hR⟩

/-- Slot propagation along a Wick spanning tree. A potential `f` on positions, `d`-Lipschitz, that
is constant on the slots of every compensator vertex and at most `M` on every slot of the other
vertices is at most `M` plus the total selected line length on every slot, provided some vertex is
not a compensator. The length of a selected line is the `d`-distance of the positions of its two
slots. -/
theorem slot_potential_le_of_wickHistory
    {V : Type*} [Fintype V] [LinearOrder V] {q n : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + n)) {X : Type*} (pos : Fin (q + q + n) → X)
    (f : X → ℝ) (d : X → X → ℝ) (hd0 : ∀ x y, 0 ≤ d x y) (hdsymm : ∀ x y, d x y = d y x)
    (hlip : ∀ x y, f x ≤ f y + d x y) (comp : V → Prop)
    (hcomp : ∀ σ τ, comp (a.owner σ) → a.owner τ = a.owner σ → pos σ = pos τ)
    (M : ℝ) (hM : ∀ σ, ¬ comp (a.owner σ) → f (pos σ) ≤ M) (hex : ∃ v, ¬ comp v)
    (T : Finset (ForestPair V)) (hT : T ∈ wickSpanningTrees)
    (H : ContractionHistory q T.toList.length)
    (hH : ContractionHistoryCompatible T.toList a.blackVertex a.whiteVertex H)
    (L : Matrix (Fin q) (Fin q) ℝ)
    (hL : ∀ i j, L i j = d (pos (Fin.castAdd n (Fin.castAdd q i)))
      (pos (Fin.castAdd n (Fin.natAdd q j)))) :
    ∀ σ, f (pos σ) ≤ M + vacuumPlanarContractionLength L H := by
  classical
  intro σ₀
  let G := forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) T
  have hG : G = forestHistoryGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) ⊥ T.toList :=
    rfl
  have hconn : G.reachableSetoid = ⊤ := by
    unfold wickSpanningTrees at hT
    exact (Finset.mem_filter.mp hT).2
  have hF := contractionHistoryCompatible_forall₂ T.toList a.blackVertex a.whiteVertex H hH
  let ps := contractionHistoryPairs H
  let key (p : Fin q × Fin q) : Sym2 V := s(a.blackVertex p.1, a.whiteVertex p.2)
  let w (p : Fin q × Fin q) : ℝ := L p.1 p.2
  have hw0 : ∀ p, 0 ≤ w p := fun p => by simp only [w, hL]; exact hd0 _ _
  let ℓ (σ : Sym2 V) : ℝ := (ps.map (fun p => if key p = σ then w p else 0)).sum
  have hℓ : ∀ σ, 0 ≤ ℓ σ := fun σ => List.sum_nonneg (fun r hr => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hr
    split_ifs
    · exact hw0 t
    · exact le_rfl)
  let S (v : V) : Set X := {x | ∃ σ, a.owner σ = v ∧ pos σ = x}
  have hedge : ∀ x y, G.Adj x y → ∃ p ∈ ps, key p = s(x, y) := by
    intro x y hxy
    rw [hG, forestHistoryGraph_adj_iff] at hxy
    rcases hxy with hbot | ⟨⟨e, he, hse⟩, -⟩
    · exact absurd hbot (by simp)
    · obtain ⟨p, hp, hpe⟩ := forall₂_exists_right hF e he
      exact ⟨p, hp, hpe.trans hse.symm⟩
  have hadj : ∀ v v', G.Adj v v' → comp v → ∀ x ∈ S v, ∃ y ∈ S v', f x ≤ f y + ℓ s(v, v') := by
    intro v v' hvv hcv x hx
    obtain ⟨σ₁, hσ₁, rfl⟩ := hx
    obtain ⟨⟨i, j⟩, hp, hkey⟩ := hedge v v' hvv
    have hlp : w (i, j) ≤ ℓ s(v, v') := by
      rw [← hkey]
      exact le_group_sum key w hw0 ps (i, j) hp
    have hkey' : s(a.blackVertex i, a.whiteVertex j) = s(v, v') := hkey
    have hwij : w (i, j) = d (pos (Fin.castAdd n (Fin.castAdd q i)))
      (pos (Fin.castAdd n (Fin.natAdd q j))) := hL i j
    have hob : a.owner (Fin.castAdd n (Fin.castAdd q i)) = a.blackVertex i := rfl
    have how : a.owner (Fin.castAdd n (Fin.natAdd q j)) = a.whiteVertex j := rfl
    rcases Sym2.eq_iff.mp hkey' with ⟨hb, hwh⟩ | ⟨hb, hwh⟩
    · have hpos : pos σ₁ = pos (Fin.castAdd n (Fin.castAdd q i)) :=
        hcomp σ₁ _ (hσ₁ ▸ hcv) (hob.trans (hb.trans hσ₁.symm))
      refine ⟨pos (Fin.castAdd n (Fin.natAdd q j)), ⟨_, how.trans hwh, rfl⟩, ?_⟩
      rw [hpos]
      have := hlip (pos (Fin.castAdd n (Fin.castAdd q i))) (pos (Fin.castAdd n (Fin.natAdd q j)))
      linarith
    · have hpos : pos σ₁ = pos (Fin.castAdd n (Fin.natAdd q j)) :=
        hcomp σ₁ _ (hσ₁ ▸ hcv) (how.trans (hwh.trans hσ₁.symm))
      refine ⟨pos (Fin.castAdd n (Fin.castAdd q i)), ⟨_, hob.trans hb, rfl⟩, ?_⟩
      rw [hpos]
      have := hlip (pos (Fin.castAdd n (Fin.natAdd q j))) (pos (Fin.castAdd n (Fin.castAdd q i)))
      rw [hdsymm] at this
      have hlp' : w (i, j) ≤ ℓ s(v, v') := hlp
      linarith
  obtain ⟨u, hu⟩ := hex
  have hreach : G.Reachable (a.owner σ₀) u := by
    have h : G.reachableSetoid (a.owner σ₀) u := by rw [hconn]; trivial
    exact h
  obtain ⟨wk, hwk⟩ := hreach.exists_isPath
  have hmain := slot_potential_le_of_walk G comp ℓ hℓ S f M
    (fun v hv x hx => by obtain ⟨σ, hσ, rfl⟩ := hx; exact hM σ (hσ ▸ hv)) hadj wk hu
    (pos σ₀) ⟨σ₀, rfl, rfl⟩
  let Sfin : Finset (Sym2 V) := (ps.map key).toFinset
  have hsub : wk.edges.toFinset ⊆ Sfin := by
    intro σ hσ
    rw [List.mem_toFinset] at hσ
    induction σ using Sym2.ind with
    | _ x y =>
      obtain ⟨p, hp, hpk⟩ := hedge x y (wk.adj_of_mem_edges hσ)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, hpk⟩)
  have hsum : (wk.edges.map ℓ).sum = ∑ σ ∈ wk.edges.toFinset, ℓ σ :=
    (List.sum_toFinset ℓ hwk.edges_nodup).symm
  have hle : ∑ σ ∈ wk.edges.toFinset, ℓ σ ≤ ∑ σ ∈ Sfin, ℓ σ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun σ _ _ => hℓ σ)
  have htot : ∑ σ ∈ Sfin, ℓ σ = (ps.map w).sum :=
    sum_group_by_key key w Sfin ps (fun p hp => List.mem_toFinset.mpr (List.mem_map_of_mem hp))
  rw [vacuumPlanarContractionLength_eq_sum_pairs]
  have hps : (ps.map (fun p => L p.1 p.2)).sum = (ps.map w).sum := rfl
  rw [hps]
  linarith

end TiltedIsing.Impl.RG.Packet3
