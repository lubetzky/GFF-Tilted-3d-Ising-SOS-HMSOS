-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalTreeReach
import Mathlib.Tactic

/-! # The slots of a connected Wick history are within the total length of one another

Let `a` be a Gaussian occurrence family on the vertices `V`, `T` a spanning tree of `V` and `H` a
contraction history compatible with `T`. Suppose that the slots owned by one vertex `v` are
pairwise at distance at most `W v` for a symmetric nonnegative function `d` satisfying the triangle
inequality. Then any two slots of `a` are at distance at most `∑ v, W v` plus the length of the
selected lines of `H`. This is the pairwise companion of `slot_potential_le_of_wickHistory`, from
which the combinatorial part of the proof is taken.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

private theorem sum_group_by_key' {α β : Type*} [DecidableEq β] (key : α → β) (f : α → ℝ)
    (S : Finset β) :
    ∀ ps : List α, (∀ p ∈ ps, key p ∈ S) →
      ∑ σ ∈ S, (ps.map (fun p => if key p = σ then f p else 0)).sum = (ps.map f).sum
  | [], _ => by simp
  | p :: ps, h => by
    have hp : key p ∈ S := h p List.mem_cons_self
    have ih := sum_group_by_key' key f S ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    congr 1
    rw [Finset.sum_ite_eq S (key p) (fun _ => f p)]
    simp [hp]

private theorem le_group_sum' {α β : Type*} [DecidableEq β] (key : α → β) (f : α → ℝ)
    (hf : ∀ p, 0 ≤ f p) :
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
    · have := le_group_sum' key f hf ps p hp'
      have : 0 ≤ (if key q = key p then f q else 0) := by
        split_ifs
        · exact hf q
        · exact le_rfl
      linarith

private theorem forall₂_exists_right' {α β : Type*} {R : α → β → Prop}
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

/-- Walk induction for pairs of slots. If the slots of one vertex are pairwise within `W v`, and
every edge of the walk carries a pair of slots of its two ends within the edge cost, then any slot
at the start and any slot at the end are within the sum of the vertex terms and the edge costs
along the walk. -/
theorem slot_pair_le_of_walk {V X : Type*} (G : SimpleGraph V) (ℓ : Sym2 V → ℝ)
    (S : V → Set X) (d : X → X → ℝ) (W : V → ℝ)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hW : ∀ v, ∀ x ∈ S v, ∀ y ∈ S v, d x y ≤ W v)
    (hadj : ∀ v v', G.Adj v v' → ∃ x ∈ S v, ∃ y ∈ S v', d x y ≤ ℓ s(v, v'))
    {v u : V} (w : G.Walk v u) :
    ∀ x ∈ S v, ∀ z ∈ S u, d x z ≤ (w.support.map W).sum + (w.edges.map ℓ).sum := by
  induction w with
  | nil =>
    intro x hx z hz
    simpa using hW _ x hx z hz
  | @cons v v₂ u hadj' w ih =>
    intro x hx z hz
    obtain ⟨x', hx', y', hy', hxy⟩ := hadj v v₂ hadj'
    have h1 := hW v x hx x' hx'
    have h2 := ih y' hy' z hz
    have h3 := htri x x' z
    have h4 := htri x' y' z
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons]
    linarith

/-- **Pairwise reach of a connected Wick history.** Let the slots owned by one vertex be pairwise
within `W v`, for a pseudometric `d`. Then any two slots of the occurrence family are within
`∑ v, W v` plus the length of the selected lines of a history compatible with a spanning tree. -/
theorem slot_pair_le_of_wickHistory
    {V : Type*} [Fintype V] [LinearOrder V] {q n : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + n)) {X : Type*} (pos : Fin (q + q + n) → X)
    (d : X → X → ℝ) (hd0 : ∀ x y, 0 ≤ d x y) (hdsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (W : V → ℝ) (hW0 : ∀ v, 0 ≤ W v)
    (hW : ∀ σ τ, a.owner σ = a.owner τ → d (pos σ) (pos τ) ≤ W (a.owner σ))
    (T : Finset (ForestPair V)) (hT : T ∈ wickSpanningTrees)
    (H : ContractionHistory q T.toList.length)
    (hH : ContractionHistoryCompatible T.toList a.blackVertex a.whiteVertex H)
    (L : Matrix (Fin q) (Fin q) ℝ)
    (hL : ∀ i j, L i j = d (pos (Fin.castAdd n (Fin.castAdd q i)))
      (pos (Fin.castAdd n (Fin.natAdd q j)))) :
    ∀ σ τ, d (pos σ) (pos τ) ≤ ∑ v, W v + vacuumPlanarContractionLength L H := by
  classical
  intro σ₀ τ₀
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
    · obtain ⟨p, hp, hpe⟩ := forall₂_exists_right' hF e he
      exact ⟨p, hp, hpe.trans hse.symm⟩
  have hadj : ∀ v v', G.Adj v v' → ∃ x ∈ S v, ∃ y ∈ S v', d x y ≤ ℓ s(v, v') := by
    intro v v' hvv
    obtain ⟨⟨i, j⟩, hp, hkey⟩ := hedge v v' hvv
    have hlp : w (i, j) ≤ ℓ s(v, v') := by
      rw [← hkey]
      exact le_group_sum' key w hw0 ps (i, j) hp
    have hkey' : s(a.blackVertex i, a.whiteVertex j) = s(v, v') := hkey
    have hwij : w (i, j) = d (pos (Fin.castAdd n (Fin.castAdd q i)))
      (pos (Fin.castAdd n (Fin.natAdd q j))) := hL i j
    have hob : a.owner (Fin.castAdd n (Fin.castAdd q i)) = a.blackVertex i := rfl
    have how : a.owner (Fin.castAdd n (Fin.natAdd q j)) = a.whiteVertex j := rfl
    rcases Sym2.eq_iff.mp hkey' with ⟨hb, hwh⟩ | ⟨hb, hwh⟩
    · refine ⟨pos (Fin.castAdd n (Fin.castAdd q i)), ⟨_, hob.trans hb, rfl⟩,
        pos (Fin.castAdd n (Fin.natAdd q j)), ⟨_, how.trans hwh, rfl⟩, ?_⟩
      rw [← hwij]
      exact hlp
    · refine ⟨pos (Fin.castAdd n (Fin.natAdd q j)), ⟨_, how.trans hwh, rfl⟩,
        pos (Fin.castAdd n (Fin.castAdd q i)), ⟨_, hob.trans hb, rfl⟩, ?_⟩
      rw [hdsymm, ← hwij]
      exact hlp
  have hreach : G.Reachable (a.owner σ₀) (a.owner τ₀) := by
    have h : G.reachableSetoid (a.owner σ₀) (a.owner τ₀) := by rw [hconn]; trivial
    exact h
  obtain ⟨wk, hwk⟩ := hreach.exists_isPath
  have hmain := slot_pair_le_of_walk G ℓ S d W htri
    (fun v x hx y hy => by
      obtain ⟨σ, hσ, rfl⟩ := hx
      obtain ⟨τ, hτ, rfl⟩ := hy
      have := hW σ τ (hσ.trans hτ.symm)
      rwa [hσ] at this) hadj wk (pos σ₀) ⟨σ₀, rfl, rfl⟩ (pos τ₀) ⟨τ₀, rfl, rfl⟩
  -- the vertex terms
  have hvert : (wk.support.map W).sum ≤ ∑ v, W v := by
    rw [← List.sum_toFinset W hwk.support_nodup]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hW0 v
  -- the edge terms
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
    sum_group_by_key' key w Sfin ps (fun p hp => List.mem_toFinset.mpr (List.mem_map_of_mem hp))
  rw [vacuumPlanarContractionLength_eq_sum_pairs]
  have hps : (ps.map (fun p => L p.1 p.2)).sum = (ps.map w).sum := rfl
  rw [hps]
  linarith

end TiltedIsing.Impl.RG.Packet3
