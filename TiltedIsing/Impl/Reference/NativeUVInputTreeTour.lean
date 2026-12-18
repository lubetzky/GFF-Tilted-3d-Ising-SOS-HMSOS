-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic

/-! # A weighted traversal of a finite tree

The closed traversal used in the proof of Lemma 5.49 [`lem:gaussian-uv-input`] counts each edge twice, with
its original cost. The leaf excursion follows the rooted traversal
construction in `TiltedIsing.Impl.Combinatorics.ConnectedSets`.
-/

public section

open SimpleGraph

namespace TiltedIsing.Impl.Reference

universe u

private theorem treeTour_aux {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (root : V)
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ p : G.Walk root root, (∀ v, v ∈ p.support) ∧
      (p.edges.map w).sum ≤ 2 * ∑ e ∈ G.edgeFinset, w e := by
  suffices H : ∀ n : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.IsTree → Fintype.card V = n → ∀ (root : V)
        (w : Sym2 V → ℝ), (∀ e, 0 ≤ w e) →
      ∃ p : G.Walk root root, (∀ v, v ∈ p.support) ∧
        (p.edges.map w).sum ≤ 2 * ∑ e ∈ G.edgeFinset, w e by
    exact H _ G hG rfl root w hw
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V instV G instAdj hG hn root w hw
    classical
    by_cases hsmall : n ≤ 1
    · let : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (hn ▸ hsmall)
      refine ⟨Walk.nil, fun v => by simp [Subsingleton.elim v root], ?_⟩
      simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Finset.sum_nonneg fun e _ => hw e)
    · let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (hn.symm ▸ by omega)
      obtain ⟨x, y, hxy, hx, hy⟩ := hG.exists_ne_and_degree_eq_one
      let leaf := if root = x then y else x
      have hroot : root ≠ leaf := by
        by_cases hr : root = x
        · rw [show leaf = y by simp [leaf, hr], hr]
          exact hxy
        · rw [show leaf = x by simp [leaf, hr]]
          exact hr
      have hleaf : G.degree leaf = 1 := by
        by_cases hr : root = x
        · rw [show leaf = y by simp [leaf, hr]]
          exact hy
        · rw [show leaf = x by simp [leaf, hr]]
          exact hx
      obtain ⟨u, hlu, _⟩ :=
        (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := G) (v := leaf)).mp hleaf
      let S : Set V := {leaf}ᶜ
      let H := G.induce S
      let emb := SimpleGraph.Embedding.induce (G := G) S
      let e := (Function.Embedding.subtype (· ∈ S)).sym2Map
      have hH : H.IsTree :=
        ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hleaf, hG.isAcyclic.induce S⟩
      have hcard : Fintype.card S < n := by
        change Fintype.card {v : V // ¬ v = leaf} < n
        rw [Fintype.card_subtype_compl (fun v : V => v = leaf)]
        simp only [Fintype.card_unique, hn]
        omega
      let r : S := ⟨root, by simpa [S] using hroot⟩
      obtain ⟨p, hp, hpCost⟩ := ih _ hcard H hH rfl r (w ∘ e) (fun a => hw (e a))
      let q : G.Walk root root := p.map emb.toHom
      have hcover (v : V) (hv : v ≠ leaf) : v ∈ q.support := by
        change v ∈ (p.map emb.toHom).support
        rw [Walk.support_map]
        exact List.mem_map.mpr ⟨⟨v, by simpa [S] using hv⟩, hp _, rfl⟩
      have hu : u ∈ q.support := hcover u hlu.ne.symm
      let left := q.takeUntil u hu
      let right := q.dropUntil u hu
      let excursion : G.Walk u u := Walk.cons hlu.symm (Walk.cons hlu Walk.nil)
      let tour := left.append (excursion.append right)
      have hsplit : left.append right = q := q.take_spec hu
      refine ⟨tour, ?_, ?_⟩
      · intro v
        by_cases hv : v = leaf
        · subst v
          have hv : leaf ∈ excursion.support := by simp [excursion]
          exact Walk.support_subset_support_append_right left (excursion.append right)
            (Walk.support_subset_support_append_left excursion right hv)
        · have hv' : v ∈ (left.append right).support := hsplit.symm ▸ hcover v hv
          rcases (Walk.mem_support_append_iff left right).mp hv' with hl | hr
          · exact Walk.support_subset_support_append_left left (excursion.append right) hl
          · exact Walk.support_subset_support_append_right left (excursion.append right)
              (Walk.support_subset_support_append_right excursion right hr)
      · have hqCost : (q.edges.map w).sum = (p.edges.map (w ∘ e)).sum := by
          change ((p.map emb.toHom).edges.map w).sum = _
          rw [Walk.edges_map, List.map_map]
          rfl
        have ht : (tour.edges.map w).sum =
            (q.edges.map w).sum + 2 * w s(leaf,u) := by
          rw [← hsplit]
          simp only [tour, Walk.edges_append, List.map_append, List.sum_append, excursion,
            Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          rw [Sym2.eq_swap (a := u) (b := leaf)]
          ring
        have he : H.edgeFinset.map e = G.edgeFinset ∩ S.toFinset.sym2 :=
          G.map_edgeFinset_induce
        have hdis : s(leaf,u) ∉ H.edgeFinset.map e := by
          rw [he]
          simp [S, Finset.mem_sym2_iff]
        have hle : insert s(leaf,u) (H.edgeFinset.map e) ⊆ G.edgeFinset := by
          apply Finset.insert_subset (by simpa using hlu) ?_
          rw [he]
          exact Finset.inter_subset_left
        have hpay := Finset.sum_le_sum_of_subset_of_nonneg hle (fun a _ _ => hw a)
        rw [Finset.sum_insert hdis, Finset.sum_map] at hpay
        rw [ht, hqCost]
        change (p.edges.map (w ∘ e)).sum + 2 * w s(leaf,u) ≤ _
        simp only [Function.comp_apply] at hpCost
        linarith only [hpCost, hpay]

/-- A closed walk starting at the prescribed root covers a finite tree
with at most twice the total nonnegative edge cost. -/
theorem exists_weighted_tree_tour {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (root : V) (w : Sym2 V → ℝ)
    (hw : ∀ e, 0 ≤ w e) :
    ∃ p : G.Walk root root, (∀ v, v ∈ p.support) ∧
      (p.edges.map w).sum ≤ 2 * ∑ e ∈ G.edgeFinset, w e :=
  treeTour_aux G hG root w hw

end TiltedIsing.Impl.Reference
