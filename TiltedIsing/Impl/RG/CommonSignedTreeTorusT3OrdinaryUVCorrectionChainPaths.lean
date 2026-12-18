-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionIncidences
import TiltedIsing.Impl.RG.RenormalizedTreeWickAnchors
import Mathlib.Tactic

/-! # Indexing correction children by the receiving slot and depth -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- Iterating a parent map drops one level at each step, stopping at
depth zero. -/
theorem physicalT3_chainDepth_iterate_parent {V : Type*} (parent : V → V) (depth : V → ℕ)
    (hparent : ∀ v, depth (parent v) = depth v - 1) (k : ℕ) (v : V) :
    depth ((parent^[k]) v) = depth v - k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', hparent, ih, Nat.sub_sub]

/-- A positive-depth vertex on an unbranched path has a unique terminal
receiving label, with the exact number of parent steps back to it. -/
theorem physicalT3_existsUnique_chainReceiving_of_parent {V : Type*} [Fintype V]
    (parent : V → V) (depth : V → ℕ) (recv : Fin 4 → V)
    (hparent : ∀ v, depth (parent v) = depth v - 1)
    (hchild : ∀ v, 0 < depth v →
      ∀ w w', 0 < depth w → 0 < depth w' → parent w = v → parent w' = v → w = w')
    (hleaf : ∀ v, 0 < depth v →
      if ∃ w, 0 < depth w ∧ parent w = v then ∀ l, recv l ≠ v else ∃! l, recv l = v)
    (v : V) (hv : 0 < depth v) :
    ∃! l, ∃ d, depth (recv l) = depth v + d ∧ (parent^[d]) (recv l) = v := by
  let bound := Finset.univ.sup depth
  have hb (w : V) : depth w ≤ bound := Finset.le_sup (Finset.mem_univ w)
  induction hm : bound - depth v using Nat.strong_induction_on generalizing v with
  | h m ih =>
    have hleafv := hleaf v hv
    split_ifs at hleafv with hex
    · obtain ⟨w, hw, hp⟩ := hex
      have hstep : depth w = depth v + 1 := by
        have ht := hparent w
        rw [hp] at ht
        omega
      obtain ⟨l, ⟨d, hd, he⟩, hunique⟩ := ih (bound - depth w) (by
        have := hb w
        omega) w hw rfl
      refine ⟨l, ⟨d+1, by omega, ?_⟩, ?_⟩
      · rw [Function.iterate_succ_apply', he, hp]
      · rintro l' ⟨d', hd', he'⟩
        cases d' with
        | zero => exact (hleafv l' he').elim
        | succ e =>
          let w' := (parent^[e]) (recv l')
          have hw' : 0 < depth w' := by
            change 0 < depth ((parent^[e]) (recv l'))
            rw [physicalT3_chainDepth_iterate_parent parent depth hparent]
            omega
          rw [Function.iterate_succ_apply'] at he'
          have hew := hchild v hv w' w hw' hw he' hp
          exact hunique l' ⟨e, by omega, hew⟩
    · obtain ⟨l, hl, hu⟩ := hleafv
      refine ⟨l, ⟨0, by rw [hl, Nat.add_zero], hl⟩, ?_⟩
      rintro l' ⟨d', hd', he'⟩
      cases d' with
      | zero => exact hu l' he'
      | succ e =>
        let w := (parent^[e]) (recv l')
        have hw : 0 < depth w := by
          change 0 < depth ((parent^[e]) (recv l'))
          rw [physicalT3_chainDepth_iterate_parent parent depth hparent]
          omega
        rw [Function.iterate_succ_apply'] at he'
        exact (hex ⟨w, hw, he'⟩).elim

/-- When the nonroot vertices form unbranched paths, a nonroot vertex is
uniquely specified by its terminal receiving label and its depth. Several
receiving labels at the root denote separate paths of length zero. -/
@[expose] noncomputable def physicalT3CorrectionChainPosition {V : Type*} [Fintype V]
    (parent : V → V) (depth : V → ℕ) (recv : Fin 4 → V)
    (hparent : ∀ v, depth (parent v) = depth v - 1)
    (hchild : ∀ v, 0 < depth v →
      ∀ w w', 0 < depth w → 0 < depth w' → parent w = v → parent w' = v → w = w')
    (hleaf : ∀ v, 0 < depth v →
      if ∃ w, 0 < depth w ∧ parent w = v then ∀ l, recv l ≠ v else ∃! l, recv l = v) :
    {v : V // 0 < depth v} ≃ (Σ l : Fin 4, Fin (depth (recv l))) := by
  let h (v : {v : V // 0 < depth v}) := physicalT3_existsUnique_chainReceiving_of_parent parent depth recv hparent hchild hleaf v v.2
  let pos (v : {v : V // 0 < depth v}) : Σ l : Fin 4, Fin (depth (recv l)) :=
    ⟨(h v).exists.choose, ⟨depth v - 1, by
      obtain ⟨d, hd, _⟩ := (h v).exists.choose_spec
      have hv := v.2
      omega⟩⟩
  let place (i : Σ l : Fin 4, Fin (depth (recv l))) : V :=
    (parent^[depth (recv i.1) - (i.2.val + 1)]) (recv i.1)
  have hplace (i : Σ l : Fin 4, Fin (depth (recv l))) : depth (place i) = i.2.val + 1 := by
    dsimp only [place]
    rw [physicalT3_chainDepth_iterate_parent parent depth hparent]
    have := i.2.isLt
    omega
  refine ⟨pos, fun i => ⟨place i, by rw [hplace]; exact Nat.succ_pos _⟩, ?_, ?_⟩
  · intro v
    apply Subtype.ext
    obtain ⟨d, hd, hv⟩ := (h v).exists.choose_spec
    have hval := v.2
    change (parent^[depth (recv (h v).exists.choose) - (depth v.val - 1 + 1)])
      (recv (h v).exists.choose) = v.val
    have he : depth (recv (h v).exists.choose) - (depth v.val - 1 + 1) = d := by
      change depth (recv (h v).exists.choose) = depth v.val + d at hd
      change 0 < depth v.val at hval
      omega
    exact he.symm ▸ hv
  · rintro ⟨l, j⟩
    let i : Σ l : Fin 4, Fin (depth (recv l)) := ⟨l,j⟩
    let v : {v : V // 0 < depth v} := ⟨place i, by rw [hplace]; exact Nat.succ_pos _⟩
    have hl : (h v).exists.choose = l := by
      apply (h v).unique (h v).exists.choose_spec
      refine ⟨depth (recv l) - (j.val+1), ?_, rfl⟩
      change depth (recv l) = depth (place i) + _
      rw [hplace]
      change depth (recv l) = j.val + 1 + (depth (recv l) - (j.val + 1))
      have := j.isLt
      omega
    change pos v = i
    have hj : (pos v).2.val = j.val := by
      change depth (place i) - 1 = j.val
      rw [hplace]
      rfl
    have hfst : (pos v).1 = i.1 := hl
    refine Sigma.ext hfst ?_
    exact (Fin.heq_ext_iff (congrArg (depth ∘ recv) hfst)).2 hj

/-- Each neighbour of a nonroot tree vertex is its parent or one of its
children, each occurring once. -/
theorem physicalT3_treeDegree_eq_parent_add_children {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ht : G.IsTree) (root : V)
    (v : {v : V // v ≠ root}) :
    G.degree v = 1 + Nat.card {w : {w : V // w ≠ root} //
      renormalizedAnchorParent G ht.connected root w = v.val} := by
  let parent := renormalizedAnchorParent G ht.connected root
  let Child := {w : {w : V // w ≠ root} // parent w = v.val}
  let up := renormalizedAnchorParent_adj G ht.connected root
  let f : Unit ⊕ Child → G.neighborSet v := Sum.elim
    (fun _ => ⟨parent v, up v⟩)
    (fun w => ⟨w.val.val, by
      have hw : G.Adj (parent w.val) w.val.val := (up w.val).symm
      rw [w.property] at hw
      exact hw⟩)
  have hne (w : Child) : parent v ≠ w.val.val := by
    intro h
    have hd := renormalizedAnchorParent_decreases G ht.connected root v
    have he := renormalizedAnchorParent_decreases G ht.connected root w.val
    change G.dist (parent v) root < G.dist v.val root at hd
    change G.dist (parent w.val) root < G.dist w.val.val root at he
    rw [h] at hd
    rw [w.property] at he
    exact (lt_asymm hd he)
  have hi : Function.Injective f := by
    rintro (u | u) (w | w) h
    · rfl
    · exact (hne w (congrArg Subtype.val h)).elim
    · exact (hne u (congrArg Subtype.val h).symm).elim
    · have h' : u.val.val = w.val.val := congrArg (fun x : G.neighborSet v => x.val) h
      exact congrArg Sum.inr (Subtype.ext (Subtype.ext h'))
  have hs : Function.Surjective f := by
    intro w
    let edge : G.edgeSet := ⟨s(v.val, w.val), w.property⟩
    obtain ⟨u, hu⟩ := (renormalizedAnchorParentEdge_bijective G ht root).surjective edge
    have hE : s(u.val, parent u) = s(v.val,w.val) := congrArg Subtype.val hu
    rcases Sym2.eq_iff.mp hE with ⟨h, h'⟩ | ⟨h, h'⟩
    · have hu' : u = v := Subtype.ext h
      subst u
      exact ⟨Sum.inl (), Subtype.ext h'⟩
    · exact ⟨Sum.inr ⟨u,h'⟩, Subtype.ext h⟩
  have hc := Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit,
    Nat.card_eq_fintype_card (α := G.neighborSet v), SimpleGraph.card_neighborSet_eq_degree] at hc
  exact hc.symm

/-- The native selected tree determines a position on exactly one of the
four receiving chains for every quadratic child. The length at a
receiving slot is the tree distance of its owner from the primitive.
In particular, coinciding sites do not change the assignment. -/
@[expose] noncomputable def physicalT3_taggedQuartic_chainPosition
    {n q : ℕ} (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+4))
    (tag : Fin (n+1)) (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    {S : Finset (ForestPair (Fin (n+1)))} (hS : S ∈ wickSpanningTrees)
    (h : JetKernelOneStepCompatibleHistories S.toList a.blackVertex a.whiteVertex)
    (π : Equiv.Perm (Fin 4)) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1)
      (fun e => e.1.2) S
    let recv (l : Fin 4) := a.owner (Fin.natAdd (q+q) (π.symm l))
    {v : Fin (n+1) // v ≠ tag} ≃ (Σ l : Fin 4, Fin (G.dist (recv l) tag)) := by
  intro G recv
  have ht : G.IsTree := wickSpanningTrees_isTree hS
  let parent (v : Fin (n+1)) :=
    if hv : v ≠ tag then renormalizedAnchorParent G ht.connected tag ⟨v,hv⟩ else tag
  let depth (v : Fin (n+1)) := G.dist v tag
  have hpos (v : Fin (n+1)) : v ≠ tag ↔ 0 < depth v := by
    refine ⟨ht.connected.pos_dist_of_ne, ?_⟩
    rintro h rfl
    simp [depth] at h
  have hp (v : Fin (n+1)) : depth (parent v) = depth v - 1 := by
    by_cases hv : v = tag
    · subst v
      simp [parent, depth]
    · simp only [parent, dite_eq_left hv]
      have ht' := renormalizedAnchorParent_decreases G ht.connected tag ⟨v,hv⟩
      have hadj := (renormalizedAnchorParent_adj G ht.connected tag ⟨v,hv⟩).diff_dist_adj
        (u := tag)
      let w := renormalizedAnchorParent G ht.connected tag ⟨v,hv⟩
      change G.dist w tag < G.dist v tag at ht'
      change G.dist tag w = G.dist tag v ∨ G.dist tag w = G.dist tag v + 1 ∨
        G.dist tag w = G.dist tag v - 1 at hadj
      rw [show G.dist tag v = G.dist v tag from SimpleGraph.dist_comm,
        show G.dist tag w = G.dist w tag from SimpleGraph.dist_comm] at hadj
      change G.dist w tag = G.dist v tag - 1
      omega
  letI adjacency : DecidableRel G.Adj := Classical.decRel _
  have hcard (v : Fin (n+1)) (hv : 0 < depth v) :
      Nat.card {w : Fin (n+1) // 0 < depth w ∧ parent w = v} +
        Nat.card {l : Fin 4 // recv l = v} = 1 := by
    let v' := (⟨v,(hpos v).mpr hv⟩ : {v : Fin (n+1) // v ≠ tag})
    let e : {w : Fin (n+1) // 0 < depth w ∧ parent w = v} ≃
        {w : {w : Fin (n+1) // w ≠ tag} //
          renormalizedAnchorParent G ht.connected tag w = v'.val} :=
      { toFun := fun w => ⟨⟨w.val,(hpos _).mpr w.property.1⟩, by
          simpa only [parent, dite_eq_left ((hpos _).mpr w.property.1)] using w.property.2⟩
        invFun := fun w => ⟨w.val.val,(hpos _).mp w.val.property, by
          simpa only [parent, dite_eq_left w.val.property] using w.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hc := physicalT3_treeDegree_eq_parent_add_children G ht tag v'
    rw [← Nat.card_congr e] at hc
    have he := physicalT3_taggedQuartic_degree_add_receiving a tag hlen hS h v
    rw [hlen v, if_neg ((hpos v).mpr hv)] at he
    let re : {l : Fin 4 // recv l = v} ≃ {l : Fin 4 // a.owner (Fin.natAdd (q+q) l) = v} :=
      Equiv.subtypeEquiv π.symm fun _ => Iff.rfl
    rw [← Nat.card_congr re] at he
    change G.degree v + _ = 2 at he
    change G.degree v = _ at hc
    omega
  refine (Equiv.subtypeEquiv (Equiv.refl _) hpos).trans
    (physicalT3CorrectionChainPosition parent depth recv hp ?_ ?_)
  · intro v hv w w' hw hw' hpw hpw'
    let V := {w : Fin (n+1) // 0 < depth w ∧ parent w = v}
    have hc : Nat.card V ≤ 1 := by
      have h := hcard v hv
      change Nat.card V + _ = 1 at h
      omega
    rw [Nat.card_eq_fintype_card] at hc
    haveI childrenSubsingleton : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hc
    exact congrArg Subtype.val (Subsingleton.elim (⟨w,hw,hpw⟩ : V) ⟨w',hw',hpw'⟩)
  · intro v hv
    have hc := hcard v hv
    let V := {w : Fin (n+1) // 0 < depth w ∧ parent w = v}
    let L := {l : Fin 4 // recv l = v}
    change Nat.card V + Nat.card L = 1 at hc
    split_ifs with hex
    · intro l hl
      obtain ⟨w,hw,hpw⟩ := hex
      haveI childExists : Nonempty V := ⟨⟨w,hw,hpw⟩⟩
      haveI receivingExists : Nonempty L := ⟨⟨l,hl⟩⟩
      have hV : 0 < Nat.card V := Finite.card_pos
      have hL : 0 < Nat.card L := Finite.card_pos
      omega
    · haveI childrenEmpty : IsEmpty V := ⟨fun w => hex ⟨w.val,w.property⟩⟩
      have hV : Nat.card V = 0 := by rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
      have hL : Nat.card L = 1 := by omega
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff] at hL
      obtain ⟨l, hl⟩ := hL
      exact ⟨l.val,l.property,fun l' hl' => congrArg Subtype.val (hl ⟨l',hl'⟩)⟩

/-- The four native path lengths exhaust the correction order. -/
theorem physicalT3_taggedQuartic_chainLength_sum
    {n q : ℕ} (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+4))
    (tag : Fin (n+1)) (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    {S : Finset (ForestPair (Fin (n+1)))} (hS : S ∈ wickSpanningTrees)
    (h : JetKernelOneStepCompatibleHistories S.toList a.blackVertex a.whiteVertex)
    (π : Equiv.Perm (Fin 4)) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1)
      (fun e => e.1.2) S
    (∑ l : Fin 4, G.dist (a.owner (Fin.natAdd (q+q) (π.symm l))) tag) = n := by
  intro G
  have hc := Fintype.card_congr (physicalT3_taggedQuartic_chainPosition a tag hlen hS h π)
  simpa only [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin,
    Nat.add_sub_cancel, Fintype.card_sigma, G] using hc.symm

end TiltedIsing.Impl.RG.Packet3
