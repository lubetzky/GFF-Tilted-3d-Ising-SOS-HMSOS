-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityIncidenceBridge
public import TiltedIsing.Impl.RG.RenormalizedTreeWickAnchors
import Mathlib.Tactic

/-! # Oriented routing coordinates for a connected Wick matching -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Forget the orientation of the labelled contractions when deciding
adjacency. A loop still contributes a spectral factor. -/
@[expose] def DiracConnectedIncidence.graph {V : Type*} {q : ℕ}
    (G : DiracConnectedIncidence V q) : SimpleGraph V :=
  diracWickContractionGraph G.source G.target (Equiv.refl _)

/-- The incidence connectivity used for absolute summability also
gives a connected simple graph on the original vertices. -/
theorem DiracConnectedIncidence.graph_connected {V : Type*} {q : ℕ}
    (G : DiracConnectedIncidence V q) : G.graph.Connected := by
  have reaches (u v : V)
      (h : Relation.EqvGen (fun a b => ∃ i, G.source i = a ∧ G.target i = b) u v) :
      G.graph.Reachable u v := by
    induction h with
    | rel u v he =>
      obtain ⟨i, hi, hj⟩ := he
      by_cases huv : u = v
      · rw [← huv]
      · exact (show G.graph.Adj u v from ⟨huv, i, Or.inl ⟨hi, hj⟩⟩).reachable
    | refl u => exact SimpleGraph.Reachable.refl _
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ hu hv => exact hu.trans hv
  have : Nonempty V := ⟨G.root⟩
  exact ⟨fun u v => (reaches _ _ (G.connected u)).symm.trans (reaches _ _ (G.connected v))⟩

/-- The actual contraction labels whose endpoints are used as parent
edges. The first endpoint may be either the parent or the child. -/
theorem DiracConnectedIncidence.exists_parentLine {V : Type*} {q : ℕ}
    (G : DiracConnectedIncidence V q) (v : {v : V // v ≠ G.root}) :
    let p := renormalizedAnchorParent G.graph G.graph_connected G.root v
    ∃ e, (G.source e = v.val ∧ G.target e = p) ∨
      (G.source e = p ∧ G.target e = v.val) := by
  exact (renormalizedAnchorParent_adj G.graph G.graph_connected G.root v).2

/-- One labelled Wick line per non-root vertex, selected from the
original matching. Parallel lines retain distinct labels. -/
@[expose] noncomputable def DiracConnectedIncidence.parentLine {V : Type*} {q : ℕ}
    (G : DiracConnectedIncidence V q) (v : {v : V // v ≠ G.root}) : Fin q :=
  (G.exists_parentLine v).choose

/-- The selected line joins the child to its actual decreasing parent. -/
theorem DiracConnectedIncidence.parentLine_endpoints {V : Type*} {q : ℕ}
    (G : DiracConnectedIncidence V q) (v : {v : V // v ≠ G.root}) :
    let p := renormalizedAnchorParent G.graph G.graph_connected G.root v
    (G.source (G.parentLine v) = v.val ∧ G.target (G.parentLine v) = p) ∨
      (G.source (G.parentLine v) = p ∧ G.target (G.parentLine v) = v.val) :=
  (G.exists_parentLine v).choose_spec

/-- Distinct children choose distinct actual Wick lines. -/
theorem DiracConnectedIncidence.parentLine_injective {V : Type*} {q : ℕ}
    (G : DiracConnectedIncidence V q) : Function.Injective G.parentLine := by
  intro v w h
  apply renormalizedAnchorParentEdge_injective G.graph G.graph_connected G.root
  apply Subtype.ext
  have hedge (v : {v : V // v ≠ G.root}) :
      (renormalizedAnchorParentEdge G.graph G.graph_connected G.root v).val =
        s(G.source (G.parentLine v), G.target (G.parentLine v)) := by
    rcases G.parentLine_endpoints v with hv | hv
    · simp [renormalizedAnchorParentEdge, hv.1, hv.2]
    · simp [renormalizedAnchorParentEdge, hv.1, hv.2, Sym2.eq_swap]
  rw [hedge, hedge, h]

/-- Orient a child-to-parent coordinate as the labelled contraction
itself. Its inverse uses the same change of sign. -/
@[expose] noncomputable def DiracConnectedIncidence.parentOrientation
    {V X : Type*} {q : ℕ} [AddCommGroup X]
    (G : DiracConnectedIncidence V q) (v : {v : V // v ≠ G.root}) : X ≃+ X :=
  if G.source (G.parentLine v) = v.val then AddEquiv.refl X else AddEquiv.neg X

/-- In the oriented tree coordinates the edge variable is literally
the source position minus the target position of the selected Wick
propagator (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem DiracConnectedIncidence.parentOrientation_apply {V X : Type*} {q : ℕ}
    [AddCommGroup X] (G : DiracConnectedIncidence V q)
    (v : {v : V // v ≠ G.root}) (x : V → X) :
    G.parentOrientation v (x v.val - x (renormalizedAnchorParent G.graph G.graph_connected G.root v)) =
      x (G.source (G.parentLine v)) - x (G.target (G.parentLine v)) := by
  have hne := (renormalizedAnchorParent_decreases G.graph G.graph_connected G.root v).ne
  have hparent : renormalizedAnchorParent G.graph G.graph_connected G.root v ≠ v.val :=
    fun h => hne (congrArg (fun u => G.graph.dist u G.root) h)
  rcases G.parentLine_endpoints v with h | h
  · simp [parentOrientation, h.1, h.2]
  · simp [parentOrientation, h.1, h.2, hparent, neg_sub]

/-- Independent oriented tree increments reconstruct all the centers
of a Wick graph with its original root fixed. The same coordinates
work with lattice and continuum positions. -/
@[expose] noncomputable def DiracConnectedIncidence.orientedAnchorEquiv
    {V X : Type*} {q : ℕ} [AddCommGroup X] (G : DiracConnectedIncidence V q) :
    ({v : V // v ≠ G.root} → X) ≃ {x : V → X // x G.root = 0} :=
  (Equiv.piCongrRight fun v => (G.parentOrientation (X := X) v).symm.toEquiv).trans
    (renormalizedGraphAnchorEquiv G.graph G.graph_connected G.root)

/-- Reading a tree increment after reconstructing the centers gives the
exact argument of the selected shell line, before its internal shift. -/
theorem DiracConnectedIncidence.orientedAnchorEquiv_symm_apply
    {V X : Type*} {q : ℕ} [AddCommGroup X] (G : DiracConnectedIncidence V q)
    (x : {x : V → X // x G.root = 0}) (v : {v : V // v ≠ G.root}) :
    G.orientedAnchorEquiv.symm x v =
      x.val (G.source (G.parentLine v)) - x.val (G.target (G.parentLine v)) :=
  G.parentOrientation_apply v x.val

/-- Loop labels are the complement of the selected tree-line labels.
The split is a bijection on the original lines, including self lines. -/
@[expose] noncomputable def DiracConnectedIncidence.treeLoopEquiv {V : Type*} {q : ℕ}
    (G : DiracConnectedIncidence V q) :
    {v : V // v ≠ G.root} ⊕ {e : Fin q // e ∉ Set.range G.parentLine} ≃ Fin q :=
  (Equiv.sumCongr (Equiv.ofInjective G.parentLine G.parentLine_injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range G.parentLine))

@[simp] theorem DiracConnectedIncidence.treeLoopEquiv_inl {V : Type*} {q : ℕ}
    (G : DiracConnectedIncidence V q) (v : {v : V // v ≠ G.root}) :
    G.treeLoopEquiv (Sum.inl v) = G.parentLine v := rfl

@[simp] theorem DiracConnectedIncidence.treeLoopEquiv_inr {V : Type*} {q : ℕ}
    (G : DiracConnectedIncidence V q) (e : {e : Fin q // e ∉ Set.range G.parentLine}) :
    G.treeLoopEquiv (Sum.inr e) = e.val := rfl

end TiltedIsing.Impl.RG
