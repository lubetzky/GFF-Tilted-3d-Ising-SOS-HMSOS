-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Image

/-! # Transport of footprint overlap graphs along equivalences of their vertices

General facts used to compare the footprint stacks of the physical carrier `CompleteInterfaceHistory`
and of the cylinder carrier `CylCompleteHistory` (§3.3.6 [`sec:interface-perturbed-projected-history`] for the
expanded footprint, `prop:interface-perturbed-expanded-footprints`): a graph on a type of vertices
carrying footprints, in which distinct vertices are adjacent iff their footprints meet, is determined
up to isomorphism by the footprints; an equivalence of vertex types that preserves footprints induces
an isomorphism of graphs, a bijection of connected components, and preserves the union footprints of
components. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set
noncomputable section

section Graph

variable {α β X : Type*}

/-- An equivalence of vertex types that preserves footprint overlap of distinct vertices induces an
isomorphism of the graphs whose adjacency is `a ≠ b` with meeting footprints. -/
def footprintGraphIso (G : SimpleGraph α) (G' : SimpleGraph β) (f : α → Set X) (g : β → Set X)
    (hG : ∀ a b, G.Adj a b ↔ a ≠ b ∧ (f a ∩ f b).Nonempty)
    (hG' : ∀ a b, G'.Adj a b ↔ a ≠ b ∧ (g a ∩ g b).Nonempty)
    (e : α ≃ β) (hfg : ∀ a, g (e a) = f a) : G ≃g G' where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    rw [hG', hG, hfg, hfg]
    exact and_congr e.injective.ne_iff Iff.rfl

/-- A footprint-preserving graph isomorphism preserves the union footprint of every connected
component. -/
theorem iso_component_footprint {G : SimpleGraph α} {G' : SimpleGraph β} (Φ : G ≃g G')
    (f : α → Set X) (g : β → Set X) (hfg : ∀ a, g (Φ a) = f a) (C : G.ConnectedComponent) :
    (⋃ d ∈ C.supp, f d) = ⋃ d' ∈ (Φ.connectedComponentEquiv C).supp, g d' := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨d, hd, hx⟩
    refine ⟨Φ d, ?_, by rwa [hfg]⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hd ⊢
    rw [← hd]
    rfl
  · rintro ⟨d', hd', hx⟩
    refine ⟨Φ.symm d', ?_, by rwa [← hfg, Φ.apply_symm_apply]⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hd' ⊢
    apply Φ.connectedComponentEquiv.injective
    rw [← hd']
    change G'.connectedComponentMk (Φ (Φ.symm d')) = G'.connectedComponentMk d'
    rw [Φ.apply_symm_apply]

/-- The bijection of components induced by a graph isomorphism sends the component of a vertex to
the component of its image. -/
theorem iso_connectedComponentEquiv_mk {G : SimpleGraph α} {G' : SimpleGraph β} (Φ : G ≃g G')
    (a : α) :
    Φ.connectedComponentEquiv (G.connectedComponentMk a) = G'.connectedComponentMk (Φ a) := rfl

end Graph

section Finset

variable {γ δ : Type*}

/-- The equivalence of the subtypes of a finite set and of its image under an equivalence. -/
def finsetMapEquiv (e : γ ≃ δ) (s : Finset γ) : ↥s ≃ ↥(s.map e.toEmbedding) :=
  Equiv.subtypeEquiv e (fun a => (Finset.mem_map' e.toEmbedding).symm)

@[simp] theorem finsetMapEquiv_val (e : γ ≃ δ) (s : Finset γ) (a : ↥s) :
    ((finsetMapEquiv e s a : ↥(s.map e.toEmbedding)) : δ) = e a.1 := rfl

end Finset

end
end TiltedIsing.Impl.Interface
end
