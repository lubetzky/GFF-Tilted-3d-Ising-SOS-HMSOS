-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionExceptional

/-! # The connected footprint union of a switch component

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]): on the exceptional event a connected union `U` of group patterns
and mark footprints contains a point of the observation set and has large diameter.

This is the form of `interfacePerturbedExceptional_footprintUnion_of_edgeOverlap` used by the
connection estimate: the source object is an arbitrary present object linked to an observed group
by the switch graph (so that it serves the total variation and the covariance connection alike),
and the conclusion records that every mark of the union has a group neighbour in the union (there
are no mark--mark edges), which is what makes the marks of the union attached to its groups
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: "where every counted mark meets a selected group").
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open scoped Classical
noncomputable section

variable {α : Type*} [DecidableEq α] {C₀ : ℕ} (F : InterfaceContactFamily C₀)
  (world : Option F.Sector) (compatible : α → α → Prop)
  (change : α → Finset (F.Plaquette world))

/-- **Connected union of a switch component.** If `a` is linked to the group `g₀ ∈ left ∪ right`
in the switch graph, there is a set `S` of present objects containing both whose footprints have a
connected union, and every mark of `S` has an adjacent group in `S`. -/
theorem interfacePerturbedSwitchComponent_union
    {Tile : Type*} (H : SimpleGraph Tile) (footprint : α ⊕ F.Label world → Finset Tile)
    (left right : Finset α) (Ml Mr : Finset (F.Label world))
    (hfoot : ∀ a ∈ (left ∪ right).disjSum (Ml ∪ Mr), (H.induce (footprint a : Set Tile)).Connected)
    (hoverlap : ∀ a b, interfacePerturbedSwitchEdge F world compatible change
      (left ∪ right) (Ml ∪ Mr) a b →
      ((footprint a : Set Tile) ∩ (footprint b : Set Tile)).Nonempty)
    (g₀ : α) (hg₀ : g₀ ∈ left ∪ right) (a : α ⊕ F.Label world)
    (hpath : Relation.EqvGen (interfacePerturbedSwitchEdge F world compatible change
      (left ∪ right) (Ml ∪ Mr)) (.inl g₀) a) :
    ∃ S ⊆ (left ∪ right).disjSum (Ml ∪ Mr),
      (H.induce ((S.biUnion footprint : Finset Tile) : Set Tile)).Connected ∧
      Sum.inl g₀ ∈ S ∧ a ∈ S ∧
      ∀ x : F.Label world, Sum.inr x ∈ S → ∃ g : α, Sum.inl g ∈ S ∧
        interfacePerturbedSwitchEdge F world compatible change (left ∪ right) (Ml ∪ Mr)
          (.inl g) (.inr x) := by
  let edge := interfacePerturbedSwitchEdge F world compatible change (left ∪ right) (Ml ∪ Mr)
  let G : SimpleGraph (α ⊕ F.Label world) :=
    { Adj := fun u v => u ≠ v ∧ (edge u v ∨ edge v u)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let present := (left ∪ right).disjSum (Ml ∪ Mr)
  have hedge {u v} (h : edge u v) : u ∈ present ∧ v ∈ present := by
    cases u <;> cases v <;> simp_all [edge, present, interfacePerturbedSwitchEdge]
  have hreach {u v} (h : Relation.EqvGen edge u v) : G.Reachable u v := by
    induction h with
    | rel u v h =>
      by_cases e : u = v
      · subst v
        exact .rfl
      · exact (show G.Adj u v from ⟨e, Or.inl h⟩).reachable
    | refl => exact .rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  have hroot : Sum.inl g₀ ∈ present := Finset.inl_mem_disjSum.mpr hg₀
  -- off the present objects the footprint is replaced by that of `g₀`, to make it connected
  let fp : α ⊕ F.Label world → Finset Tile := fun a =>
    if a ∈ present then footprint a else footprint (.inl g₀)
  have hfpeq : ∀ a ∈ present, fp a = footprint a := fun a ha => if_pos ha
  have hfp : ∀ a, (H.induce (fp a : Set Tile)).Connected := by
    intro a
    by_cases ha : a ∈ present
    · rw [hfpeq a ha]; exact hfoot a ha
    · have : fp a = footprint (.inl g₀) := if_neg ha
      rw [this]; exact hfoot _ hroot
  have hov' : ∀ {u v}, edge u v → ((fp u : Set Tile) ∩ (fp v : Set Tile)).Nonempty := by
    intro u v h
    obtain ⟨hu, hv⟩ := hedge h
    rw [hfpeq u hu, hfpeq v hv]
    exact hoverlap u v h
  let C := G.connectedComponentMk (.inl g₀)
  let S := present.filter fun v => v ∈ C.supp
  have hwalk {u v} (walk : G.Walk u v) (hu : u ∈ present) : v ∈ present := by
    induction walk with
    | nil => exact hu
    | cons e _ ih =>
      exact ih (e.2.elim (fun h => (hedge h).2) (fun h => (hedge h).1))
  have hpres {v} (hv : v ∈ C.supp) : v ∈ present := by
    obtain ⟨walk⟩ := C.reachable_of_mem_supp
      SimpleGraph.ConnectedComponent.connectedComponentMk_mem hv
    exact hwalk walk hroot
  have hS : ∀ v, v ∈ S ↔ v ∈ C.supp := fun v =>
    Finset.mem_filter.trans ⟨And.right, fun h => ⟨hpres h, h⟩⟩
  have heq : ((S.biUnion footprint : Finset Tile) : Set Tile) =
      ⋃ v ∈ C.supp, (fp v : Set Tile) := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_biUnion, Set.mem_iUnion, hS]
    constructor
    · rintro ⟨v, hv, hx⟩
      exact ⟨v, hv, by rw [hfpeq v (hpres hv)]; exact hx⟩
    · rintro ⟨v, hv, hx⟩
      exact ⟨v, hv, by rw [← hfpeq v (hpres hv)]; exact hx⟩
  have hconn := componentFootprint_connected_of_assigned G
    (fun v => (fp v : Set Tile)) H hfp
    (fun {u v} h => h.2.elim (hov' (u := u) (v := v)) (fun h => by
      rw [Set.inter_comm]
      exact hov' h)) C
  have hmem (v) (hv : G.Reachable (.inl g₀) v) : v ∈ C.supp :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
      (SimpleGraph.ConnectedComponent.sound hv.symm)
  refine ⟨S, Finset.filter_subset _ _, heq ▸ hconn, (hS _).mpr
    SimpleGraph.ConnectedComponent.connectedComponentMk_mem,
    (hS _).mpr (hmem a (hreach hpath)), ?_⟩
  intro x hx
  have hxC : Sum.inr x ∈ C.supp := (hS _).mp hx
  -- a mark of the component is reached from `g₀` through an edge from a group
  obtain ⟨p⟩ := C.reachable_of_mem_supp hxC
    SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  cases p with
  | cons h q =>
    rename_i v
    cases v with
    | inl g' =>
      have he : edge (.inl g') (.inr x) := by
        rcases h.2 with he | he
        · simp [edge, interfacePerturbedSwitchEdge] at he
        · exact he
      exact ⟨g', (hS _).mpr (hmem _ ⟨q.reverse⟩), he⟩
    | inr y =>
      exfalso
      rcases h.2 with he | he <;> simp [edge, interfacePerturbedSwitchEdge] at he

end
end TiltedIsing.Impl.Interface
