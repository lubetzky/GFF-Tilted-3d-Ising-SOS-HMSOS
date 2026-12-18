-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Restriction of a graph to entire connected components -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} (G : SimpleGraph V) (keep : G.ConnectedComponent → Prop)

/-- The vertex set supported on the selected connected components. -/
def keptComponentVertices : Set V := {v | keep (G.connectedComponentMk v)}

local notation "retained" => keptComponentVertices G keep
local notation "H" => G.induce retained

private theorem inducedKeptComponents_reachable_iff (a b : retained) :
    (H).Reachable a b ↔ G.Reachable a.val b.val := by
  refine ⟨fun h => h.map (SimpleGraph.Embedding.induce retained).toHom, ?_⟩
  rw [G.reachable_iff_reflTransGen, (H).reachable_iff_reflTransGen]
  have lift (v : V) (hp : Relation.ReflTransGen G.Adj a.val v) :
      ∃ hv : keep (G.connectedComponentMk v), Relation.ReflTransGen (H).Adj a ⟨v, hv⟩ := by
    induction hp with
    | refl => exact ⟨a.2, .refl⟩
    | @tail v w _ hw ih =>
      obtain ⟨hv, ha⟩ := ih
      have hw' : keep (G.connectedComponentMk w) :=
        ConnectedComponent.connectedComponentMk_eq_of_adj hw ▸ hv
      exact ⟨hw', ha.tail hw⟩
  intro hp
  exact (lift b.val hp).choose_spec

/-- Inducing on a union of entire connected components retains each such component intact. -/
def inducedKeptComponentsEquiv : (H).ConnectedComponent ≃ {C : G.ConnectedComponent // keep C} :=
  Equiv.ofBijective
    (fun C => ⟨C.map (SimpleGraph.Embedding.induce retained).toHom,
      C.ind (fun v => v.2)⟩) (by
    constructor
    · intro C D h
      revert h
      refine C.ind₂ (fun a b he => ?_) D
      have he' : G.connectedComponentMk a.val = G.connectedComponentMk b.val := congrArg Subtype.val he
      exact ConnectedComponent.sound ((inducedKeptComponents_reachable_iff G keep a b).mpr
        (ConnectedComponent.exact he'))
    · rintro ⟨C, hC⟩
      revert hC
      refine C.ind (fun v hv => ?_)
      exact ⟨(H).connectedComponentMk ⟨v, hv⟩, rfl⟩)

@[simp] theorem inducedKeptComponentsEquiv_mk (a : retained) :
    inducedKeptComponentsEquiv G keep ((H).connectedComponentMk a) = ⟨G.connectedComponentMk a.val, a.2⟩ :=
  rfl

/-- Projecting the support of a retained component identifies it with the entire original support. -/
theorem inducedKeptComponentsEquiv_support (C : (H).ConnectedComponent) :
    Subtype.val '' C.supp = (inducedKeptComponentsEquiv G keep C).val.supp := by
  refine C.ind ?_
  intro a
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact congrArg Subtype.val (congrArg (inducedKeptComponentsEquiv G keep)
      ((ConnectedComponent.mem_supp_iff _ _).mp hb))
  · intro hx
    have hex : G.connectedComponentMk x = G.connectedComponentMk a.val := hx
    have hk : keep (G.connectedComponentMk x) := hex.symm ▸ a.2
    exact ⟨⟨x, hk⟩, (ConnectedComponent.mem_supp_iff _ _).mpr
      (ConnectedComponent.sound ((inducedKeptComponents_reachable_iff G keep _ a).mpr
        (ConnectedComponent.exact hex))), rfl⟩

end
end TiltedIsing.Impl.Interface
