-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ComponentConnectivity

/-! # Replacing a connected face set by connected carriers

§3.2.1 [`sec:sos-histories`]. The adjacent carrier unions may meet by a physical
edge between singleton common faces, rather than by an intersection.
Every finite source walk is replaced by a path inside its carrier union.
-/

public section
namespace TiltedIsing.Impl.Interface
open Set

variable {α β : Type*} (H : SimpleGraph α) (G : SimpleGraph β) (P : α → Set β)

/-- Replace a finite source walk by the union of its carriers, allowing
adjacent singleton carriers as well as overlapping ones. -/
theorem overlapWalkFootprint_connected_of_edgeUnions
    (hP : ∀ a, (G.induce (P a)).Connected)
    (hE : ∀ {a b}, H.Adj a b → (G.induce (P a ∪ P b)).Connected)
    {a b : α} (p : H.Walk a b) :
    (G.induce (overlapWalkFootprint H P p)).Connected := by
  induction p with
  | nil => exact hP _
  | @cons a b c hab p ih =>
    have hpair := hE hab
    obtain ⟨x,hx⟩ := (hP b).nonempty
    have hc := SimpleGraph.induce_union_connected hpair.preconnected ih.preconnected
      (show ((P a ∪ P b) ∩ overlapWalkFootprint H P p).Nonempty from
        ⟨x,Or.inr hx,overlapWalkFootprint_first H P p hx⟩)
    rw [Set.union_assoc,
      Set.union_eq_right.mpr (overlapWalkFootprint_first H P p)] at hc
    exact hc

/-- Connected carrier replacement along a connected source graph. All
paths remain inside the union of the assigned carriers. -/
theorem carrierUnion_connected_of_edgeUnions (hH : H.Connected)
    (hP : ∀ a, (G.induce (P a)).Connected)
    (hE : ∀ {a b}, H.Adj a b → (G.induce (P a ∪ P b)).Connected) :
    (G.induce (⋃ a, P a)).Connected := by
  obtain ⟨a⟩ := hH.nonempty
  obtain ⟨x,hx⟩ := (hP a).nonempty
  apply G.induce_connected_of_patches x (Set.mem_iUnion.mpr ⟨a,hx⟩)
  intro y hy
  obtain ⟨b,hy⟩ := Set.mem_iUnion.mp hy
  let p := (hH.preconnected a b).some
  have hs : overlapWalkFootprint H P p ⊆ ⋃ a, P a := by
    have aux : ∀ {u v} (p : H.Walk u v), overlapWalkFootprint H P p ⊆ ⋃ a, P a := by
      intro u v p
      induction p with
      | nil => exact Set.subset_iUnion P _
      | @cons u v w huv p ih =>
        exact Set.union_subset (fun _ hz => Set.mem_iUnion.mpr ⟨u,hz⟩) ih
    exact aux p
  exact ⟨overlapWalkFootprint H P p, hs,
    overlapWalkFootprint_first H P p hx, overlapWalkFootprint_last H P p hy,
    overlapWalkFootprint_connected_of_edgeUnions H G P hP hE p _ _⟩

end TiltedIsing.Impl.Interface
