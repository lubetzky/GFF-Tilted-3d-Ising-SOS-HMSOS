-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.BaseComponents
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! # Connected unions along the actual overlap graph

§3.2.1 [`sec:sos-histories`]; the proof of Lemma 3.24 [`lem:interface-components`]. This module proves the overlap-union
step independently of the separate geometric connectedness of each
assigned footprint. Conditional helpers are explicitly named `_of_`;
they do not assert completion of either source node.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos

variable {α β : Type*} (H : SimpleGraph α) (P : α → Set β)

/-- The union of the footprints visited by a finite overlap walk
(§3.2.1 [`sec:sos-histories`]; the proof of Lemma 3.24 [`lem:interface-components`]). -/
def overlapWalkFootprint {a b : α} : H.Walk a b → Set β
  | .nil => P a
  | .cons _ p => P a ∪ overlapWalkFootprint p

theorem overlapWalkFootprint_first {a b : α} (p : H.Walk a b) :
    P a ⊆ overlapWalkFootprint H P p := by
  cases p
  · exact Subset.rfl
  · exact Set.subset_union_left

theorem overlapWalkFootprint_last {a b : α} (p : H.Walk a b) :
    P b ⊆ overlapWalkFootprint H P p := by
  induction p with
  | nil => exact Subset.rfl
  | cons _ _ ih => exact ih.trans Set.subset_union_right

/-- A finite overlap walk joins connected assigned patches. -/
theorem overlapWalkFootprint_connected_of_assigned (G : SimpleGraph β)
    (hP : ∀ a, (G.induce (P a)).Connected)
    (hH : ∀ {a b}, H.Adj a b → (P a ∩ P b).Nonempty)
    {a b : α} (p : H.Walk a b) :
    (G.induce (overlapWalkFootprint H P p)).Connected := by
  induction p with
  | nil => exact hP _
  | @cons a b c hab p ih =>
    apply SimpleGraph.induce_union_connected (hP a).preconnected ih.preconnected
    obtain ⟨x, hx, hy⟩ := hH hab
    exact ⟨x, hx, overlapWalkFootprint_first H P p hy⟩

theorem overlapWalkFootprint_subset_component {a b : α} (p : H.Walk a b)
    (C : H.ConnectedComponent) (ha : a ∈ C.supp) :
    overlapWalkFootprint H P p ⊆ ⋃ d ∈ C.supp, P d := by
  induction p with
  | nil => exact fun _ hx => Set.mem_iUnion₂.mpr ⟨_, ha, hx⟩
  | cons hab p ih =>
    exact Set.union_subset (fun _ hx => Set.mem_iUnion₂.mpr ⟨_, ha, hx⟩)
      (ih (C.mem_supp_of_adj_mem_supp ha hab))

/-- Connected assigned patches joined along an overlap component give a
connected union. The walk stays in the actual overlap component. -/
theorem componentFootprint_connected_of_assigned (G : SimpleGraph β)
    (hP : ∀ a, (G.induce (P a)).Connected)
    (hH : ∀ {a b}, H.Adj a b → (P a ∩ P b).Nonempty)
    (C : H.ConnectedComponent) :
    (G.induce (⋃ d ∈ C.supp, P d)).Connected := by
  obtain ⟨a, ha⟩ := C.nonempty_supp
  obtain ⟨x, hx⟩ := (hP a).nonempty
  apply G.induce_connected_of_patches x (Set.mem_iUnion₂.mpr ⟨a, ha, hx⟩)
  intro y hy
  obtain ⟨b, hb, hy⟩ := Set.mem_iUnion₂.mp hy
  let p := (C.reachable_of_mem_supp ha hb).some
  have hx' := overlapWalkFootprint_first H P p hx
  have hy' := overlapWalkFootprint_last H P p hy
  exact ⟨overlapWalkFootprint H P p, overlapWalkFootprint_subset_component H P p C ha,
    hx', hy', overlapWalkFootprint_connected_of_assigned H P G hP hH p _ _⟩

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The overlap-union step for the actual two-stage history. Assigned
geometric connectedness remains a separate dependency. -/
theorem historyFootprint_connected_of_assigned (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (G : SimpleGraph OrientedReferenceFace)
    (hP : ∀ d, (G.induce (historyAssignedFootprint h d)).Connected)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    (G.induce (historyFootprint h C)).Connected :=
  componentFootprint_connected_of_assigned (historyOverlapGraph h)
    (historyAssignedFootprint h) G hP (fun h => h.2) C

/-- The overlap-union step for the actual three-stage interface history.
This applies to its lower components and third-stage physical footprints. -/
theorem interfaceBaseFootprint_connected_of_assigned (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface))
    (G : SimpleGraph OrientedReferenceFace)
    (hP : ∀ d, (G.induce (interfaceBaseAssignedFootprint h F d)).Connected)
    (C : (interfaceBaseOverlapGraph h F).ConnectedComponent) :
    (G.induce (interfaceBaseFootprintComponents h F C).1).Connected :=
  componentFootprint_connected_of_assigned (interfaceBaseOverlapGraph h F)
    (interfaceBaseAssignedFootprint h F) G hP (fun h => h.2) C

end TiltedIsing.Impl.Interface
