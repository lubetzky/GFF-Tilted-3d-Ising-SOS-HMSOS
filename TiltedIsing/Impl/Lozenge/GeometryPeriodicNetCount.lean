-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicNetDiameter
public import TiltedIsing.Impl.Combinatorics.ConnectedSets

/-!
# Rooted net-cell animals

The shape-counting part of the encoding in the proof of Lemma 3.9 [`lem:periodic-unions`]. The graph is the intersection graph of the actual closed
Voronoi cells. It has uniformly bounded degree despite the lack of a grid.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric SimpleGraph TiltedIsing.Impl.Combinatorics

/-- The actual finite net-cell adjacency graph used in the proof of Lemma 3.9 [`lem:periodic-unions`]. -/
def FlatTorusNet.graph {n Θ₁ Θ₂ : ℕ+} {l : ℝ} (N : FlatTorusNet n Θ₁ Θ₂ l) :
    SimpleGraph N.centers := closedCellGraph (fun c => N.cell c.val)

/-- Every neighbor injects into the at-most-49 adjacent centers already
obtained by Euclidean packing. -/
theorem FlatTorusNet.graph_neighbor_bound {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 0 < l) (c : N.centers) :
    (N.graph.neighborSet c).Finite ∧ (N.graph.neighborSet c).ncard ≤ 49 := by
  classical
  refine ⟨Set.toFinite _, ?_⟩
  let f : N.graph.neighborSet c → N.adjacentCenters c.val := fun d =>
    ⟨d.val.val, Finset.mem_filter.mpr ⟨d.val.property, by
      have h : c ≠ d.val ∧ (N.cell c.val ∩ N.cell d.val.val).Nonempty := d.property
      exact ⟨fun he => h.1 (Subtype.ext he.symm), h.2⟩⟩⟩
  have hf : Function.Injective f := by
    intro d e h
    have hv := congrArg (fun z : N.adjacentCenters c.val => z.val) h
    change d.val.val = e.val.val at hv
    apply Subtype.ext
    apply Subtype.ext
    exact hv
  have hc := Fintype.card_le_of_injective f hf
  have hcard : (N.graph.neighborSet c).ncard ≤ (N.adjacentCenters c.val).card := by
    simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card, Fintype.card_coe] using hc
  exact hcard.trans (N.adjacentCenters_card_le hl c.val)

/-- Rooted cell animals have a uniform count independent of the torus, the
net and the scale. This counts actual graph shapes, not an assumed code set. -/
theorem FlatTorusNet.rootedAnimal_count {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 0 < l) (c : N.centers) (m : ℕ) :
    (rootedConnectedVertexSets N.graph c m).ncard ≤ 49 ^ (2 * (m - 1)) :=
  rootedConnectedSetCount N.graph 49 (N.graph_neighbor_bound hl) c m

/-- The geometric clauses of the source net construction, with absolute
constants, on the existing diagonal quotient. This helper intentionally does
not assert the remaining seven-support/fine-information encoding clause of
`lem:periodic-unions#net-encoding`. -/
theorem periodicNet_geometry :
    ∃ a : ℝ, 0 < a ∧ ∀ (n Θ₁ Θ₂ : ℕ+) (l : ℝ),
      0 < l → l ≤ flatTorusSystole n Θ₁ Θ₂ →
      ∃ N : FlatTorusNet n Θ₁ Θ₂ l,
        (∀ c ∈ N.centers,
          ENNReal.ofReal (a * l ^ 2) ≤ flatTorusArea n Θ₁ Θ₂ (N.cell c)) ∧
        (∀ c x y, x ∈ N.cell c → y ∈ N.cell c →
          flatTorusDist n Θ₁ Θ₂ x y ≤ 2 * l) ∧
        (∀ c, (N.adjacentCenters c).card ≤ 49) ∧
        (∀ (c : N.centers) (m : ℕ),
          (rootedConnectedVertexSets N.graph c m).ncard ≤ 49 ^ (2 * (m - 1))) := by
  refine ⟨periodicNetAreaConstant, periodicNetAreaConstant_pos, ?_⟩
  intro n Θ₁ Θ₂ l hl hsys
  obtain ⟨N⟩ := exists_flatTorusNet n Θ₁ Θ₂ hl
  exact ⟨N, N.cell_area_lower_real hl.le hsys, N.cell_dist_le,
    N.adjacentCenters_card_le hl, N.rootedAnimal_count hl⟩

end TiltedIsing.Impl.Lozenge
