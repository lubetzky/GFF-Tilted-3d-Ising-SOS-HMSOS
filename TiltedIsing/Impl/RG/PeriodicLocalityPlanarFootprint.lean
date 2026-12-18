-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarNeighborhood
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicBudgetFootprint

/-! # Complete footprint faces in an embedded chart

See the proof of Lemma 4.10 [`lem:periodic-locality`]: dot membership and both endpoints of every complete
wall use the same radius-two neighborhood in the cover and quotient.
The existing coordinate rotation `sortFace` is used throughout.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance planarFootprintTransverseEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- All actual planar footprint faces project into the corresponding
periodic footprint. No injectivity premise is needed in this direction. -/
theorem planarFootprintFace_mem_periodic {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (S : Finset Square)
    (q : SurfacePlaquette φ.sortSpin)
    (hq : q ∈ footprintPlaquettes φ.sortSpin (nbhd2 (S : Set Square))) :
    φ.sortFace q ∈ periodicFootprintFaces φ
      (S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) := by
  have hmem (x : Square) (hx : x ∈ nbhd2 (S : Set Square)) :
      QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂
        (S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) := by
    rw [periodicFootprintNeighborhood_image]
    exact Finset.mem_image.mpr ⟨x, by simpa only [← footprintStackNeighborhood_coe, Finset.mem_coe] using hx, rfl⟩
  rcases q with ⟨⟨c,j⟩,hs⟩
  fin_cases j
  · obtain ⟨ha,hb⟩ := hq
    exact ⟨hmem _ ha, by
      simpa [sortingNeighbor, PeriodicFootprintReference.sortFace, footprintSortAxis,
        footprintSortCube, transverseProjection, squareOfCube, Prod.add_def] using hmem _ hb⟩
  · obtain ⟨ha,hb⟩ := hq
    exact ⟨hmem _ ha, by
      simpa [sortingNeighbor, PeriodicFootprintReference.sortFace, footprintSortAxis,
        footprintSortCube, transverseProjection, squareOfCube, Prod.add_def] using hmem _ hb⟩
  · exact ⟨hmem _ hq, trivial⟩

/-- In a common local chart, both complete-wall endpoint tests and the dot
test are equivalent in the plane and on the torus. -/
theorem planarFootprintFace_mem_periodic_iff_of_chart {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (U S : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (hS : footprintStackNeighborhood S ⊆ U)
    (q : SurfacePlaquette φ.sortSpin)
    (hq : q ∈ footprintPlaquettes φ.sortSpin (nbhd1 (U : Set Square))) :
    φ.sortFace q ∈ periodicFootprintFaces φ
      (S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) ↔
    q ∈ footprintPlaquettes φ.sortSpin (nbhd2 (S : Set Square)) := by
  have hmem (x : Square) (hx : x ∈ nbhd1 (U : Set Square)) :
      QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂
        (S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) ↔
      x ∈ nbhd2 (S : Set Square) := by
    rw [periodicFootprintNeighborhood_image]
    constructor
    · intro hm
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hm
      have hxy := hU (support_mem_nbhd1 U (hS hy)) hx he
      rw [← hxy, ← footprintStackNeighborhood_coe]
      exact hy
    · intro hm
      exact Finset.mem_image.mpr ⟨x,
        by simpa only [← footprintStackNeighborhood_coe, Finset.mem_coe] using hm, rfl⟩
  rcases q with ⟨⟨c,j⟩,hs⟩
  let N := periodicFootprintNeighborhood n Θ₁ Θ₂
    (S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)))
  fin_cases j
  · obtain ⟨ha,hb⟩ := hq
    change (QuotientAddGroup.mk (c.1,c.2.1) ∈ N ∧
      QuotientAddGroup.mk (c.1+1,c.2.1+0) ∈ N) ↔
      (c.1,c.2.1) ∈ nbhd2 (S : Set Square) ∧
        (c.1+1,c.2.1) ∈ nbhd2 (S : Set Square)
    simpa only [add_zero] using and_congr (hmem (c.1,c.2.1) ha) (hmem (c.1+1,c.2.1) hb)
  · obtain ⟨ha,hb⟩ := hq
    change (QuotientAddGroup.mk (c.1,c.2.1) ∈ N ∧
      QuotientAddGroup.mk (c.1+0,c.2.1+1) ∈ N) ↔
      (c.1,c.2.1) ∈ nbhd2 (S : Set Square) ∧
        (c.1,c.2.1+1) ∈ nbhd2 (S : Set Square)
    simpa only [add_zero] using and_congr (hmem (c.1,c.2.1) ha) (hmem (c.1,c.2.1+1) hb)
  · change (QuotientAddGroup.mk (c.1,c.2.1) ∈ N ∧ True) ↔
      (c.1,c.2.1) ∈ nbhd2 (S : Set Square)
    simpa only [and_true] using hmem (c.1,c.2.1) hq

end
end TiltedIsing.Impl.RG

