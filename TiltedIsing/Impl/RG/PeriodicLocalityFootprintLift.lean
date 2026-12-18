-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityCoverLift
public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarFootprint

/-! # The actual footprint is the projection of its finite planar lift

See the proof of Lemma 4.10 [`lem:periodic-locality`]. Complete faces, rather than column cardinalities, are
transported. The sorting rotation is the existing physical rotation.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance footprintLiftSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- A physical surface face in the planar sorting coordinates, the proof of Lemma 4.10 [`lem:periodic-locality`].
This is the inverse of the `sortFace` coordinate change. -/
def periodicPlanarFace {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (q : SurfacePlaquette φ.spin) :
    SurfacePlaquette φ.sortSpin :=
  ⟨(footprintUnsortCube q.val.1,footprintUnsortAxis q.val.2),by
    rcases q with ⟨⟨c,j⟩,hq⟩
    fin_cases j <;>
      simpa [IsSurfacePlaquette,footprintUnsortCube,footprintUnsortAxis,
        PeriodicFootprintReference.sortSpin,footprintSortCube,TiltedIsing.unitVec,
        Prod.add_def] using hq⟩

@[simp] theorem sortFace_periodicPlanarFace {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (q : SurfacePlaquette φ.spin) :
    φ.sortFace (periodicPlanarFace φ q) = q := by
  apply Subtype.ext
  rcases q with ⟨⟨c,j⟩,hq⟩
  fin_cases j <;> rfl

/-- A reference face can be read over any specified lift of its column,
without changing its quotient tile, the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
theorem periodicFace_over_column {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (q : SurfacePlaquette φ.spin)
    (x : Square)
    (hx : (QuotientAddGroup.mk (transverseProjection q.val.1) :
      TransverseTorus n Θ₁ Θ₂) = QuotientAddGroup.mk x) :
    ∃ r : SurfacePlaquette φ.spin, transverseProjection r.val.1 = x ∧
      r.val.2 = q.val.2 ∧
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin r) =
        projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) := by
  obtain ⟨p,hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hx
  let γ := physicalPeriods n Θ₁ Θ₂ p
  have hγ : γ ∈ physicalLattice n Θ₁ Θ₂ := ⟨p,rfl⟩
  let r := φ.translateFace (-γ) ((physicalLattice n Θ₁ Θ₂).neg_mem hγ) q
  refine ⟨r,?_,rfl,?_⟩
  · change transverseProjection (q.val.1 + -γ) = x
    rw [map_add,map_neg]
    change transverseProjection q.val.1 - transversePeriods n Θ₁ Θ₂ p = x
    rw [hp]
    abel
  · apply (φ.projectFace_eq_iff r q).mpr
    exact ⟨-γ,(physicalLattice n Θ₁ Θ₂).neg_mem hγ,rfl,rfl⟩

/-- Within the lift of the neighborhood, every selected quotient wall is
a complete planar wall; its neighboring endpoint cannot come from a
different period translate (the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
theorem planarFace_mem_footprint_of_periodic {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (S : Finset Square)
    (hN : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (footprintStackNeighborhood S))
    (q : SurfacePlaquette φ.spin)
    (hx : transverseProjection q.val.1 ∈ footprintStackNeighborhood S)
    (hq : q ∈ periodicFootprintFaces φ (S.image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂)))) :
    periodicPlanarFace φ q ∈ footprintPlaquettes φ.sortSpin (nbhd2 (S : Set Square)) := by
  have hmem : ∀ d : Fin 2,
      (QuotientAddGroup.mk (sortingNeighbor (transverseProjection q.val.1) d) :
        TransverseTorus n Θ₁ Θ₂) ∈ periodicFootprintNeighborhood n Θ₁ Θ₂
          (S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) →
      sortingNeighbor (transverseProjection q.val.1) d ∈ footprintStackNeighborhood S := by
    intro d hd
    apply (footprintWallActive_image_iff _ hN _ hx d).mp
    rw [footprintWallActive_quotient,← QuotientAddGroup.mk_add]
    rwa [periodicFootprintNeighborhood_image] at hd
  have hx' : transverseProjection q.val.1 ∈ nbhd2 (S : Set Square) := by
    rwa [← footprintStackNeighborhood_coe]
  rcases q with ⟨⟨c,j⟩,hs⟩
  fin_cases j
  · exact hx'
  · exact ⟨hx',by simpa [periodicPlanarFace,footprintUnsortCube,
      footprintUnsortAxis,sortingNeighbor,transverseProjection,squareOfCube,Prod.add_def]
      using (show sortingNeighbor (transverseProjection c) 0 ∈ nbhd2 (S : Set Square) from
        by rw [← footprintStackNeighborhood_coe]; exact hmem 0 hq.2)⟩
  · exact ⟨hx',by simpa [periodicPlanarFace,footprintUnsortCube,
      footprintUnsortAxis,sortingNeighbor,transverseProjection,squareOfCube,Prod.add_def]
      using (show sortingNeighbor (transverseProjection c) 1 ∈ nbhd2 (S : Set Square) from
        by rw [← footprintStackNeighborhood_coe]; exact hmem 1 hq.2)⟩

/-- Equality of the actual periodic footprint and the projection of the
actual planar footprint faces after the physical sorting rotation,
the proof of Lemma 4.10 [`lem:periodic-locality`]. No replacement footprint or cardinality model is used. -/
theorem periodicFootprintTiles_eq_planar_image {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (S : Finset Square)
    (hN : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (footprintStackNeighborhood S)) :
    periodicFootprintTiles φ (S.image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂))) =
    (fun q : SurfacePlaquette φ.sortSpin => projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin (φ.sortFace q))) ''
        footprintPlaquettes φ.sortSpin (nbhd2 (S : Set Square)) := by
  classical
  apply Set.Subset.antisymm
  · rintro t ⟨q,hq,rfl⟩
    have hx := hq.1
    rw [periodicFootprintNeighborhood_image] at hx
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hx
    obtain ⟨r,hr,hi,ht⟩ := periodicFace_over_column φ q x he.symm
    have hrq : r ∈ periodicFootprintFaces φ (S.image (QuotientAddGroup.mk
        (s := transverseLattice n Θ₁ Θ₂))) :=
      (periodicFootprintFaces_congr φ _ r q (by rw [hr]; exact he) hi).mpr hq
    refine ⟨periodicPlanarFace φ r,planarFace_mem_footprint_of_periodic φ S hN r
      (by rwa [hr]) hrq,?_⟩
    simpa using ht
  · rintro t ⟨q,hq,rfl⟩
    exact ⟨φ.sortFace q,planarFootprintFace_mem_periodic φ S q hq,rfl⟩

end
end TiltedIsing.Impl.RG

