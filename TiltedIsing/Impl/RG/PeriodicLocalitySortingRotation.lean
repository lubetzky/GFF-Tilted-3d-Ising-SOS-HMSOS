-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityFootprintLift

/-! # Sorting rotation on the honeycomb

See the proof of Lemma 4.10 [`lem:periodic-locality`]. The cyclic physical coordinate change induces the linear
map (a,b) ↦ (-b,a-b) on the diagonal plane. Triangle anchors acquire the
fixed offsets below; the underlying honeycomb carrier is unchanged.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance sortingRotationSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance sortingRotationTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Cyclic physical rotation of a elementary triangle, §2 [`sec:tetris`]; the proof of Lemma 4.10 [`lem:periodic-locality`]. The two offsets are determined by its three real vertices. -/
def sortingRotateHex (v : HexVertex) : HexVertex :=
  ((-v.1.2-1,v.1.1-v.1.2-(if v.2 then 0 else 1)),v.2)

/-- The rotation is injective on the entire vertex carrier. -/
theorem sortingRotateHex_injective : Function.Injective sortingRotateHex := by
  rintro ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩ h
  have hc := congrArg Prod.snd h
  change c = f at hc
  subst f
  have h₁ := congrArg (fun v : HexVertex => v.1.1) h
  have h₂ := congrArg (fun v : HexVertex => v.1.2) h
  simp only [sortingRotateHex] at h₁ h₂
  have hb : b = e := by omega
  have ha : a = d := by omega
  subst d
  subst e
  rfl

/-- Rotation of an ordered lozenge. -/
def sortingRotateEdge (e : HexVertex × HexVertex) : HexVertex × HexVertex :=
  (sortingRotateHex e.1,sortingRotateHex e.2)

theorem sortingRotateEdge_injective : Function.Injective sortingRotateEdge := by
  intro e f h
  exact Prod.ext (sortingRotateHex_injective (congrArg Prod.fst h))
    (sortingRotateHex_injective (congrArg Prod.snd h))

/-- Rotating the physical face rotates exactly its existing lozenge,
with the original black/white endpoint order, the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
theorem plaquetteEdge_sortingRotate (c : Cube) (i : Fin 3) :
    plaquetteEdge (footprintSortCube c) (footprintSortAxis i) =
      sortingRotateEdge (plaquetteEdge c i) := by
  fin_cases i <;> ext <;>
    simp [plaquetteEdge,footprintSortCube,footprintSortAxis,sortingRotateEdge,
      sortingRotateHex,blackVertex,whiteVertex,diagProj,Prod.sub_def] <;> ring

/-- Exact finite-pattern identification of the actual periodic footprint
with the rotated planar stack footprint, the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
theorem periodicFootprintPattern_eq_rotated_image {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (S : Finset Square)
    (hN : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (footprintStackNeighborhood S)) :
    periodicFootprintPattern φ (S.image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂))) =
    (footprintStackPattern φ.sortSpin S).image
      (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) := by
  classical
  apply Finset.coe_injective
  rw [periodicFootprintPattern_coe,periodicFootprintTiles_eq_planar_image φ S hN,
    Finset.coe_image,footprintStackPattern_coe φ.sortSpin φ.sortSpin_graph]
  ext t
  constructor
  · rintro ⟨q,hq,rfl⟩
    refine ⟨surfacePlaquetteEdge φ.sortSpin q,⟨q,hq,rfl⟩,?_⟩
    exact congrArg (projectPeriodicTile n Θ₁ Θ₂) (plaquetteEdge_sortingRotate q.val.1 q.val.2).symm
  · rintro ⟨e,⟨q,hq,rfl⟩,rfl⟩
    refine ⟨q,hq,?_⟩
    exact congrArg (projectPeriodicTile n Θ₁ Θ₂) (plaquetteEdge_sortingRotate q.val.1 q.val.2)

/-- Projecting reference faces whose columns lie in an embedded chart is
injective. Physical-period uniqueness prevents different wall levels from
being identified even when their transverse columns coincide. -/
theorem projectFace_injective_on_columnChart {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (N : Finset Square)
    (hN : Set.InjOn (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))
      (N : Set Square)) :
    Set.InjOn (fun q : SurfacePlaquette φ.spin => projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin q)) {q | transverseProjection q.val.1 ∈ N} := by
  intro q hq r hr he
  obtain ⟨γ,hγ,hc,hi⟩ := (φ.projectFace_eq_iff q r).mp he
  have htrans : transverseProjection q.val.1 = transverseProjection r.val.1 := by
    apply hN hq hr
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    have hg : transverseProjection γ ∈ transverseLattice n Θ₁ Θ₂ := by
      obtain ⟨p,rfl⟩ := hγ
      exact ⟨p,rfl⟩
    simpa only [hc,map_add,add_sub_cancel_left] using hg
  have hz : transverseProjection γ = 0 := by
    rw [hc,map_add] at htrans
    exact add_eq_left.mp htrans
  have hzero := physicalPeriod_eq_zero_of_transverse n Θ₁ Θ₂ hγ hz
  apply Subtype.ext
  exact Prod.ext (by simpa only [hzero,add_zero] using hc) hi

/-- The exact number of footprint tiles is preserved by the chart and
sorting rotation, so the actual good/bad size test transports (the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
theorem periodicFootprintPattern_card_eq_planar {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (S : Finset Square)
    (hN : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (footprintStackNeighborhood S)) :
    (periodicFootprintPattern φ (S.image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂)))).card =
        (footprintStackPattern φ.sortSpin S).card := by
  classical
  rw [periodicFootprintPattern_eq_rotated_image φ S hN]
  apply Finset.card_image_iff.mpr
  intro e he f hf hef
  have hp := footprintStackPattern_coe φ.sortSpin φ.sortSpin_graph S
  have he' : e ∈ footprintTileSet φ.sortSpin (nbhd2 (S : Set Square)) := by
    rw [← hp]; exact he
  have hf' : f ∈ footprintTileSet φ.sortSpin (nbhd2 (S : Set Square)) := by
    rw [← hp]; exact hf
  obtain ⟨q,hq,rfl⟩ := he'
  obtain ⟨r,hr,rfl⟩ := hf'
  have heq : φ.sortFace q = φ.sortFace r := by
    apply projectFace_injective_on_columnChart φ _ (fun _ hx _ hy he => hN (support_mem_nbhd1 _ hx) (support_mem_nbhd1 _ hy) he)
    · have hx : squareOfCube q.val.1 ∈ nbhd2 (S : Set Square) := by
        rcases q with ⟨⟨c,i⟩,hs⟩
        fin_cases i
        · exact hq.1
        · exact hq.1
        · exact hq
      change squareOfCube q.val.1 ∈ footprintStackNeighborhood S
      simpa only [← footprintStackNeighborhood_coe,Finset.mem_coe] using hx
    · have hx : squareOfCube r.val.1 ∈ nbhd2 (S : Set Square) := by
        rcases r with ⟨⟨c,i⟩,hs⟩
        fin_cases i
        · exact hr.1
        · exact hr.1
        · exact hr
      change squareOfCube r.val.1 ∈ footprintStackNeighborhood S
      simpa only [← footprintStackNeighborhood_coe,Finset.mem_coe] using hx
    · simpa only [surfacePlaquetteEdge,PeriodicFootprintReference.sortFace,
        plaquetteEdge_sortingRotate] using hef
  apply sortingRotateEdge_injective
  simpa only [surfacePlaquetteEdge,PeriodicFootprintReference.sortFace,
    plaquetteEdge_sortingRotate] using congrArg (surfacePlaquetteEdge φ.spin) heq

end
end TiltedIsing.Impl.RG

