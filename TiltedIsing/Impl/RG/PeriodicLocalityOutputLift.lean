-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityOutputChart

/-! # Identification of the finite lifted output pattern

See the proof of Lemma 4.10 [`lem:periodic-locality`]. Every selected quotient lozenge has a face representative
in the same centroid ball, and the reference matching makes it unique.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance outputLiftTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The projected centroid of either endpoint of a selected actual tile
belongs to the closed region of the output pattern. -/
theorem selectedTile_centroid_mem_region {n Θ₁ Θ₂ : ℕ+}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (e : HexVertex × HexVertex)
    (he : honeycomb.Adj e.1 e.2) (hP : projectPeriodicTile n Θ₁ Θ₂ e ∈ P)
    (v : HexVertex) (hv : v = e.1 ∨ v = e.2) :
    flatTorusProjection n Θ₁ Θ₂ (triangleCenter v) ∈
      torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _) := by
  classical
  letI : DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
    geometryPeriodicTilesQuotientDecidableEq
  refine ⟨e.1,e.2,he,?_,triangleCenter v,?_,rfl⟩
  · exact Finset.mem_image.mpr ⟨_,hP,periodicTileEdge_project n Θ₁ Θ₂ e he⟩
  · rcases hv with rfl | rfl
    · exact Or.inl (triangleCenter_mem_region _)
    · exact Or.inr (triangleCenter_mem_region _)

/-- Centroids commute with every lattice translation. -/
theorem triangleCenter_translateHex (v : HexVertex) (p : HexCoord) :
    triangleCenter (translateHex p v) = triangleCenter v + realHex p := by
  ext <;> simp [triangleCenter,translateHex,latticePoint,realHex] <;> ring

/-- The output lift projects onto the entire original pattern. This
constructs the finite planar representative, rather than assuming it. -/
theorem physicalOutputLift_image {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hP : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (center : DiagonalPoint) (D : ℝ)
    (hdiam : HasFlatDiameter n Θ₁ Θ₂
      (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) D)
    (hcenter : flatTorusProjection n Θ₁ Θ₂ center ∈
      torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) :
    (physicalOutputLift φ P center (D+1)).image (projectPeriodicTile n Θ₁ Θ₂) = P := by
  classical
  apply Finset.Subset.antisymm
  · intro t ht
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ht
    exact ((mem_physicalOutputLift φ P center (D+1) e).mp he).2.2.2
  · intro t ht
    obtain ⟨e,⟨q,rfl⟩,he⟩ := hP ht
    have hqP : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) ∈ P := he.symm ▸ ht
    have hreg := selectedTile_centroid_mem_region P _ (plaquetteEdge_adj q.val.1 q.val.2)
      hqP _ (Or.inl rfl)
    obtain ⟨p,hp,hpd⟩ := flatWithin_representative n Θ₁ Θ₂ center (hdiam _ hreg _ hcenter)
    obtain ⟨v,⟨a,ha⟩,hva⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hp
    let γ := physicalPeriods n Θ₁ Θ₂ a
    let r := φ.translateFace γ ⟨a,rfl⟩ q
    have hr : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin r) =
        projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) := by
      apply (φ.projectFace_eq_iff r q).mpr
      exact ⟨γ,⟨a,rfl⟩,rfl,rfl⟩
    have hc : triangleCenter (surfacePlaquetteEdge φ.spin r).1 = p := by
      change triangleCenter (plaquetteEdge (q.val.1+γ) q.val.2).1 = p
      rw [plaquetteEdge_translate,triangleCenter_translateHex]
      change triangleCenter (surfacePlaquetteEdge φ.spin q).1 +
        realHex (diagonalPeriods n Θ₁ Θ₂ a) = p
      change diagonalPeriods n Θ₁ Θ₂ a = v at ha
      change realHex v = p-triangleCenter (surfacePlaquetteEdge φ.spin q).1 at hva
      rw [ha,hva]
      abel
    have h₁ : periodDistance true (triangleCenter (surfacePlaquetteEdge φ.spin r).1) center ≤ D := by
      rwa [hc]
    have h₂ : periodDistance true (triangleCenter (surfacePlaquetteEdge φ.spin r).2) center ≤ D+1 := by
      have hstep := honeycomb_triangleCenter_step (plaquetteEdge_adj r.val.1 r.val.2)
      have htri := periodDistance_diagonal_triangle
        (triangleCenter (surfacePlaquetteEdge φ.spin r).2)
        (triangleCenter (surfacePlaquetteEdge φ.spin r).1) center
      change periodDistance true (triangleCenter (surfacePlaquetteEdge φ.spin r).2)
        (triangleCenter (surfacePlaquetteEdge φ.spin r).1) ≤ 1 at hstep
      linarith
    refine Finset.mem_image.mpr ⟨surfacePlaquetteEdge φ.spin r,?_,hr.trans he⟩
    exact (mem_physicalOutputLift φ P center (D+1) _).mpr
      ⟨by linarith,h₂,⟨r,rfl⟩,hr ▸ hqP⟩

/-- The constructed lift has exactly the source pattern's number of tiles
when the ball is embedded. -/
theorem physicalOutputLift_card {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hP : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (center : DiagonalPoint) (D : ℝ) (hr : 6*(D+1) < (n : ℕ))
    (hdiam : HasFlatDiameter n Θ₁ Θ₂
      (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) D)
    (hcenter : flatTorusProjection n Θ₁ Θ₂ center ∈
      torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) :
    (physicalOutputLift φ P center (D+1)).card = P.card := by
  calc
    _ = ((physicalOutputLift φ P center (D+1)).image
        (projectPeriodicTile n Θ₁ Θ₂)).card :=
      (Finset.card_image_iff.mpr
        (physicalOutputLift_projection_injective φ P center (D+1) hr)).symm
    _ = _ := congrArg Finset.card (physicalOutputLift_image φ P hP center D hdiam hcenter)

end
end TiltedIsing.Impl.RG

