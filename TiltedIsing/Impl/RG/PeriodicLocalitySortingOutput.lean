-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityAnchoredChart

/-! # The finite output lift in sorting coordinates

See the proof of Lemma 4.10 [`lem:periodic-locality`]. The physical cyclic coordinate change identifies the
finite output chart with a finite pattern in the existing planar reference.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance sortingOutputTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The physical cyclic coordinate change has order three on triangles. -/
theorem sortingRotateHex_cube (v : HexVertex) :
    sortingRotateHex (sortingRotateHex (sortingRotateHex v)) = v := by
  rcases v with ⟨⟨a,b⟩,c⟩
  cases c <;> ext <;> simp [sortingRotateHex] <;> omega

/-- The same order-three identity on ordered lozenges. -/
theorem sortingRotateEdge_cube (e : HexVertex × HexVertex) :
    sortingRotateEdge (sortingRotateEdge (sortingRotateEdge e)) = e := by
  exact Prod.ext (sortingRotateHex_cube e.1) (sortingRotateHex_cube e.2)

/-- The finite actual output lift in the planar sorting reference. -/
def sortingOutputLift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (center : DiagonalPoint) (D : ℝ) : Finset (HexVertex × HexVertex) :=
  (physicalOutputLift φ P center (D+1)).image
    (fun e => sortingRotateEdge (sortingRotateEdge e))

/-- Exact membership in the finite sorting-coordinate lift. -/
theorem mem_sortingOutputLift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (center : DiagonalPoint) (D : ℝ) (e : HexVertex × HexVertex) :
    e ∈ sortingOutputLift φ P center D ↔
      sortingRotateEdge e ∈ physicalOutputLift φ P center (D+1) := by
  classical
  constructor
  · rintro h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    simpa only [sortingRotateEdge_cube] using hf
  · intro h
    exact Finset.mem_image.mpr ⟨sortingRotateEdge e,h,sortingRotateEdge_cube e⟩

/-- The actual physical reference and the planar sorting reference have
exactly the corresponding reference-face images. -/
theorem sortingRotateEdge_mem_surface {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (e : HexVertex × HexVertex) :
    e ∈ surfacePlaquetteImage φ.sortSpin ↔
      sortingRotateEdge e ∈ surfacePlaquetteImage φ.spin := by
  constructor
  · rintro ⟨q,rfl⟩
    refine ⟨φ.sortFace q,?_⟩
    exact plaquetteEdge_sortingRotate q.val.1 q.val.2
  · rintro ⟨q,hq⟩
    refine ⟨periodicPlanarFace φ q,?_⟩
    apply sortingRotateEdge_injective
    rw [← hq]
    have hh := congrArg (surfacePlaquetteEdge φ.spin) (sortFace_periodicPlanarFace φ q)
    simpa only [surfacePlaquetteEdge,PeriodicFootprintReference.sortFace,
      plaquetteEdge_sortingRotate] using hh

/-- The sorting-coordinate lift is a pattern in the actual planar
reference surface, not merely an arbitrary finite set of edges. -/
theorem sortingOutputLift_subset_tiling {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (center : DiagonalPoint) (D : ℝ) :
    (sortingOutputLift φ P center D : Set _) ⊆ (periodicSortingPlanarReference φ).tiling := by
  intro e he
  apply (sortingRotateEdge_mem_surface φ e).mpr
  exact ((mem_physicalOutputLift φ P center (D+1) _).mp
    ((mem_sortingOutputLift φ P center D e).mp he)).2.2.1

/-- No output lozenges are identified under the actual planar-to-periodic
map used in the coefficient formula. -/
theorem sortingOutputLift_projection_injective {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (center : DiagonalPoint) (D : ℝ) (hr : 6*(D+1) < (n : ℕ)) :
    Set.InjOn (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e))
      (sortingOutputLift φ P center D : Set _) := by
  intro e he f hf hef
  apply sortingRotateEdge_injective
  exact physicalOutputLift_projection_injective φ P center (D+1) hr
    ((mem_sortingOutputLift φ P center D e).mp he)
    ((mem_sortingOutputLift φ P center D f).mp hf) hef

/-- The finite planar sorting lift projects onto the prescribed output. -/
theorem sortingOutputLift_image {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hP : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (center : DiagonalPoint) (D : ℝ)
    (hdiam : HasFlatDiameter n Θ₁ Θ₂
      (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) D)
    (hcenter : flatTorusProjection n Θ₁ Θ₂ center ∈
      torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) :
    (sortingOutputLift φ P center D).image
      (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) = P := by
  classical
  unfold sortingOutputLift
  rw [Finset.image_image]
  calc
    _ = (physicalOutputLift φ P center (D+1)).image
        (projectPeriodicTile n Θ₁ Θ₂) := by
      apply Finset.image_congr
      intro e _
      exact congrArg (projectPeriodicTile n Θ₁ Θ₂) (sortingRotateEdge_cube e)
    _ = _ := physicalOutputLift_image φ P hP center D hdiam hcenter

end
end TiltedIsing.Impl.RG

