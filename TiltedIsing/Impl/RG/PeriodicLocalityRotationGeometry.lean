-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalitySortingRotation

/-! # Euclidean geometry of the physical sorting rotation

§2 [`sec:tetris`]; the proof of Lemma 4.10 [`lem:periodic-locality`]. In the triangular metric the cyclic
coordinate change is an isometry; its action on tile centers and closed
triangles is the action of the already defined honeycomb rotation.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section

/-- The physical cyclic coordinate rotation in the existing diagonal plane. -/
def sortingPlaneRotation : DiagonalPoint →ₗ[ℝ] DiagonalPoint where
  toFun p := (-p.2,p.1-p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' a p := by ext <;> simp <;> ring

/-- The inverse cyclic rotation is its square. -/
theorem sortingPlaneRotation_cube (p : DiagonalPoint) :
    sortingPlaneRotation (sortingPlaneRotation (sortingPlaneRotation p)) = p := by
  ext <;> simp [sortingPlaneRotation] <;> ring

theorem sortingPlaneRotation_injective : Function.Injective sortingPlaneRotation := by
  intro p q h
  have hh := congrArg (fun x => sortingPlaneRotation (sortingPlaneRotation x)) h
  simpa only [sortingPlaneRotation_cube] using hh

/-- Rotation preserves exactly the projected Euclidean squared distance. -/
theorem triangularDistanceSq_sortingRotation (p q : DiagonalPoint) :
    triangularDistanceSq (sortingPlaneRotation p) (sortingPlaneRotation q) =
      triangularDistanceSq p q := by
  simp only [sortingPlaneRotation,LinearMap.coe_mk,AddHom.coe_mk,triangularDistanceSq]
  ring

/-- Triangle centroids rotate with their actual elementary triangles. -/
theorem triangleCenter_sortingRotateHex (v : HexVertex) :
    triangleCenter (sortingRotateHex v) = sortingPlaneRotation (triangleCenter v) := by
  rcases v with ⟨⟨a,b⟩,c⟩
  cases c <;> ext <;>
    simp [triangleCenter,sortingRotateHex,sortingPlaneRotation,latticePoint,Prod.add_def] <;> ring

/-- Actual rhombus centers rotate with their honeycomb edges. -/
theorem lozengeCenter_sortingRotateEdge (e : HexVertex × HexVertex) :
    lozengeCenter (sortingRotateEdge e) = sortingPlaneRotation (lozengeCenter e) := by
  simp only [lozengeCenter,sortingRotateEdge,triangleCenter_sortingRotateHex,
    map_smul,map_add]

/-- The full closed triangle, including its boundary, rotates to the
triangle of the rotated anchor, §2 [`sec:tetris`]. -/
theorem triangleRegion_sortingRotateHex (v : HexVertex) :
    triangleRegion (sortingRotateHex v) = sortingPlaneRotation '' triangleRegion v := by
  rw [triangleRegion,triangleRegion,sortingPlaneRotation.image_convexHull]
  congr 1
  rcases v with ⟨⟨a,b⟩,c⟩
  cases c <;>
    simp only [sortingRotateHex,latticePoint,Bool.false_eq_true,ite_false,ite_true,
      Set.image_insert_eq,Set.image_singleton]
  all_goals
    ext p
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    have h₁ : sortingPlaneRotation ((a,b) : DiagonalPoint) = (-(b : ℝ),(a : ℝ)-b) := rfl
    simp only [sortingPlaneRotation,LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_add,
      Prod.snd_add,Int.cast_sub,Int.cast_neg,Int.cast_one,Prod.mk_add_mk]
    ring_nf
    tauto

/-- Rotation transports the entire closed rhombus. -/
theorem lozengeRegion_sortingRotateEdge (e : HexVertex × HexVertex) :
    lozengeRegion (sortingRotateEdge e) = sortingPlaneRotation '' lozengeRegion e := by
  simp only [lozengeRegion,sortingRotateEdge,triangleRegion_sortingRotateHex,Set.image_union]

end
end TiltedIsing.Impl.RG

