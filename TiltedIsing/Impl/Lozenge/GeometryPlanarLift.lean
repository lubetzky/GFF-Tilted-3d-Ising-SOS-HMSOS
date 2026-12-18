-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryActivityEquivalence
public import TiltedIsing.Impl.Lozenge.TorusLift

/-!
# Lifts over a common planar pattern

Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]: the lifted face above a projected tile is determined
up to the diagonal kernel. Adjacent projected triangles share the
midpoint of their common side, so uniqueness of projection on a
monotone boundary propagates that kernel displacement.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The actual reference plaquette above a tile (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). -/
def PlanarFootprintReference.face (φ : PlanarFootprintReference)
    (e : φ.tiling) : SurfacePlaquette φ.spin :=
  Classical.choose e.property

theorem PlanarFootprintReference.face_edge (φ : PlanarFootprintReference)
    (e : φ.tiling) :
    plaquetteEdge (φ.face e).val.1 (φ.face e).val.2 = e.val :=
  Classical.choose_spec e.property

/-- A face point with prescribed diagonal chart coordinates. It is
used only with a point in the projected rhombus, proved below. -/
def planarFacePoint (c : Cube) (i : Fin 3) (t : DiagonalPoint) : Fin 3 → ℝ :=
  let z := if i = 0 then (c.1 : ℝ) + 1/2 - t.1
    else if i = 1 then (c.2.1 : ℝ) + 1/2 - t.2 else (c.2.2 : ℝ) + 1/2
  ![t.1 + z, t.2 + z, z]

theorem planarFacePoint_coordinates (c : Cube) (i : Fin 3) (t : DiagonalPoint) :
    diagonalCoordinates (planarFacePoint c i t) = t := by
  ext <;> simp [diagonalCoordinates, planarFacePoint]

/-- Midpoint of the side of triangle v facing its orientation-j
neighbor, in the triangular chart (§2 [`sec:tetris`]). -/
def triangleSideMidpoint (v : HexVertex) (j : Fin 3) : DiagonalPoint :=
  latticePoint v.1 + if v.2 then
    ![((1/2 : ℝ), 0), (1, 1/2), (1/2, 1/2)] j
  else ![((1/2 : ℝ), 1), (0, 1/2), (1/2, 1/2)] j

theorem triangleSideMidpoint_neighbor (v : HexVertex) (j : Fin 3) :
    triangleSideMidpoint (lozengeNeighbor v j) j = triangleSideMidpoint v j := by
  rcases v with ⟨p, b⟩
  cases b <;> fin_cases j <;> ext <;>
    simp [triangleSideMidpoint, lozengeNeighbor, honeycombNeighborCoord,
      honeycombWhiteNeighborCoord, latticePoint, blackVertex, whiteVertex] <;> push_cast <;> ring

/-- Every side midpoint of either constituent triangle lifts onto
its tile's actual cube face. This is a finite coordinate calculation. -/
theorem planarFacePoint_on_side (c : Cube) (i j : Fin 3) (b : Bool) :
    OnCubeFace c i (planarFacePoint c i
      (triangleSideMidpoint (if b then (plaquetteEdge c i).1 else (plaquetteEdge c i).2) j)) := by
  cases b <;> fin_cases i <;> fin_cases j
  all_goals
    constructor
    · norm_num [OnCubeFace, planarFacePoint, triangleSideMidpoint, plaquetteEdge,
        blackVertex, whiteVertex, latticePoint, diagProj, cubeCoord] <;> ring
    · intro k hk
      fin_cases k <;>
        norm_num [OnCubeFace, planarFacePoint, triangleSideMidpoint, plaquetteEdge,
          blackVertex, whiteVertex, latticePoint, diagProj, cubeCoord] at * <;>
        ring_nf <;> norm_num

/-- Projection is injective on a monotone stepped surface. -/
theorem steppedSurface_point_eq_of_coordinates {σ : Cube → Bool} (hσ : Monotone3 σ)
    {x y : Fin 3 → ℝ} (hx : OnSteppedSurface σ x) (hy : OnSteppedSurface σ y)
    (heq : diagonalCoordinates x = diagonalCoordinates y) : x = y := by
  have hnotpos := steppedSurface_not_strictly_above hσ hx hy
  have hnotneg := steppedSurface_not_strictly_above hσ hy hx
  have h0 := congrArg Prod.fst heq
  have h1 := congrArg Prod.snd heq
  change x 0 - x 2 = y 0 - y 2 at h0
  change x 1 - x 2 = y 1 - y 2 at h1
  have hz : x 2 = y 2 := by
    rcases lt_trichotomy (x 2) (y 2) with hlt | he | hgt
    · exfalso
      apply hnotpos
      intro k
      fin_cases k <;> dsimp at * <;> linarith
    · exact he
    · exfalso
      apply hnotneg
      intro k
      fin_cases k <;> dsimp at * <;> linarith
  funext k
  fin_cases k <;> dsimp at * <;> linarith

/-- Two plaquettes with the same projected tile have the same normal
and their bases differ by one integral diagonal shift. -/
theorem plaquetteEdge_eq_kernel (c d : Cube) (i j : Fin 3)
    (he : plaquetteEdge c i = plaquetteEdge d j) :
    i = j ∧ d = c + (d.2.2 - c.2.2, d.2.2 - c.2.2, d.2.2 - c.2.2) := by
  have hi : i = j := by
    have ho := congrArg (fun e : HexVertex × HexVertex => edgeOrientation e.1 e.2) he
    simpa only [plaquetteEdge_orientation] using ho
  subst j
  refine ⟨rfl, ?_⟩
  have hfst := congrArg (fun e : HexVertex × HexVertex => e.1.1) he
  fin_cases i <;>
    simp [plaquetteEdge, blackVertex, diagProj, Prod.ext_iff] at hfst ⊢ <;> omega

/-- Kernel displacements act by the same shift on all points of the
face, irrespective of which side midpoint is being used. -/
theorem planarFacePoint_kernel (c d : Cube) (i j : Fin 3)
    (he : plaquetteEdge c i = plaquetteEdge d j) (t : DiagonalPoint) (k : Fin 3) :
    planarFacePoint d j t k = planarFacePoint c i t k + (d.2.2 - c.2.2 : ℤ) := by
  obtain ⟨rfl, hd⟩ := plaquetteEdge_eq_kernel c d i j he
  have h0 := congrArg Prod.fst hd
  have h1 := congrArg (fun c : Cube => c.2.1) hd
  have h0r : (d.1 : ℝ) = c.1 + ((d.2.2 - c.2.2 : ℤ) : ℝ) := by exact_mod_cast h0
  have h1r : (d.2.1 : ℝ) = c.2.1 + ((d.2.2 - c.2.2 : ℤ) : ℝ) := by exact_mod_cast h1
  fin_cases i <;> fin_cases k <;>
    simp [planarFacePoint, h0r, h1r] <;> push_cast <;> ring

end
end TiltedIsing.Impl.Lozenge
