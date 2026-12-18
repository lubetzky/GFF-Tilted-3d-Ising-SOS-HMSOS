-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.Projection
public import TiltedIsing.Impl.Tetris.DotArrow

/-!
# Projection of changed cubes to diagonal triangles

This formalizes the convention at §3.3.6 [`sec:interface-perturbed-projected-history`]. A cube's projected
triangle set is the union of the two-triangle projections of its six boundary plaquettes. Sets of
cubes project by union. The carrier records triangles only, so triangle boundaries do not enter
counts. The plaquette projections reuse the `plaquetteEdge` and `HexVertex` carriers.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Lozenge

/-- The bond of one of the six boundary faces of a cube. `side = true` selects the positive
coordinate face and `side = false` the negative face. -/
def cubeBoundaryBond (c : Cube) (face : Fin 3 × Bool) : Bond :=
  (if face.2 then c else c - TiltedIsing.unitVec face.1, face.1)

/-- The two elementary diagonal triangles in the projection of a plaquette. -/
def projectedPlaquetteTriangles (b : Bond) : Finset HexVertex := by
  classical
  let e := plaquetteEdge b.1 b.2
  exact {e.1, e.2}

/-- The elementary diagonal triangles in the projection of a unit cube. -/
def cubeProjectionTriangles (c : Cube) : Finset HexVertex := by
  classical
  exact (Finset.univ : Finset (Fin 3 × Bool)).biUnion fun face =>
    projectedPlaquetteTriangles (cubeBoundaryBond c face)

/-- Projection of an arbitrary set of cubes, defined on its whole carrier as the union of the
projected elementary diagonal triangles of its cubes. -/
def projectCubeSet (C : Set Cube) : Set HexVertex :=
  {v | ∃ c ∈ C, v ∈ cubeProjectionTriangles c}

end TiltedIsing.Impl.Interface

end
