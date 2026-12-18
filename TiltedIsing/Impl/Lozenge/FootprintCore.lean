-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.Projection
public import TiltedIsing.Impl.Tetris.DotArrow
public import TiltedIsing.Impl.Tetris.FirstExit

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open TiltedIsing.Impl.Tetris

/-- A reference footprint face is either a dot in a sorting column or a wall face across a
pair of neighboring sorting columns (Definition 3.1 [`def:footprint`]). -/
def footprintPlaquettes (φ : Cube → Bool) (S : Set Square) :
    Set (SurfacePlaquette φ) :=
  {q | match q.1.2 with
    | 0 => squareOfCube q.1.1 ∈ S ∧
        ((squareOfCube q.1.1).1 + 1, (squareOfCube q.1.1).2) ∈ S
    | 1 => squareOfCube q.1.1 ∈ S ∧
        ((squareOfCube q.1.1).1, (squareOfCube q.1.1).2 + 1) ∈ S
    | 2 => squareOfCube q.1.1 ∈ S}

/-- The projected tiles belonging to a reference footprint patch. -/
def footprintTileSet (φ : Cube → Bool) (S : Set Square) :
    Set (HexVertex × HexVertex) :=
  surfacePlaquetteEdge φ '' footprintPlaquettes φ S

/-- A step in the edge-adjacency graph of a plaquette patch. -/
def PlaquettePatchStep {φ : Cube → Bool} (F : Set (SurfacePlaquette φ))
    (q r : SurfacePlaquette φ) : Prop :=
  q ∈ F ∧ r ∈ F ∧ TiltedIsing.PlaquetteAdj q.1 r.1

/-- Connectedness of a plaquette patch in its actual edge-adjacency graph. -/
def PlaquettePatchConnected {φ : Cube → Bool} (F : Set (SurfacePlaquette φ)) : Prop :=
  ∀ ⦃q r : SurfacePlaquette φ⦄, q ∈ F → r ∈ F →
    Relation.ReflTransGen (PlaquettePatchStep F) q r

end TiltedIsing.Impl.Lozenge

end
