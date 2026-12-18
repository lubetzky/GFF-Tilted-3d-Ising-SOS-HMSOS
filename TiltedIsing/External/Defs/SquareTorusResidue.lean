-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexCoord

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge

/-- Residue coordinates for the square period lattice of side length `n+3`.
Taking the kernel makes the torus carrier the quotient by the ordinary square lattice. -/
def squareTorusResidue (n : ℕ) : HexCoord →+ ZMod (n + 3) × ZMod (n + 3) where
  toFun p := (p.1, p.2)
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> simp

end TiltedIsing.Impl.Dimers

end
