-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.SquareHoneycombPeriod
public import TiltedIsing.External.Defs.SquareTorusResidue
public import TiltedIsing.External.Defs.HexCoord

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge

/-- The quotient carrier is finite, via the first isomorphism theorem into the finite residue
torus. -/
@[instance] noncomputable def squareHoneycombTorusFintype (n : ℕ) :
    Fintype (HexCoord ⧸ squareHoneycombPeriod n) := by
  classical
  letI : Fintype (squareTorusResidue n).range := Fintype.ofFinite _
  exact Fintype.ofEquiv (squareTorusResidue n).range
    (QuotientAddGroup.quotientKerEquivRange (squareTorusResidue n)).symm

end TiltedIsing.Impl.Dimers

end
