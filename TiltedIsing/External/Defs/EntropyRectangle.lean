-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexVertex
public import TiltedIsing.External.Defs.BlackVertex

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge

/-- The black vertices of an `a × b` rectangle of fundamental cells. -/
@[expose] def entropyRectangle (a b : ℕ) : Finset HexVertex :=
  ((Finset.Ico 0 (a : ℤ)).product (Finset.Ico 0 (b : ℤ))).image blackVertex

end TiltedIsing.Impl.Dimers

end
