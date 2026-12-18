-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Finsupp.SMul
public import TiltedIsing.External.Defs.GMT17NativeLeg

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native


/-- Finite linear combinations of physical Majorana field occurrences. -/
abbrev PlaneField := Leg →₀ ℂ

end TiltedIsing.Impl.Reference.GMT17Native
