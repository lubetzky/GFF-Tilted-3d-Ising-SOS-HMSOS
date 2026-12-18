-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

-- Keep Mathlib.Algebra.Module.Defs first to preserve the elaborated body.
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import TiltedIsing.External.Defs.GMT17NativeFermiPhase
public import TiltedIsing.External.Defs.GMT17NativeFermiPrefactor
public import TiltedIsing.External.Defs.GMT17NativePlaneField
public import TiltedIsing.External.Defs.GMT17NativePlaneFieldAt
public import TiltedIsing.External.Defs.GMT17NativePosition

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The four relative Majorana components of the bare field of
(2.22), p. 15, and (6.5), pp. 46–47, including the Fermi phases at
this endpoint. -/
noncomputable def bareFieldAt (x : Position) : PlaneField :=
  ∑ c : Fin 4, (fermiPrefactor c * fermiPhase c x) • planeFieldAt (x, c)

end TiltedIsing.Impl.Reference.GMT17Printed
