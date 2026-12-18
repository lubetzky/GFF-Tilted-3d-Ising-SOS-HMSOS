-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Complex.Basic
public import TiltedIsing.External.Defs.GMT17NativeFermiPoint
public import TiltedIsing.External.Defs.GMT17NativePosition
public import TiltedIsing.External.Defs.GMT17NativePositionCharacter

@[expose] public section

namespace TiltedIsing.Impl.Reference.TwoBlock
end TiltedIsing.Impl.Reference.TwoBlock

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped BigOperators

/-- The factor exp(+i pγ·x) in (2.22). -/
noncomputable def fermiPhase (γ : Fin 4) (x : Position) : ℂ :=
  positionCharacter (fermiPoint γ) x

end TiltedIsing.Impl.Reference.GMT17Native
