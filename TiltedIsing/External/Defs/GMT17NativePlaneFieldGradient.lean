-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

-- Keep Mathlib.Algebra.Module.Defs first to preserve the elaborated body.
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Basic.Complex.Basic
public import TiltedIsing.External.Defs.GMT17NativePlaneField
public import TiltedIsing.External.Defs.GMT17NativePlaneFieldDifference
public import TiltedIsing.External.Defs.GMT17NativePosition

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native


/-- The symmetric single-field gradient from (6.10). -/
noncomputable def planeFieldGradient (x e : Position) (γ : Fin 4) : PlaneField :=
  (1 / 2 : ℂ) • planeFieldDifference (x + e) (x - e) γ

end TiltedIsing.Impl.Reference.GMT17Native
