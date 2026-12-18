-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

-- Keep Mathlib.Algebra.Module.Defs first to preserve the elaborated body.
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Basic.Complex.Basic
public import TiltedIsing.External.Defs.GMT17NativeE1
public import TiltedIsing.External.Defs.GMT17NativeE2
public import TiltedIsing.External.Defs.GMT17NativePlaneField
public import TiltedIsing.External.Defs.GMT17NativePlaneFieldAt
public import TiltedIsing.External.Defs.GMT17NativePlaneFieldGradient
public import TiltedIsing.External.Defs.GMT17NativePosition

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native


/-- The zero- and first-order jet removed from the second slot in (6.10).
The displacements are measured from the first slot. -/
noncomputable def planeFieldJet (x y : Position) (γ : Fin 4) : PlaneField :=
  planeFieldAt (x, γ) + ((y - x).1 : ℂ) • planeFieldGradient x e₁ γ +
    ((y - x).2 : ℂ) • planeFieldGradient x e₂ γ

end TiltedIsing.Impl.Reference.GMT17Native
