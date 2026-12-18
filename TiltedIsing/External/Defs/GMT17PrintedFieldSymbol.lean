-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TiltedIsing.External.Defs.GMT17NativeLeg
public import TiltedIsing.External.Defs.GMT17NativePlaneField
public import TiltedIsing.External.Defs.GMT17NativePositionCharacter
public import TiltedIsing.External.Defs.GMT17PrintedMomentum

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- Fourier character on one external field factor of (6.64)–(6.65),
p. 61, in the inverse convention of (6.18), p. 49. The endpoint
coefficients already carry the original Fermi phases. -/
noncomputable def fieldSymbol (c : Fin 4) (k : Momentum) : PlaneField →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ fun a : Leg =>
    if a.2 = c then positionCharacter (-k) a.1 else 0

end TiltedIsing.Impl.Reference.GMT17Printed
