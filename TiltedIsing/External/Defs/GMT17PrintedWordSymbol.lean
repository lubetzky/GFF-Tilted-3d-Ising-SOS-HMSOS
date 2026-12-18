-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TiltedIsing.External.Defs.GMT17NativePlaneField
public import TiltedIsing.External.Defs.GMT17PrintedFieldSymbol
public import TiltedIsing.External.Defs.GMT17PrintedMomentum

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The signed ordered exterior coefficient of (6.64)–(6.65), p. 61,
on the relative Fourier characters. -/
noncomputable def wordSymbol {n : ℕ} (F : Fin n → PlaneField)
    (c : Fin n → Fin 4) (k : Fin n → Momentum) : ℂ :=
  (Matrix.of fun i t => fieldSymbol (c t) (k t) (F i)).det

end TiltedIsing.Impl.Reference.GMT17Printed
