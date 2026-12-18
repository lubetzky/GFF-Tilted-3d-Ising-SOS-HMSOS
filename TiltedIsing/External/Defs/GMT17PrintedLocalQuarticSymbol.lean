-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import TiltedIsing.External.Defs.GMT17PrintedMomentum

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory
open scoped BigOperators

/-- The ordered exterior coefficient of Fλ = ψ₁ψ₂ψ₃ψ₄ in (6.47),
p. 53. The determinant accounts for every assignment of the packets
to the four Majorana generators. -/
noncomputable def localQuarticSymbol (w : ℝ) (color : Fin 4 → Fin 4)
    (_ : Fin 4 → Momentum) : ℂ :=
  (w : ℂ) * (Matrix.of (fun i t : Fin 4 => if color t = i then (1 : ℂ) else 0)).det

end TiltedIsing.Impl.Reference.GMT17Printed
