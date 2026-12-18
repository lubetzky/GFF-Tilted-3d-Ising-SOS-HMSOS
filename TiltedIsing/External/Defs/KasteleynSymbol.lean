-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.LiquidHoneycombWeights

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Filter
open scoped BigOperators

/-- The symbol of the translation-invariant weighted Kasteleyn operator in §5.1 [`sec:fat-determinant`].
The coordinates are momentum coordinates in `[-π,π]²`. -/
noncomputable def kasteleynSymbol (w : LiquidHoneycombWeights)
    (k : ℝ × ℝ) : ℂ :=
  (w.a : ℂ) + (w.b : ℂ) * Complex.exp (Complex.I * (k.1 : ℂ)) +
    (w.c : ℂ) * Complex.exp (Complex.I * (k.2 : ℂ))

end TiltedIsing.Impl.RG

end
