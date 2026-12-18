-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Filter
open scoped BigOperators

/-- The momentum square used in the Fourier conventions of §5.1 [`sec:fat-determinant`]. -/
def momentumSquare : Set (ℝ × ℝ) :=
  Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi

end TiltedIsing.Impl.RG

end
