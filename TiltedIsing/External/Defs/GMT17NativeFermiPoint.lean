-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace TiltedIsing.Impl.Reference.TwoBlock
end TiltedIsing.Impl.Reference.TwoBlock

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped BigOperators

/-- Momentum of each component in (2.21), using Lean labels 0 through 3. -/
noncomputable def fermiPoint (γ : Fin 4) : ℝ × ℝ :=
  ![(0, 0), (Real.pi, 0), (Real.pi, Real.pi), (0, Real.pi)] γ

end TiltedIsing.Impl.Reference.GMT17Native
