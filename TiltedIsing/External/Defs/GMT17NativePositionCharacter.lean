-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Exponential
public import TiltedIsing.External.Defs.GMT17NativePosition

@[expose] public section

namespace TiltedIsing.Impl.Reference.TwoBlock
end TiltedIsing.Impl.Reference.TwoBlock

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped BigOperators

/-- The positive Fourier character used in (2.22) and (6.5). -/
noncomputable def positionCharacter (p : ℝ × ℝ) (x : Position) : ℂ :=
  Complex.exp (((p.1 * (x.1 : ℝ) + p.2 * (x.2 : ℝ) : ℝ) : ℂ) * Complex.I)

end TiltedIsing.Impl.Reference.GMT17Native
