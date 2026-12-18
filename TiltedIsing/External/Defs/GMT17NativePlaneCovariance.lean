-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TiltedIsing.External.Defs.GMT17NativeCovarianceLift
public import TiltedIsing.External.Defs.GMT17NativeLeg
public import TiltedIsing.External.Defs.GMT17NativePositionCharacter

@[expose] public section

namespace TiltedIsing.Impl.RG
end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.GMT17NativeShell
end TiltedIsing.Impl.Reference.GMT17NativeShell

namespace TiltedIsing.Impl.Reference.GMT17Native

open GMT17NativeShell TiltedIsing.Impl.RG Filter Set MeasureTheory
open scoped ContDiff Topology

/-- The mass-zero plane line at fixed (h=-j), using the negative
Fourier character and the diagonal of the two Majorana blocks. -/
noncomputable def planeCovariance (j : ℕ) (z : ℂ) (a b : Leg) : ℂ :=
  if a.2 = b.2 then
    ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ *
      ∫ p : ℝ × ℝ, positionCharacter (-p) (a.1 - b.1) * covarianceLift j z a.2 p
  else 0

end TiltedIsing.Impl.Reference.GMT17Native
