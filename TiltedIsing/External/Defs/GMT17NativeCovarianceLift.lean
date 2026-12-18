-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import TiltedIsing.External.Defs.GMT17NativeCutoffLift
public import TiltedIsing.External.Defs.GMT17NativePlusChirality
public import TiltedIsing.External.Defs.GMT17NativeShellDirac
public import TiltedIsing.External.Defs.GMT17NativeShellLift
public import TiltedIsing.External.Defs.GMT17NativeShellSineMomentum

@[expose] public section

namespace TiltedIsing.Impl.RG
end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.GMT17NativeShell
end TiltedIsing.Impl.Reference.GMT17NativeShell

namespace TiltedIsing.Impl.Reference.GMT17Native

open GMT17NativeShell TiltedIsing.Impl.RG Filter Set MeasureTheory
open scoped ContDiff Topology

/-- Central lift of the normalized shell multiplier (6.43)–(6.45). -/
noncomputable def covarianceLift (j : ℕ) (z : ℂ) (γ : Fin 4) (p : ℝ × ℝ) : ℂ :=
  ((shellLift j p : ℂ) * (1 + z) / (1 + z * (cutoffLift j p : ℂ))) /
    (2 * dirac (plusChirality γ) (sineMomentum p))

end TiltedIsing.Impl.Reference.GMT17Native
