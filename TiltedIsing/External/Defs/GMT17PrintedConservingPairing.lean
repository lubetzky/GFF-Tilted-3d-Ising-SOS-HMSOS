-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TiltedIsing.External.Defs.GMT17PrintedConservingWeight
public import TiltedIsing.External.Defs.GMT17PrintedFreeMomenta
public import TiltedIsing.External.Defs.GMT17PrintedProbe

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff

/-- The coefficient integral after eliminating the periodic delta of (6.17),
p. 49. The momenta being integrated each carry measure dk/(2π)². -/
noncomputable def conservingPairing {j n : ℕ} (q : Probe j (n + 1))
    (F : FreeMomenta n → ℂ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ) ^ (2 * n))⁻¹ * ∫ p, F p * conservingWeight q p

end TiltedIsing.Impl.Reference.GMT17Printed
