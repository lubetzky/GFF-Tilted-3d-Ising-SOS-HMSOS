-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TiltedIsing.External.Defs.GMT17PrintedMomentum
public import TiltedIsing.External.Defs.GMT17PrintedPacket
public import TiltedIsing.External.Defs.GMT17PrintedProbe
public import TiltedIsing.External.Defs.GMT17PrintedTorusConservingMomenta

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators

/-- Integrate the coefficient of the ordered exterior test after eliminating
the periodic delta of (6.17), p. 49. Each free momentum has measure
dk/(2π)². The free packet supports limit the integral to the central cell. -/
noncomputable def torusPairing {j n : ℕ} (q : Probe j (n + 1))
    (F : (Fin (n + 1) → Momentum) → ℂ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ) ^ (2 * n))⁻¹ * ∫ p,
    let k := torusConservingMomenta q.color p
    F k * ∏ i, (q.packet i).density (k i)

end TiltedIsing.Impl.Reference.GMT17Printed
