-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Basic
public import TiltedIsing.External.Defs.GMT17NativeFermiPoint
public import TiltedIsing.External.Defs.GMT17PrintedFreeMomenta
public import TiltedIsing.External.Defs.GMT17PrintedMomentum
public import TiltedIsing.External.Defs.GMT17PrintedWrapMomentum

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators

/-- The conserving momenta after restoring the Fermi points from (6.5),
pp. 46–47. With (6.18), the physical momentum of a packet is pᵧ−k, so
the sum of the relative momenta must equal the Fermi sum modulo 2π. -/
noncomputable def torusConservingMomenta {n : ℕ} (color : Fin (n + 1) → Fin 4)
    (p : FreeMomenta n) : Fin (n + 1) → Momentum :=
  Fin.cons (wrapMomentum ((∑ i, GMT17Native.fermiPoint (color i)) - ∑ k, p k)) p

end TiltedIsing.Impl.Reference.GMT17Printed
