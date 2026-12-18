-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import TiltedIsing.External.Defs.GMT17PrintedConservingPairing
public import TiltedIsing.External.Defs.GMT17PrintedFreeMomenta
public import TiltedIsing.External.Defs.GMT17PrintedPacket
public import TiltedIsing.External.Defs.GMT17PrintedProbe

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff

/-- A local conserving density for the ordered coefficient tested in (6.5),
(6.17) and (6.33), pp. 46, 49 and 51. The test identity uses a neighborhood
of the Fermi configuration. Restricting all packets to a smaller ball leaves
the identity unchanged. The integral only uses values on the free-momentum
ball because the free slots are among the tested slots. -/
def HasConservingGerm {j n : ℕ} (V : Probe j (n + 1) → ℂ)
    (color : Fin (n + 1) → Fin 4) (F : FreeMomenta n → ℂ) : Prop :=
  ∃ r > 0, ContinuousOn F (ball 0 r) ∧
    ∀ q, q.color = color → (∀ i, tsupport (q.packet i).density ⊆ ball 0 r) →
      V q = conservingPairing q F

end TiltedIsing.Impl.Reference.GMT17Printed
