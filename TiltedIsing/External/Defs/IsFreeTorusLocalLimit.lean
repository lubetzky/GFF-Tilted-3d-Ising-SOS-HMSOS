-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.LozengeNeighbor
public import TiltedIsing.External.Defs.QuotientHex
public import TiltedIsing.External.Defs.QuotientHexVertex
public import TiltedIsing.External.Defs.PlaneHoneycombMatching
public import TiltedIsing.External.Defs.FreeSquareTorusMeasure
public import TiltedIsing.External.Defs.HexVertex
public import TiltedIsing.External.Defs.LiquidHoneycombWeights

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-- A positive free torus law converges locally to `μ` when every finite orientation-cylinder
probability of the unconditioned, positive free matching measure on square honeycomb tori
converges to the corresponding probability under `μ`. No determinantal identity is part of this
definition. The limiting Boltzmann law is the one in KOS06, Theorem 2.1, p. 1025; the positive
finite laws below use its §2.2.2 convention. -/
def IsFreeTorusLocalLimit (w : LiquidHoneycombWeights)
    (μ : Measure PlaneHoneycombMatching) : Prop :=
  ∀ (S : Finset HexVertex) (η : S → Fin 3),
    Tendsto
      (fun n : ℕ =>
        (freeSquareTorusMeasure n w {M | ∀ v : S, M.val v.1 = η v}).toReal)
      atTop (nhds ((μ {M | ∀ v : S, M.val v.1 = η v}).toReal))

end TiltedIsing.Impl.Dimers

end
