-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexVertex
public import TiltedIsing.External.Defs.LozengeNeighbor
public import TiltedIsing.External.Defs.QuotientHex
public import TiltedIsing.External.Defs.QuotientHexVertex
public import TiltedIsing.External.Defs.IsFreeTorusLocalLimit
public import TiltedIsing.External.Defs.PlaneHoneycombMatching
public import TiltedIsing.External.Defs.PlaneEdgeWeight
public import TiltedIsing.External.Defs.PlaneInverseKernel
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.PeriodicHoneycombMatchingMate
public import TiltedIsing.External.Defs.BlackVertex
public import TiltedIsing.External.Defs.Honeycomb
public import TiltedIsing.External.Defs.WhiteVertex
public import TiltedIsing.External.Defs.LiquidHoneycombWeights

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-- Weighted infinite-volume local-statistics input, transcribed from KOS06, Theorem 4.3 and
equation (8). The law is defined independently of this determinantal identity. -/
def WeightedBulkLocalStatisticsInput : Prop :=
  ∀ (w : LiquidHoneycombWeights)
    (μ : Measure PlaneHoneycombMatching),
    IsProbabilityMeasure μ →
    IsFreeTorusLocalLimit w μ →
    ∀ (k : ℕ) (b u : Fin k → HexCoord),
      Function.Injective b →
      Function.Injective u →
      (∀ i, honeycomb.Adj (blackVertex (b i)) (whiteVertex (u i))) →
      (((μ {M | ∀ i,
          M.mate (blackVertex (b i)) = whiteVertex (u i)}).toReal) : ℂ) =
        (∏ i, (planeEdgeWeight w (b i) (u i) : ℂ)) *
          Matrix.det (fun i j => planeInverseKernel w (u j) (b i))

end TiltedIsing.Impl.Dimers

end
