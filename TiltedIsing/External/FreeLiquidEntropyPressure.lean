-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TiltedIsing.External.Defs.LiquidHoneycombWeights
public import TiltedIsing.External.Defs.PlaneHoneycombMatching
public import TiltedIsing.External.Defs.FreeDimerPressure
public import TiltedIsing.External.Defs.MatchingSpecificEntropy
public import TiltedIsing.External.Defs.IsFreeTorusLocalLimit
public import TiltedIsing.External.Defs.IsTranslationInvariant
public import TiltedIsing.External.Defs.PlaneOrientationWeight
public import TiltedIsing.External.Defs.BlackVertex

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-- The free liquid
entropy-pressure identity is the source claim at §5.1 [`sec:fat-determinant`]. -/
def FreeLiquidEntropyPressureInput : Prop :=
  ∀ (w : LiquidHoneycombWeights) (μ : Measure PlaneHoneycombMatching),
    IsProbabilityMeasure μ →
    IsFreeTorusLocalLimit w μ →
    IsTranslationInvariant μ →
    freeDimerPressure w =
      matchingSpecificEntropy μ +
        ∑ i : Fin 3,
          μ.real {T | T.val (blackVertex (0,0)) = i} *
            Real.log (planeOrientationWeight w i)

end TiltedIsing.Impl.Dimers

end
