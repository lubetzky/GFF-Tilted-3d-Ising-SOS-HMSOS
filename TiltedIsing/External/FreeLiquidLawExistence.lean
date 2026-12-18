-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.LiquidHoneycombWeights
public import TiltedIsing.External.Defs.PlaneHoneycombMatching
public import TiltedIsing.External.Defs.IsFreeTorusLocalLimit
public import TiltedIsing.External.Defs.IsDimerGibbsMeasure
public import TiltedIsing.External.Defs.IsTranslationInvariant

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-- Existence of the free liquid plane Gibbs law as a torus local limit, without defining the law
by its determinantal probabilities. This is the separate KOS06, Theorem 2.1 input with the Gibbs
and translation-invariance properties used by the entropy argument. -/
def FreeLiquidLawExistenceInput : Prop :=
  ∀ w : LiquidHoneycombWeights,
    ∃ μ : Measure PlaneHoneycombMatching,
      IsProbabilityMeasure μ ∧
      IsFreeTorusLocalLimit w μ ∧
      IsDimerGibbsMeasure w μ ∧
      IsTranslationInvariant μ

end TiltedIsing.Impl.Dimers

end
