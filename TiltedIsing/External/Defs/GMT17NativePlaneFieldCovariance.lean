-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TiltedIsing.External.Defs.GMT17NativeLeg
public import TiltedIsing.External.Defs.GMT17NativePlaneField

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native


/-- Extend a line bilinearly in its two field occurrences. -/
noncomputable def planeFieldCovariance (C : Leg → Leg → ℂ) :
    PlaneField →ₗ[ℂ] PlaneField →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ fun a => Finsupp.linearCombination ℂ (C a)

end TiltedIsing.Impl.Reference.GMT17Native
