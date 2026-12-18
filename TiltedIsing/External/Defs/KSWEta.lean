-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter MeasureTheory Asymptotics
open scoped BigOperators Matrix Classical Topology ContDiff

noncomputable section

def eta (τ : ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * τ / 12) *
    ∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * (n + 1 : ℂ) * τ))

end

end TiltedIsing.KSWDraft

end
