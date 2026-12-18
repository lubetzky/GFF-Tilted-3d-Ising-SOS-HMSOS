-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open scoped BigOperators

/-- Shannon entropy in nats, defined on the whole finite real-vector carrier. -/
@[expose] noncomputable def shannonEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a, Real.negMulLog (p a)

end TiltedIsing.Impl.Dimers

end
