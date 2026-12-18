-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped BigOperators

/-- A distinguishable occurrence in the vertex-ordered input word. -/
abbrev PlaneSlot {s : ℕ} (degree : Fin s → ℕ) :=
  Σ i : Fin s, Fin (2 * (degree i + 1))

end TiltedIsing.Impl.Reference.GMT17Native
