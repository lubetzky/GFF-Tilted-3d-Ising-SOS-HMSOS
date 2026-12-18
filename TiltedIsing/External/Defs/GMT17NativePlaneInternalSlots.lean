-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import TiltedIsing.External.Defs.GMT17NativePlaneSlot
public import TiltedIsing.External.Defs.GMT17NativePlaneSlots
public import TiltedIsing.External.Defs.GMT17NativePlaneWickDatum

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped BigOperators

/-- Complement of the selected external occurrences, in the input order. -/
noncomputable def planeInternalSlots {s m : ℕ} (D : PlaneWickDatum s m) :
    List (PlaneSlot D.degree) := by
  classical
  exact (planeSlots D.degree).filter fun b => decide (b ∉ Set.range D.external)

end TiltedIsing.Impl.Reference.GMT17Native
