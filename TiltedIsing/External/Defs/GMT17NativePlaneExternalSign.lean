-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import TiltedIsing.External.Defs.GMT17NativePlaneInternalSlots
public import TiltedIsing.External.Defs.GMT17NativePlaneSlot
public import TiltedIsing.External.Defs.GMT17NativePlaneSlots
public import TiltedIsing.External.Defs.GMT17NativePlaneWickDatum

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped BigOperators

/-- Sign of moving external fields to the front in output order. -/
noncomputable def planeExternalSign {s m : ℕ} (D : PlaneWickDatum s m) : ℂ := by
  classical
  let input := planeSlots D.degree
  let output := List.ofFn (fun i => D.external i) ++ planeInternalSlots D
  let inversions := Finset.univ.filter fun p : PlaneSlot D.degree × PlaneSlot D.degree =>
    input.idxOf p.1 < input.idxOf p.2 ∧ output.idxOf p.2 < output.idxOf p.1
  exact (-1 : ℂ) ^ inversions.card

end TiltedIsing.Impl.Reference.GMT17Native
