-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Partition.Finpartition
public import TiltedIsing.External.Defs.GMT17NativeLeg
public import TiltedIsing.External.Defs.GMT17NativePlaneField
public import TiltedIsing.External.Defs.GMT17NativePlaneFieldCovariance
public import TiltedIsing.External.Defs.GMT17NativePlanePfaffian

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native


/-- The truncated Pfaffian of the fast word, with a grouped field at
each slot. The partition mask is on the insertion labels. -/
noncomputable def planeGroupedConnectedPfaffian {s : ℕ} {α : Type*}
    (C : Leg → Leg → ℂ) (vertex : α → Fin s) (fast : List α) (F : α → PlaneField) : ℂ :=
  ∑ P : Finpartition (Finset.univ : Finset (Fin s)),
    (-1 : ℂ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℂ) *
      planePfaffian (fun b c =>
        if P.part (vertex b) = P.part (vertex c) then
          planeFieldCovariance C (F b) (F c)
        else 0) fast.length fast

end TiltedIsing.Impl.Reference.GMT17Native
