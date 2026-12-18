-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped BigOperators

/-- Pfaffian of a finite ordered list, expanded in the first row. Fuel
is supplied by the length of the word. The entries between equal
physical labels can still depend on their distinguishable slots. -/
noncomputable def planePfaffian {α : Type*} (C : α → α → ℂ) : ℕ → List α → ℂ
  | _, [] => 1
  | 0, _ :: _ => 0
  | fuel + 1, a :: tail =>
    ∑ i : Fin tail.length, (-1 : ℂ) ^ i.val * C a (tail.get i) *
      planePfaffian C fuel (tail.eraseIdx i.val)

end TiltedIsing.Impl.Reference.GMT17Native
