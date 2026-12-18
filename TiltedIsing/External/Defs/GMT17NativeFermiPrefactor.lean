-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace TiltedIsing.Impl.Reference.TwoBlock
end TiltedIsing.Impl.Reference.TwoBlock

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped BigOperators

/-- Fixed complex prefactors in (2.22), in the order 1, 2, 3, 4. -/
def fermiPrefactor (γ : Fin 4) : ℂ :=
  ![1, -Complex.I, Complex.I, 1] γ

end TiltedIsing.Impl.Reference.GMT17Native
